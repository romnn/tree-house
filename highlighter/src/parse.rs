use std::cell::Cell;
use std::mem::take;
use std::ops::ControlFlow;
use std::panic::RefUnwindSafe;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use ropey::RopeSlice;
use tree_sitter::{
    ParseOptions, Parser, QueryCursorOptions, QueryCursorState, QueryProgress, Tree,
};

use crate::config::LanguageLoader;
use crate::injections_query::{merge_spans, EditMap};
use crate::{Error, Layer, LayerData, Range, Syntax};

impl Syntax {
    /// Applies `edits` and re-parses. Same as [`Syntax::edit`] followed by [`Syntax::parse`].
    pub fn update(
        &mut self,
        source: RopeSlice,
        timeout: Duration,
        edits: &[tree_sitter::InputEdit],
        loader: &impl LanguageLoader,
    ) -> Result<(), Error> {
        self.edit(edits);
        self.parse(source, timeout, None, loader)
    }

    /// Applies `edits` to every layer without parsing, so the syntax stays usable for
    /// highlighting until the next [`Syntax::parse`]. Can be called several times before
    /// parsing.
    pub fn edit(&mut self, edits: &[tree_sitter::InputEdit]) {
        if edits.is_empty() {
            return;
        }
        let map = EditMap::new(edits);
        let layers: Vec<Layer> = self
            .layers
            .iter()
            .map(|(idx, _)| Layer(idx as u32))
            .collect();
        let root = self.root;
        for &layer in &layers {
            let layer_data = self.layer_mut(layer);
            if let (Some(tree), Some(first), Some(last)) = (
                &mut layer_data.parse_tree,
                layer_data.ranges.first(),
                layer_data.ranges.last(),
            ) {
                // Edits that start after the layer's end don't affect it.
                let reaching = edits.partition_point(|edit| edit.start_byte <= last.end_byte);
                // A shift moves only bytes, but the root's ranges below follow the edits in rows
                // and columns too, so the root always takes the edits themselves to keep its tree
                // in step with them.
                if layer != root
                    && reaching > 0
                    && edits[reaching - 1].old_end_byte < first.start_byte
                {
                    // These edits all end before the layer, so they only shift its tree.
                    tree.edit(&map.shift(reaching));
                } else {
                    // Edits are in old coordinates: applying them in reverse keeps them valid.
                    for edit in edits[..reaching].iter().rev() {
                        tree.edit(edit);
                    }
                }
            }
            layer_data.locals.map(&map);
            self.map_injections(layer, &map);
        }
        // Child layers rebuild their ranges from their parents' injections below, but nothing
        // derives a ranged root's ranges, so its bounded ranges follow the edits like the trees
        // above.
        // An unrestricted root keeps covering the whole document.
        for range in &mut self.layer_mut(self.root).ranges {
            if range.start_byte == 0 && range.end_byte == u32::MAX {
                continue;
            }
            for edit in edits.iter().rev() {
                edit_range(range, edit);
            }
        }
        for &layer in &layers {
            self.set_child_ranges(layer);
        }
        let mut edited: Vec<Range> = self
            .edited
            .iter()
            .map(|region| map.down(region.start)..map.up(region.end))
            .collect();
        edited.extend(map.edited_regions());
        self.edited = merge_regions(edited);
    }

    /// Re-parses the layers touched by edits since the last successful parse, and re-runs
    /// their queries. Stops with [`Error::Timeout`] once `timeout` has passed, or with
    /// [`Error::Cancelled`] once `cancel` is set. A parse that failed can be run again.
    pub fn parse(
        &mut self,
        source: RopeSlice,
        timeout: Duration,
        cancel: Option<&AtomicBool>,
        loader: &impl LanguageLoader,
    ) -> Result<(), Error> {
        self.parse_with_budget(source, &Budget::new(timeout, cancel), loader)
    }

    /// Parses like [`Self::parse`], but stops once `budget` runs out.
    pub(crate) fn parse_with_budget(
        &mut self,
        source: RopeSlice,
        budget: &Budget,
        loader: &impl LanguageLoader,
    ) -> Result<(), Error> {
        // size limit of 512MiB, TS just cannot handle files this big (too
        // slow). Furthermore, TS uses 32 (signed) bit indices so this limit
        // must never be raised above 2GiB
        if source.len_bytes() >= 512 * 1024 * 1024 {
            return Err(Error::ExceededMaximumSize);
        }

        // A failed parse can leave the flags set.
        for (_, layer) in self.layers.iter_mut() {
            layer.flags = Default::default();
        }
        let mut queue = Vec::with_capacity(32);
        self.layer_mut(self.root).flags.touched = true;
        queue.push(self.root);

        let mut parser = Parser::new();
        let edited = self.edited.clone();
        // The text each edit inserted, padded by a byte on both sides.
        // A deletion inserts nothing, and the node it shortened now ends at the deletion.
        let edit_spans = merge_spans(
            edited
                .iter()
                .map(|region| region.start.saturating_sub(1)..region.end + 1)
                .collect(),
        );

        // Each stage checks the budget right before work it can cut short: the parser and the
        // query cursors as they run, and the queries before each cursor.
        // A layer with nothing left to do, such as one over an empty source, never checks, so it
        // completes even once the budget has run out.
        while let Some(layer) = queue.pop() {
            let layer_data = self.layer_mut(layer);
            if layer_data.ranges.is_empty() {
                // Skip re-parsing and querying layers without any ranges.
                continue;
            }
            // The old tree stays valid without a re-parse when no edit touched the text under it
            // and its included ranges haven't changed.
            let reparse = match &layer_data.parse_tree {
                Some(tree) => {
                    touches(&layer_data.ranges, &edited)
                        || !tree_has_ranges(tree, &layer_data.ranges)
                }
                None => true,
            };
            // The tree the re-parse starts from, which the changed regions are measured against.
            let old_tree = reparse.then(|| layer_data.parse_tree.clone());
            // The regions to re-query. `None` re-queries everything.
            let spans = if reparse {
                // Text edits can change a match without changing the structure (e.g. renaming
                // an injected language), so the edits count as changed regions too.
                layer_data
                    .parse(&mut parser, source, budget, loader)?
                    .map(|mut spans| {
                        spans.extend_from_slice(&edit_spans);
                        merge_spans(spans)
                    })
            } else {
                Some(Vec::new())
            };
            if source.len_bytes() == 0 {
                continue;
            }
            let mut queried = self.run_injection_query(
                layer,
                source,
                loader,
                budget,
                |layer| queue.push(layer),
                spans.clone(),
            );
            if queried.is_ok() {
                // A theme change can enable skipped definitions without changing the tree.
                // The scopes are then rebuilt from the cached captures.
                let layer_data = self.layer(layer);
                let locals_changed = loader
                    .get_config(layer_data.language)
                    .is_some_and(|config| layer_data.locals.configuration_changed(config));
                if reparse || locals_changed {
                    queried = self.run_local_query(layer, source, loader, budget, spans);
                }
            }
            if let Err(err) = queried {
                // The queries stopped before they covered the regions this re-parse changed.
                // Putting back the tree those regions are measured against makes the next parse
                // find them again.
                if let Some(old_tree) = old_tree {
                    self.layer_mut(layer).parse_tree = old_tree;
                }
                return Err(err);
            }
        }

        let root_layer = self.layer(self.root);
        if root_layer.parse_tree.is_none() && !root_layer.ranges.is_empty() {
            return Err(Error::NoRootConfig);
        }

        self.prune_dead_layers();
        self.edited.clear();
        Ok(())
    }

    /// Reset all `LayerUpdateFlags` and remove all untouched layers
    fn prune_dead_layers(&mut self) {
        self.layers
            .retain(|_, layer| take(&mut layer.flags).touched);
    }
}

impl LayerData {
    /// Parses this layer's tree.
    ///
    /// With an old tree it returns the regions that structurally changed.
    /// `None` means assume everything changed.
    fn parse(
        &mut self,
        parser: &mut Parser,
        source: RopeSlice,
        budget: &Budget,
        loader: &impl LanguageLoader,
    ) -> Result<Option<Vec<Range>>, Error> {
        let Some(config) = loader.get_config(self.language) else {
            return Ok(None);
        };
        if let Err(err) = parser.set_grammar(config.grammar) {
            return Err(Error::IncompatibleGrammar(self.language, err));
        }
        parser
            .set_included_ranges(&self.ranges)
            .map_err(|_| Error::InvalidRanges)?;

        // Only seed the parse with a tree parsed under the same ranges. Otherwise tree-sitter
        // reuses subtrees and scanner state in the wrong context, which misparses and has
        // crashed tree-sitter-markdown.
        let tree = self
            .parse_tree
            .as_ref()
            .filter(|tree| tree_has_ranges(tree, &self.ranges));

        // Tree-sitter first asks after a parse action, which can come only after the lexer has
        // scanned a long token, so a budget already spent stops the parse before it starts.
        // Empty text has nothing to scan and completes.
        if source.len_bytes() > 0 {
            budget.check()?;
        }
        let mut progress = |_: &_| match budget.check() {
            Ok(()) => ControlFlow::Continue(()),
            Err(_) => ControlFlow::Break(()),
        };
        let new_tree = parser.parse_with_options(source, tree, ParseOptions::new(&mut progress));
        let Some(new_tree) = new_tree else {
            return Err(budget.stopped().unwrap_or(Error::Timeout));
        };
        let changed = tree.map(|old_tree| {
            old_tree
                .changed_ranges(&new_tree)
                .iter()
                .map(|range| range.start_byte..range.end_byte)
                .collect()
        });
        self.parse_tree = Some(new_tree);
        Ok(changed)
    }
}

/// A limit and an optional cancel flag that a [`Syntax::parse`] or a
/// [`Highlighter`](crate::highlighter::Highlighter) stops at, including inside a running query.
///
/// The limit is a deadline on the clock, or a check the caller supplies.
/// Everything run under one budget shares its limit, so once it runs out it stays out.
/// The first check that finds it out records why, and [`Self::stopped`] reports that one reason
/// to every stage, including a caller's own work under [`Self::check`].
pub struct Budget<'a> {
    limit: Limit<'a>,
    cancel: Option<&'a AtomicBool>,
    /// Why the budget ran out, recorded the first time a check notices, so that it stays out.
    spent: Cell<Option<Exhausted>>,
}

/// When a [`Budget`] runs out of time.
enum Limit<'a> {
    /// Once the clock passes this moment.
    #[cfg(not(target_arch = "wasm32"))]
    Deadline(Instant),
    /// Once the check returns `true`.
    Check(&'a (dyn Fn() -> bool + Sync + RefUnwindSafe)),
}

/// Why a [`Budget`] ran out.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Exhausted {
    Cancelled,
    Timeout,
}

impl From<Exhausted> for Error {
    fn from(exhausted: Exhausted) -> Self {
        match exhausted {
            Exhausted::Cancelled => Error::Cancelled,
            Exhausted::Timeout => Error::Timeout,
        }
    }
}

impl<'a> Budget<'a> {
    /// Returns a budget that runs out `timeout` from now, or once `cancel` is set.
    ///
    /// A Wasm guest never reads the clock, so its budget never times out.
    /// This covers WASI guests too: one may run in a browser whose WASI host has no
    /// `clock_time_get`, while a native host such as wasmtime bounds the guest's run time itself.
    /// The clock stays out of the compiled guest, not only out of its run, because a host that
    /// lacks an import the module declares refuses to instantiate it.
    pub fn new(timeout: Duration, cancel: Option<&'a AtomicBool>) -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        let limit = Limit::Deadline(Instant::now() + timeout);
        #[cfg(target_arch = "wasm32")]
        let limit = {
            let _ = timeout;
            Limit::Check(&|| false)
        };
        Budget {
            limit,
            cancel,
            spent: Cell::new(None),
        }
    }

    /// Returns a budget that runs out once `out_of_time` returns `true`, or once `cancel` is set.
    ///
    /// It stops with [`Error::Timeout`], like a budget whose deadline passed.
    /// `out_of_time` is called wherever the clock would be read, so it should be cheap, and it
    /// is not called again once it returned `true` or `cancel` was seen set.
    /// It must not panic: the parser and the query cursors call it from C, where a panic aborts
    /// the process.
    pub fn with_check(
        out_of_time: &'a (dyn Fn() -> bool + Sync + RefUnwindSafe),
        cancel: Option<&'a AtomicBool>,
    ) -> Self {
        Budget {
            limit: Limit::Check(out_of_time),
            cancel,
            spent: Cell::new(None),
        }
    }

    /// Fails once the budget has run out, reading the cancel flag and then the clock or the
    /// caller's check unless an earlier check already found it out.
    ///
    /// Check right before work the budget may cut short, and skip that work once it fails:
    /// a check after work that finished could report a stop that cut nothing short.
    /// The parser and a query cursor check only after a fixed amount of work, so a short
    /// one can finish without checking, and checking before every cursor keeps a cancel or
    /// timeout from waiting for more than the one cursor that is running.
    pub fn check(&self) -> Result<(), Error> {
        self.poll()
            .map_or(Ok(()), |exhausted| Err(exhausted.into()))
    }

    /// Returns why the budget stopped work, [`Error::Timeout`] or [`Error::Cancelled`], or
    /// `None` while no check has found it out.
    ///
    /// It reads neither the flag nor the clock, so work that finished before the budget ran out
    /// is never reported as stopped.
    pub fn stopped(&self) -> Option<Error> {
        self.spent.get().map(Error::from)
    }

    /// Fails if a check stopped the work so far, such as a query run with
    /// [`Self::query_options`] that halted, whose matches are then incomplete.
    pub(crate) fn completed(&self) -> Result<(), Error> {
        self.stopped().map_or(Ok(()), Err)
    }

    /// Returns why the budget ran out, reading the flag and the limit unless an earlier check
    /// found it out.
    ///
    /// The first answer that it ran out is kept, so clearing the cancel flag afterwards doesn't
    /// let anything under the budget resume.
    pub(crate) fn poll(&self) -> Option<Exhausted> {
        if self.spent.get().is_none() {
            self.spent.set(self.exhausted());
        }
        self.spent.get()
    }

    /// The reason a check recorded, without checking.
    pub(crate) fn recorded(&self) -> Option<Exhausted> {
        self.spent.get()
    }

    /// Reads the cancel flag, then the clock or the caller's check.
    fn exhausted(&self) -> Option<Exhausted> {
        if self
            .cancel
            .is_some_and(|cancel| cancel.load(Ordering::Relaxed))
        {
            return Some(Exhausted::Cancelled);
        }
        let out_of_time = match self.limit {
            #[cfg(not(target_arch = "wasm32"))]
            Limit::Deadline(deadline) => Instant::now() >= deadline,
            Limit::Check(out_of_time) => out_of_time(),
        };
        out_of_time.then_some(Exhausted::Timeout)
    }

    /// Options that halt a query once the budget runs out.
    /// Call [`Self::check`] before starting the query and [`Self::completed`] before using its
    /// results.
    pub(crate) fn query_options(&self) -> QueryCursorOptions<'_> {
        QueryCursorOptions::new(self)
    }
}

impl QueryProgress for Budget<'_> {
    fn progress(&self, _: &QueryCursorState) -> ControlFlow<()> {
        match self.poll() {
            Some(_) => ControlFlow::Break(()),
            None => ControlFlow::Continue(()),
        }
    }
}

/// Moves `range` through `edit` exactly like `ts_tree_edit` moves a tree's included ranges, so
/// a ranged root's tree still has its layer's ranges after an edit.
fn edit_range(range: &mut tree_sitter::Range, edit: &tree_sitter::InputEdit) {
    if range.end_byte >= edit.old_end_byte {
        if range.end_byte != u32::MAX {
            range.end_byte = edit
                .new_end_byte
                .wrapping_add(range.end_byte - edit.old_end_byte);
            range.end_point = point_add(
                edit.new_end_point,
                point_sub(range.end_point, edit.old_end_point),
            );
            if range.end_byte < edit.new_end_byte {
                range.end_byte = u32::MAX;
                range.end_point = tree_sitter::Point::MAX;
            }
        }
    } else if range.end_byte > edit.start_byte {
        range.end_byte = edit.start_byte;
        range.end_point = edit.start_point;
    }

    if range.start_byte >= edit.old_end_byte {
        range.start_byte = edit
            .new_end_byte
            .wrapping_add(range.start_byte - edit.old_end_byte);
        range.start_point = point_add(
            edit.new_end_point,
            point_sub(range.start_point, edit.old_end_point),
        );
        if range.start_byte < edit.new_end_byte {
            range.start_byte = u32::MAX;
            range.start_point = tree_sitter::Point::MAX;
        }
    } else if range.start_byte > edit.start_byte {
        range.start_byte = edit.start_byte;
        range.start_point = edit.start_point;
    }
}

/// Tree-sitter's `point_add`: the point `offset` past `base`.
fn point_add(base: tree_sitter::Point, offset: tree_sitter::Point) -> tree_sitter::Point {
    if offset.row > 0 {
        tree_sitter::Point {
            row: base.row.wrapping_add(offset.row),
            col: offset.col,
        }
    } else {
        tree_sitter::Point {
            row: base.row,
            col: base.col.wrapping_add(offset.col),
        }
    }
}

/// Tree-sitter's `point_sub`: the offset from `base` to `point`, saturating at zero.
fn point_sub(point: tree_sitter::Point, base: tree_sitter::Point) -> tree_sitter::Point {
    if point.row > base.row {
        tree_sitter::Point {
            row: point.row - base.row,
            col: point.col,
        }
    } else {
        tree_sitter::Point {
            row: 0,
            col: point.col.saturating_sub(base.col),
        }
    }
}

fn tree_has_ranges(tree: &Tree, ranges: &[tree_sitter::Range]) -> bool {
    let included = tree.included_ranges();
    included.len() == ranges.len()
        && included
            .iter()
            .zip(ranges)
            .all(|(old, new)| old.start_byte == new.start_byte && old.end_byte == new.end_byte)
}

/// Sorts `regions` and merges those that overlap or touch. Unlike [`merge_spans`] it keeps
/// empty regions, which mark deletions.
fn merge_regions(mut regions: Vec<Range>) -> Vec<Range> {
    regions.sort_unstable_by_key(|region| region.start);
    regions.dedup_by(|next, prev| {
        let merge = next.start <= prev.end;
        if merge {
            prev.end = prev.end.max(next.end);
        }
        merge
    });
    regions
}

/// Whether any of the sorted `ranges` intersects or touches any of the sorted `regions`.
fn touches(ranges: &[tree_sitter::Range], regions: &[Range]) -> bool {
    regions.iter().any(|region| {
        let i = ranges.partition_point(|range| range.end_byte < region.start);
        ranges
            .get(i)
            .is_some_and(|range| range.start_byte <= region.end)
    })
}

/// Per-parse flags. Reset when the parse finishes.
#[derive(Debug, PartialEq, Eq, Default, Clone)]
pub(crate) struct LayerUpdateFlags {
    /// The layer is still referenced by its parent. Untouched layers are pruned.
    pub touched: bool,
    /// An injection of the parent's re-query already claimed the layer, so it can't be further reused.
    pub reused: bool,
}
