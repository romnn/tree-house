use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::iter::{self, from_fn, Peekable};
use std::mem::take;
use std::sync::Arc;

use arc_swap::ArcSwap;
use hashbrown::{HashMap, HashSet};
use regex_cursor::engines::meta::Regex;
use ropey::RopeSlice;
use std::sync::LazyLock;

use crate::config::{LanguageConfig, LanguageLoader};
use crate::highlighter::Highlight;
use crate::locals::Locals;
use crate::parse::{Budget, LayerUpdateFlags};
use crate::{Error, Injection, Language, Layer, LayerData, Range, Syntax, TREE_SITTER_MATCH_LIMIT};
use tree_sitter::{
    query::{self, InvalidPredicateError, UserPredicate},
    Capture, Grammar, InactiveQueryCursor, MatchedNodeIdx, Node, Pattern, Query, QueryMatch,
};

const SHEBANG: &str = r"#!\s*(?:\S*[/\\](?:env\s+(?:\-\S+\s+)*)?)?([^\s\.\d]+)";
static SHEBANG_REGEX: LazyLock<Regex> = LazyLock::new(|| Regex::new(SHEBANG).unwrap());

#[derive(Clone, Default, Debug)]
pub struct InjectionProperties {
    include_children: IncludedChildren,
    language: Option<Box<str>>,
    combined: bool,
    offset: Offset,
}

/// How far `(#offset! @injection.content 0 start 0 end)` moves the start and the end of the
/// content node's range, in bytes, such as `0 1 0 -1` to leave out a string's quotes.
///
/// As in Neovim, the arguments are a row and a column for the start and for the end; only
/// column offsets on the node's own rows are supported, so both rows must be zero, and only
/// inward, so the range stays within the node: every check of which injections overlap and
/// every re-run after an edit holds for it as for the node.
#[derive(Clone, Copy, Default, Debug)]
struct Offset {
    start: i32,
    end: i32,
}

impl Offset {
    /// Reads the predicate's arguments: the content capture and four integers.
    fn parse(predicate: &query::Predicate<'_>) -> Result<Self, InvalidPredicateError> {
        predicate.check_arg_count(5)?;
        let capture = predicate.capture_name(0)?;
        if capture != "injection.content" {
            return Err(InvalidPredicateError::Other {
                msg: format!("#offset! moves @injection.content, not @{capture}").into(),
            });
        }
        let number = |i: usize| -> Result<i32, InvalidPredicateError> {
            let text = predicate.str_arg(i)?;
            text.parse().map_err(|_| InvalidPredicateError::Other {
                msg: format!("argument {i} of #offset! must be an integer, got {text:?}").into(),
            })
        };
        let (start_row, start, end_row, end) = (number(1)?, number(2)?, number(3)?, number(4)?);
        if start_row != 0 || end_row != 0 {
            return Err(InvalidPredicateError::Other {
                msg: "#offset! supports only column offsets: both row offsets must be 0".into(),
            });
        }
        if start < 0 || end > 0 {
            return Err(InvalidPredicateError::Other {
                msg: "#offset! moves only inward: its start offset must be at least 0 and its \
                      end offset at most 0"
                    .into(),
            });
        }
        Ok(Self { start, end })
    }

    /// `range` moved inward by the offset, empty where the offsets cross.
    fn apply(self, range: Range) -> Range {
        let start = range.start.saturating_add_signed(self.start).min(range.end);
        let end = range
            .end
            .saturating_add_signed(self.end)
            .clamp(start, range.end);
        start..end
    }
}

/// An indicator in the document or query source file which used by the loader to know which
/// language an injection should use.
///
/// For example if a query sets a property `(#set! injection.language "rust")` then the loader
/// should load the Rust language. Alternatively the loader might be asked to load a language
/// based on some text in the document, for example a markdown code fence language name.
#[derive(Debug, Clone, Copy)]
pub enum InjectionLanguageMarker<'a> {
    /// The language is specified by name in the injection query itself.
    ///
    /// For example `(#set! injection.language "rust")`. These names should match exactly and so
    /// they can be looked up by equality - very efficiently.
    Name(&'a str),
    /// The language is specified by name - or similar - within the parsed document.
    ///
    /// This is slightly different than the `ExactName` variant: within a document you might
    /// specify Markdown as "md" or "markdown" for example. The loader should look up the language
    /// name by longest matching regex.
    Match(RopeSlice<'a>),
    Filename(RopeSlice<'a>),
    Shebang(RopeSlice<'a>),
}

/// An owned language marker for an injection that the language loader did not resolve.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum OwnedInjectionLanguageMarker {
    /// The injection query specifies the language name directly.
    Name(Box<str>),
    /// The parsed document contains a language name or alias.
    Match(Box<str>),
    /// The parsed document contains a filename used to select a language.
    Filename(Box<str>),
    /// The parsed document contains a shebang interpreter used to select a language.
    Shebang(Box<str>),
}

impl InjectionLanguageMarker<'_> {
    fn into_owned(self) -> OwnedInjectionLanguageMarker {
        match self {
            Self::Name(name) => OwnedInjectionLanguageMarker::Name(name.into()),
            Self::Match(text) => OwnedInjectionLanguageMarker::Match(owned_text(text)),
            Self::Filename(text) => OwnedInjectionLanguageMarker::Filename(owned_text(text)),
            Self::Shebang(text) => OwnedInjectionLanguageMarker::Shebang(owned_text(text)),
        }
    }
}

fn owned_text(text: RopeSlice<'_>) -> Box<str> {
    let text: Cow<'_, str> = text.into();
    text.into_owned().into_boxed_str()
}

/// An unresolved injection layer over absolute host-document byte ranges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnresolvedInjection {
    /// The marker that the language loader did not resolve.
    pub marker: OwnedInjectionLanguageMarker,
    /// Sorted, non-overlapping content ranges in host-document coordinates.
    pub ranges: Vec<std::ops::Range<u32>>,
    /// Whether all ranges are parsed as one uninterrupted child document.
    pub combined: bool,
}

/// The unresolved matches of one layer that share a target.
///
/// Each range keeps the extent of its match, so a narrowed re-query replaces only the ranges of
/// the matches it re-runs, like it does for [`Injection`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PendingUnresolvedInjection {
    marker: OwnedInjectionLanguageMarker,
    /// The pattern of an `injection.combined` group, which collects every match of the pattern
    /// and marker in the layer.
    combined: Option<Pattern>,
    ranges: Vec<PendingUnresolvedRange>,
}

#[cfg(all(test, feature = "fixtures"))]
impl PendingUnresolvedInjection {
    pub(crate) fn marker_end_bytes(&self) -> impl Iterator<Item = u32> + '_ {
        self.ranges.iter().map(|range| range.marker_end_byte)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingUnresolvedRange {
    range: Range,
    marker_end_byte: u32,
    /// See [`Injection::pattern_range`].
    pattern_range: Range,
}

#[derive(Clone, Debug)]
pub struct InjectionQueryMatch<'tree> {
    include_children: IncludedChildren,
    offset: Offset,
    target: InjectionTarget,
    group: Option<MatchGroup>,
    node: Node<'tree>,
    last_match: bool,
    pattern: Pattern,
    /// The range of the node the match is rooted at, see [`Injection::pattern_range`].
    extent: Range,
}

impl InjectionQueryMatch<'_> {
    /// The range the match injects, the content node's moved by `#offset!`, which every
    /// check of overlapping matches compares.
    fn content_range(&self) -> Range {
        self.offset.apply(self.node.byte_range())
    }

    fn language(&self) -> Option<Language> {
        match self.target {
            InjectionTarget::Resolved(language) => Some(language),
            InjectionTarget::Unresolved { .. } => None,
        }
    }

    /// The layer identity of a resolved match.
    fn scope(&self) -> Option<InjectionScope> {
        let language = self.language()?;
        self.group.map(|group| match group {
            MatchGroup::Match { id } => InjectionScope::Match { id },
            MatchGroup::Pattern { pattern } => InjectionScope::Pattern { pattern, language },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum InjectionTarget {
    Resolved(Language),
    Unresolved {
        marker: OwnedInjectionLanguageMarker,
        marker_end_byte: u32,
    },
}

/// The matches whose content nodes form one injection, independent of the target language.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
enum MatchGroup {
    /// Per-run match id for a multi-content node match
    Match { id: u32 },
    /// Pattern for `injection.combined`
    Pattern { pattern: Pattern },
}

/// The layer identity shared by the entries of one injection.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub(crate) enum InjectionScope {
    /// Per-run match id for a multi-content node match
    Match { id: u32 },
    /// Pattern for `injection.combined`
    Pattern {
        pattern: Pattern,
        language: Language,
    },
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
enum IncludedChildren {
    #[default]
    None,
    All,
    Unnamed,
}

#[derive(Debug)]
pub struct InjectionsQuery {
    injection_query: Query,
    injection_properties: HashMap<Pattern, InjectionProperties>,
    injection_content_capture: Option<Capture>,
    injection_language_capture: Option<Capture>,
    injection_filename_capture: Option<Capture>,
    injection_shebang_capture: Option<Capture>,
    /// Per pattern, see [`Query::pattern_capture_depths`].
    capture_depths: Box<[Vec<(Capture, u32)>]>,
    /// The largest [`Query::pattern_depth_spread`] of any pattern.
    depth_spread: u32,
    pub(crate) local_query: Query,
    /// Per locals pattern, see [`Query::pattern_capture_depths`].
    pub(crate) local_capture_depths: Box<[Vec<(Capture, u32)>]>,
    pub(crate) local_depth_spread: u32,
    // TODO: Use a Vec<bool> instead?
    pub(crate) not_scope_inherits: HashSet<Pattern>,
    pub(crate) local_scope_capture: Option<Capture>,
    pub(crate) local_definition_captures: ArcSwap<HashMap<Capture, Highlight>>,
}

impl InjectionsQuery {
    pub fn new(
        grammar: Grammar,
        injection_query_text: &str,
        local_query_text: &str,
    ) -> Result<Self, query::ParseError> {
        let mut injection_properties: HashMap<Pattern, InjectionProperties> = HashMap::new();
        let mut not_scope_inherits = HashSet::new();
        let injection_query = Query::new(grammar, injection_query_text, |pattern, predicate| {
            match predicate {
                // injections
                UserPredicate::SetProperty {
                    key: "injection.include-unnamed-children",
                    val: None,
                } => {
                    injection_properties
                        .entry(pattern)
                        .or_default()
                        .include_children = IncludedChildren::Unnamed
                }
                UserPredicate::SetProperty {
                    key: "injection.include-children",
                    val: None,
                } => {
                    injection_properties
                        .entry(pattern)
                        .or_default()
                        .include_children = IncludedChildren::All
                }
                UserPredicate::SetProperty {
                    key: "injection.language",
                    val: Some(lang),
                } => injection_properties.entry(pattern).or_default().language = Some(lang.into()),
                UserPredicate::SetProperty {
                    key: "injection.combined",
                    val: None,
                } => injection_properties.entry(pattern).or_default().combined = true,
                UserPredicate::Other(predicate) if predicate.name() == "offset!" => {
                    injection_properties.entry(pattern).or_default().offset =
                        Offset::parse(&predicate)?;
                }
                predicate => {
                    return Err(InvalidPredicateError::unknown(predicate));
                }
            }
            Ok(())
        })?;
        let mut local_query = Query::new(grammar, local_query_text, |pattern, predicate| {
            match predicate {
                UserPredicate::SetProperty {
                    key: "local.scope-inherits",
                    val,
                } => {
                    if val.is_some_and(|val| val != "true") {
                        not_scope_inherits.insert(pattern);
                    }
                }
                predicate => {
                    return Err(InvalidPredicateError::unknown(predicate));
                }
            }
            Ok(())
        })?;

        // The injection queries do not track references - these are read by the highlight
        // query instead.
        local_query.disable_capture("local.reference");

        Ok(InjectionsQuery {
            injection_properties,
            injection_content_capture: injection_query.get_capture("injection.content"),
            injection_language_capture: injection_query.get_capture("injection.language"),
            injection_filename_capture: injection_query.get_capture("injection.filename"),
            injection_shebang_capture: injection_query.get_capture("injection.shebang"),
            capture_depths: injection_query
                .patterns()
                .map(|pattern| injection_query.pattern_capture_depths(pattern))
                .collect(),
            depth_spread: depth_spread(&injection_query),
            injection_query,
            not_scope_inherits,
            local_scope_capture: local_query.get_capture("local.scope"),
            local_definition_captures: ArcSwap::from_pointee(HashMap::new()),
            local_capture_depths: local_query
                .patterns()
                .map(|pattern| local_query.pattern_capture_depths(pattern))
                .collect(),
            local_depth_spread: depth_spread(&local_query),
            local_query,
        })
    }

    /// Returns fixed language names from successfully parsed injection properties.
    pub fn static_injection_languages(&self) -> Vec<String> {
        self.injection_properties
            .values()
            .filter_map(|properties| properties.language.as_deref())
            .map(str::to_owned)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    pub(crate) fn configure(&self, f: &mut impl FnMut(&str) -> Option<Highlight>) {
        let local_definition_captures = self
            .local_query
            .captures()
            .filter_map(|(capture, name)| {
                let suffix = name.strip_prefix("local.definition.")?;
                Some((capture, f(suffix)?))
            })
            .collect();
        self.local_definition_captures
            .store(Arc::new(local_definition_captures));
    }

    fn process_match<'a, 'tree>(
        &self,
        query_match: &QueryMatch<'a, 'tree>,
        node_idx: MatchedNodeIdx,
        source: RopeSlice<'a>,
        loader: impl LanguageLoader,
    ) -> Option<InjectionQueryMatch<'tree>> {
        let properties = self.injection_properties.get(&query_match.pattern());

        let mut marker = None;
        let mut last_content_node = 0;
        let mut content_nodes = 0;
        for (i, matched_node) in query_match.matched_nodes().enumerate() {
            let capture = Some(matched_node.capture);
            if capture == self.injection_language_capture {
                let range = matched_node.node.byte_range();
                marker = Some((
                    InjectionLanguageMarker::Match(
                        source.byte_slice(range.start as usize..range.end as usize),
                    ),
                    range.end,
                ));
            } else if capture == self.injection_filename_capture {
                let range = matched_node.node.byte_range();
                marker = Some((
                    InjectionLanguageMarker::Filename(
                        source.byte_slice(range.start as usize..range.end as usize),
                    ),
                    range.end,
                ));
            } else if capture == self.injection_shebang_capture {
                let range = matched_node.node.byte_range();
                let node_slice = source.byte_slice(range.start as usize..range.end as usize);

                // some languages allow space and newlines before the actual string content
                // so a shebang could be on either the first or second line
                let lines = if let Ok(end) = node_slice.try_line_to_byte(2) {
                    node_slice.byte_slice(..end)
                } else {
                    node_slice
                };

                marker = SHEBANG_REGEX
                    .captures_iter(regex_cursor::Input::new(lines))
                    .filter_map(|captures| {
                        let marker_range = captures.get_group(1)?.range();
                        let marker_end_byte = u32::try_from(marker_range.end)
                            .ok()?
                            .checked_add(range.start)?;
                        let marker = lines.byte_slice(marker_range);
                        Some((InjectionLanguageMarker::Shebang(marker), marker_end_byte))
                    })
                    .next()
            } else if capture == self.injection_content_capture {
                content_nodes += 1;

                last_content_node = i as u32;
            }
        }
        let (marker, marker_end_byte) = marker.or(properties
            .and_then(|properties| properties.language.as_deref())
            .map(|name| (InjectionLanguageMarker::Name(name), 0)))?;
        let target = loader.language_for_marker(marker).map_or_else(
            || InjectionTarget::Unresolved {
                marker: marker.into_owned(),
                marker_end_byte,
            },
            InjectionTarget::Resolved,
        );
        let group = if properties.is_some_and(|p| p.combined) {
            Some(MatchGroup::Pattern {
                pattern: query_match.pattern(),
            })
        } else if content_nodes != 1 {
            Some(MatchGroup::Match {
                id: query_match.id(),
            })
        } else {
            None
        };

        let node = query_match.matched_node(node_idx).node.clone();
        Some(InjectionQueryMatch {
            target,
            group,
            include_children: properties.map(|p| p.include_children).unwrap_or_default(),
            offset: properties.map(|p| p.offset).unwrap_or_default(),
            last_match: last_content_node == node_idx,
            pattern: query_match.pattern(),
            extent: match_extent(&self.capture_depths, query_match),
            node,
        })
    }

    /// Executes the query on the given input and return an iterator of
    /// injection ranges together with their injection properties
    ///
    /// The ranges yielded by the iterator have an ascending start range.
    /// The ranges do not overlap exactly (matches of the exact same node are
    /// resolved with normal precedence rules). However, ranges can be nested.
    /// For example:
    ///
    /// ``` no-compile
    ///   | range 2 |
    /// |   range 1  |
    /// ```
    /// is possible and will always result in iteration order [range1, range2].
    /// This case should be handled by the calling function
    #[allow(clippy::too_many_arguments)]
    fn execute<'a, L: LanguageLoader, F: Fn(&Range) -> bool + 'a>(
        &'a self,
        node: &Node<'a>,
        source: RopeSlice<'a>,
        loader: &'a L,
        range: Range,
        max_start_depth: u32,
        budget: &'a Budget,
        keep_extent: F,
    ) -> impl Iterator<Item = InjectionQueryMatch<'a>> + use<'a, L, F> {
        let mut cursor = InactiveQueryCursor::new(range, TREE_SITTER_MATCH_LIMIT);
        cursor.set_max_start_depth(max_start_depth);
        let mut cursor = cursor.execute_query_with_options(
            &self.injection_query,
            node,
            source,
            budget.query_options(),
        );
        let injection_content_capture = self.injection_content_capture.unwrap();
        let iter = iter::from_fn(move || loop {
            let (query_match, node_idx) = cursor.next_matched_node()?;
            if query_match.matched_node(node_idx).capture != injection_content_capture {
                continue;
            }
            let Some(mat) = self.process_match(&query_match, node_idx, source, loader) else {
                query_match.remove();
                continue;
            };
            let range = mat.content_range();
            if mat.last_match {
                query_match.remove();
            }
            if range.is_empty() || !keep_extent(&mat.extent) {
                continue;
            }
            break Some(mat);
        });
        let mut buf = Vec::new();
        let mut iter = iter.peekable();
        // handle identical/overlapping matches to correctly account for precedence
        iter::from_fn(move || {
            if let Some(mat) = buf.pop() {
                return Some(mat);
            }
            let mut res = iter.next()?;
            // if children are not included then nested injections don't
            // interfere with each other unless exactly identical. Since
            // this is the default setting we have a fastpath for it
            if res.include_children == IncludedChildren::None {
                let mut fast_return = true;
                while let Some(overlap) =
                    iter.next_if(|mat| mat.node.byte_range() == res.node.byte_range())
                {
                    if overlap.include_children != IncludedChildren::None {
                        buf.push(overlap);
                        fast_return = false;
                        break;
                    }
                    // Prefer the last capture which matches this exact node.
                    res = overlap;
                }
                if fast_return {
                    return Some(res);
                }
            }

            // we if can't use the fastpath we accumulate all overlapping matches
            // and then sort them according to precedence rules...
            while let Some(overlap) = iter.next_if(|mat| mat.node.end_byte() <= res.node.end_byte())
            {
                buf.push(overlap)
            }
            if buf.is_empty() {
                return Some(res);
            }
            buf.push(res);
            buf.sort_unstable_by_key(|mat| (mat.pattern, Reverse(mat.node.start_byte())));
            buf.pop()
        })
    }

    /// Runs the query over `spans`, after growing them with [`grow_spans`].
    /// `language` returns the language of an old injection's layer, or `None` for a combined
    /// layer.
    /// `old_unresolved` holds the extents of the old unresolved matches.
    ///
    /// Fails when `budget` runs out before the matches are complete.
    #[allow(clippy::too_many_arguments)]
    fn execute_narrowed<'a, L: LanguageLoader>(
        &'a self,
        node: &Node<'a>,
        source: RopeSlice<'a>,
        loader: &'a L,
        old: &[Injection],
        old_unresolved: &[Range],
        language: impl Fn(Layer) -> Option<Language>,
        parent_ranges: &[tree_sitter::Range],
        mut spans: Vec<Range>,
        budget: &'a Budget,
    ) -> Result<Narrowed<'a>, Error> {
        let mut anchors = Vec::new();
        loop {
            let old_extents = old
                .iter()
                .map(|injection| &injection.pattern_range)
                .chain(old_unresolved);
            grow_spans(
                &self.injection_query,
                &self.capture_depths,
                node,
                source,
                old_extents,
                &mut spans,
                &mut anchors,
                budget,
            )?;
            // Each match lies inside a single span, so concatenating the results keeps them in order.
            let mut matches = Vec::new();
            for span in &spans {
                budget.checkpoint()?;
                let anchors = anchors.clone();
                matches.extend(self.execute(
                    node,
                    source,
                    loader,
                    span.clone(),
                    u32::MAX,
                    budget,
                    move |extent| !anchors.contains(extent),
                ));
            }
            budget.checkpoint()?;
            // `execute` sees the same matches as the pre-pass, so this cannot grow the spans
            // unless the two cursors hit the match limit differently.
            let mut escaped = matches
                .iter()
                .fold(false, |grew, mat| grew | absorb(&mut spans, &mat.extent));
            for anchor in &anchors {
                budget.checkpoint()?;
                // Unresolved matches are only kept by re-querying them.
                if old_unresolved.contains(anchor)
                    || !self.anchor_holds(
                        node,
                        source,
                        loader,
                        anchor,
                        old,
                        &language,
                        parent_ranges,
                        &matches,
                        budget,
                    )
                {
                    absorb(&mut spans, anchor);
                    escaped = true;
                }
            }
            // A halted anchor check fails, so it may have grown the spans for nothing.
            budget.checkpoint()?;
            if !escaped {
                return Ok(Narrowed {
                    spans,
                    anchors,
                    matches,
                });
            }
        }
    }

    /// Whether the old injections of the matches rooted at `extent` can be kept. The re-run
    /// must reproduce them exactly, and no `requeried` match may overlap them.
    ///
    /// Matches that share a layer (`injection.combined`, several content nodes) are never kept,
    /// so their layer is only assigned in one place.
    /// Unresolved matches are never kept either, since they have no old injection to compare with.
    #[allow(clippy::too_many_arguments)]
    fn anchor_holds(
        &self,
        node: &Node,
        source: RopeSlice,
        loader: &impl LanguageLoader,
        extent: &Range,
        old: &[Injection],
        language: impl Fn(Layer) -> Option<Language>,
        parent_ranges: &[tree_sitter::Range],
        requeried: &[InjectionQueryMatch],
        budget: &Budget,
    ) -> bool {
        let Some((root, depth)) = anchor_root(node, extent, self.depth_spread) else {
            return false;
        };
        let target = extent.clone();
        let rerun: Vec<_> = self
            .execute(
                &root,
                source,
                loader,
                0..u32::MAX,
                depth,
                budget,
                move |e| *e == target,
            )
            .collect();
        let overlaps = |mat: &InjectionQueryMatch| {
            requeried
                .iter()
                .any(|other| ranges_intersect(&other.content_range(), &mat.content_range()))
        };
        if rerun
            .iter()
            .any(|mat| mat.group.is_some() || mat.language().is_none() || overlaps(mat))
        {
            return false;
        }
        let rerun = rerun.iter().flat_map(|mat| {
            intersect_ranges(
                mat.include_children,
                mat.offset,
                mat.node.clone(),
                parent_ranges,
            )
            .map(|range| (range, mat.language(), mat.pattern))
        });
        let kept = old
            .iter()
            .filter(|injection| injection.pattern_range == *extent)
            .map(|injection| {
                (
                    injection.range.clone(),
                    language(injection.layer),
                    injection.pattern,
                )
            });
        rerun.eq(kept)
    }
}

/// The result of [`InjectionsQuery::execute_narrowed`].
struct Narrowed<'a> {
    /// The grown spans.
    spans: Vec<Range>,
    /// The anchors whose old injections are kept.
    anchors: Vec<Range>,
    matches: Vec<InjectionQueryMatch<'a>>,
}

/// Extents at least this long are not re-queried in full when a span only partly covers them.
/// Only the matches rooted at their node are re-run (see [`grow_spans`]).
const ANCHOR_MIN: u32 = 1024;

fn depth_spread(query: &Query) -> u32 {
    query
        .patterns()
        .map(|pattern| query.pattern_depth_spread(pattern))
        .max()
        .unwrap_or(0)
}

/// The topmost node whose range is `extent`, and the max start depth for re-running the
/// matches rooted there. The depth includes `spread`, the query's depth spread.
pub(crate) fn anchor_root<'t>(
    node: &Node<'t>,
    extent: &Range,
    spread: u32,
) -> Option<(Node<'t>, u32)> {
    let mut root = node.descendant_for_byte_range(extent.start, extent.end)?;
    if root.byte_range() != *extent {
        return None;
    }
    let mut depth = 1;
    while let Some(parent) = root
        .parent()
        .filter(|parent| parent.byte_range() == *extent)
    {
        root = parent;
        depth += 1;
    }
    Some((root, depth + spread))
}

/// The byte range of the node `query_match` is rooted at. `depths` holds each pattern's capture depths.
pub(crate) fn match_extent(depths: &[Vec<(Capture, u32)>], query_match: &QueryMatch) -> Range {
    let depths = &depths[query_match.pattern().idx()];
    let start = query_match
        .matched_nodes()
        .filter_map(|matched| {
            let (_, depth) = depths.iter().find(|(c, _)| *c == matched.capture)?;
            Some((&matched.node, *depth))
        })
        .min_by_key(|&(_, depth)| depth);
    let Some((node, mut depth)) = start else {
        return 0..u32::MAX;
    };
    let mut node = node.clone();
    while depth > 0 {
        let Some(parent) = node.parent() else {
            break;
        };
        node = parent;
        depth -= 1;
    }
    node.byte_range()
}

/// Grows `spans` until each one contains every new match and old result it touches. `old`
/// holds the old results' extents, mapped through the edits.
///
/// A long extent that a span only partly covers goes into `anchors` instead. The caller re-runs
/// just its matches and grows the spans over it if they changed.
///
/// Fails, leaving the spans partly grown, when `budget` runs out.
#[allow(clippy::too_many_arguments)]
pub(crate) fn grow_spans<'a>(
    query: &Query,
    depths: &[Vec<(Capture, u32)>],
    node: &Node,
    source: RopeSlice,
    old: impl Iterator<Item = &'a Range> + Clone,
    spans: &mut Vec<Range>,
    anchors: &mut Vec<Range>,
    budget: &Budget,
) -> Result<(), Error> {
    let mut take = |spans: &mut Vec<Range>, extent: &Range| {
        if extent.end - extent.start >= ANCHOR_MIN
            && intersects_any(spans, extent)
            && !contains_any(spans, extent)
        {
            if !anchors.contains(extent) {
                anchors.push(extent.clone());
            }
            return false;
        }
        absorb(spans, extent)
    };
    loop {
        while old
            .clone()
            .fold(false, |grew, extent| grew | take(spans, extent))
        {}
        // A cursor only reports captures inside its range, so a span misses a match that also
        // has captures outside it (e.g. renaming `htmx!(..)` to `html!(..)` puts only the name
        // in the span). Such a match is rooted at a node that crosses a span edge, so run
        // `next_match` over each edge byte, which reports those matches with all captures.
        let mut grew = false;
        let edges: Vec<_> = spans
            .iter()
            .flat_map(|span| [span.start..span.start + 1, span.end - 1..span.end])
            .collect();
        for edge in edges {
            budget.checkpoint()?;
            let mut cursor = InactiveQueryCursor::new(edge, TREE_SITTER_MATCH_LIMIT)
                .execute_query_with_options(query, node, source, budget.query_options());
            while let Some(query_match) = cursor.next_match() {
                // A match without captures (e.g. a disabled `local.reference`) produces nothing.
                if query_match.matched_nodes().next().is_some() {
                    grew |= take(spans, &match_extent(depths, &query_match));
                }
            }
        }
        if !grew {
            anchors.retain(|anchor| !contains_any(spans, anchor));
            return budget.checkpoint();
        }
    }
}

impl Syntax {
    /// Returns unresolved injection requests within the stable source prefix.
    ///
    /// Captured markers are withheld until their complete source node is stable. Content ranges
    /// that cross `stable_end` are clipped to the stable prefix.
    pub fn unresolved_injections(&self, stable_end: u32) -> Vec<UnresolvedInjection> {
        // A failed parse can leave layers that no injection reaches until the next successful
        // parse prunes them, so only the layers reachable from the root report requests.
        let mut reachable = vec![self.root];
        let mut seen: HashSet<Layer> = [self.root].into_iter().collect();
        let mut next = 0;
        while let Some(&layer) = reachable.get(next) {
            next += 1;
            for injection in &self.layer(layer).injections {
                if seen.insert(injection.layer) {
                    reachable.push(injection.layer);
                }
            }
        }
        let mut injections = reachable
            .iter()
            .flat_map(|&layer| &self.layer(layer).unresolved)
            .filter_map(|injection| {
                let mut ranges = injection
                    .ranges
                    .iter()
                    .filter(|range| range.marker_end_byte <= stable_end)
                    .filter_map(|range| {
                        let end = range.range.end.min(stable_end);
                        (range.range.start < end).then_some(range.range.start..end)
                    })
                    .collect::<Vec<_>>();
                ranges.sort_unstable_by_key(|range| (range.start, range.end));
                ranges.dedup();
                (!ranges.is_empty()).then(|| UnresolvedInjection {
                    marker: injection.marker.clone(),
                    ranges,
                    combined: injection.combined.is_some(),
                })
            })
            .collect::<Vec<_>>();
        injections.sort_by(|left, right| {
            left.marker
                .cmp(&right.marker)
                .then_with(|| left.combined.cmp(&right.combined))
                .then_with(|| {
                    left.ranges
                        .iter()
                        .map(|range| (range.start, range.end))
                        .cmp(right.ranges.iter().map(|range| (range.start, range.end)))
                })
        });
        injections
    }

    /// Fails, leaving the layer as it was, when `budget` runs out before the query completes.
    pub(crate) fn run_injection_query(
        &mut self,
        layer: Layer,
        source: RopeSlice<'_>,
        loader: &impl LanguageLoader,
        budget: &Budget,
        mut parse_layer: impl FnMut(Layer),
        spans: Option<Vec<Range>>,
    ) -> Result<(), Error> {
        let layer_data = &mut self.layer_mut(layer);
        let Some(LanguageConfig {
            injection_query: ref injections_query,
            ..
        }) = loader.get_config(layer_data.language)
        else {
            return Ok(());
        };
        if injections_query.injection_content_capture.is_none() {
            return Ok(());
        }

        if spans.as_ref().is_some_and(|spans| spans.is_empty()) {
            self.update_children(layer, &mut parse_layer);
            return Ok(());
        }

        // work around borrow checker
        let parent_ranges = take(&mut layer_data.ranges);
        let parse_tree = layer_data.parse_tree.take().unwrap();
        let all_old = take(&mut layer_data.injections);
        let old_unresolved = take(&mut layer_data.unresolved);
        let old_unresolved_extents: Vec<Range> = old_unresolved
            .iter()
            .flat_map(|injection| &injection.ranges)
            .map(|range| range.pattern_range.clone())
            .collect();

        // Only injections that intersect the spans are re-queried. Without spans, the whole layer is re-queried.
        let spans = spans.unwrap_or_else(|| std::iter::once(0..u32::MAX).collect());
        let narrowed = injections_query.execute_narrowed(
            &parse_tree.root_node(),
            source,
            loader,
            &all_old,
            &old_unresolved_extents,
            |layer| {
                let layer = self.layer(layer);
                layer.combined_scope.is_none().then_some(layer.language)
            },
            &parent_ranges,
            spans,
            budget,
        );
        let Narrowed {
            spans,
            anchors,
            matches,
        } = match narrowed {
            Ok(narrowed) => narrowed,
            Err(err) => {
                let layer_data = self.layer_mut(layer);
                layer_data.ranges = parent_ranges;
                layer_data.parse_tree = Some(parse_tree);
                layer_data.injections = all_old;
                layer_data.unresolved = old_unresolved;
                return Err(err);
            }
        };
        // Old injections that intersect a span lie inside it and get replaced, unless they
        // belong to a kept anchor.
        let (old_in_span, retained): (Vec<_>, Vec<_>) =
            all_old.into_iter().partition(|injection| {
                intersects_any(&spans, &injection.range)
                    && !anchors.contains(&injection.pattern_range)
            });
        // Unresolved matches are never anchored, so all of them inside a span get replaced.
        let mut unresolved: Vec<PendingUnresolvedInjection> = old_unresolved
            .into_iter()
            .filter_map(|mut injection| {
                injection
                    .ranges
                    .retain(|range| !intersects_any(&spans, &range.range));
                (!injection.ranges.is_empty()).then_some(injection)
            })
            .collect();
        // New matches of a combined pattern join the group of its kept unresolved matches.
        let mut unresolved_groups: HashMap<(MatchGroup, OwnedInjectionLanguageMarker), usize> =
            unresolved
                .iter()
                .enumerate()
                .filter_map(|(index, injection)| {
                    let group = MatchGroup::Pattern {
                        pattern: injection.combined?,
                    };
                    Some(((group, injection.marker.clone()), index))
                })
                .collect();
        // New matches of a combined pattern reuse the layer of its kept injections. Marking the
        // layer as reused stops other matches from taking it.
        let mut preseeded: HashMap<InjectionScope, Layer> = HashMap::new();
        for injection in &retained {
            if let Some(scope) = self.layer(injection.layer).combined_scope {
                preseeded.insert(scope, injection.layer);
                self.layer_mut(injection.layer).flags.reused = true;
            }
        }

        let mut injections: Vec<Injection> = Vec::with_capacity(old_in_span.len());
        let mut old_injections = old_in_span.into_iter().peekable();

        // The content ranges of the accepted matches, resolved or not, in document order.
        let mut accepted_ranges: Vec<Range> = Vec::new();
        let mut combined_injections: HashMap<InjectionScope, Layer> = HashMap::with_capacity(32);
        for mat in matches {
            let matched_node_range = mat.content_range();
            let ranges: Vec<Range> = intersect_ranges(
                mat.include_children,
                mat.offset,
                mat.node.clone(),
                &parent_ranges,
            )
            .collect();
            if ranges.is_empty() {
                continue;
            }
            let Some(insert_position) =
                injection_insert_position(&accepted_ranges, &matched_node_range)
            else {
                continue;
            };
            insert_ranges(&mut accepted_ranges, insert_position, &ranges);

            let scope = mat.scope();
            let language = match mat.target {
                InjectionTarget::Resolved(language) => language,
                InjectionTarget::Unresolved {
                    marker,
                    marker_end_byte,
                } => {
                    let ranges = ranges.into_iter().map(|range| PendingUnresolvedRange {
                        range,
                        marker_end_byte,
                        pattern_range: mat.extent.clone(),
                    });
                    let Some(group) = mat.group else {
                        unresolved.push(PendingUnresolvedInjection {
                            marker,
                            combined: None,
                            ranges: ranges.collect(),
                        });
                        continue;
                    };
                    let key = (group, marker);
                    match unresolved_groups.get(&key) {
                        Some(&index) => unresolved[index].ranges.extend(ranges),
                        None => {
                            unresolved_groups.insert(key.clone(), unresolved.len());
                            unresolved.push(PendingUnresolvedInjection {
                                marker: key.1,
                                combined: match group {
                                    MatchGroup::Pattern { pattern } => Some(pattern),
                                    MatchGroup::Match { .. } => None,
                                },
                                ranges: ranges.collect(),
                            });
                        }
                    }
                    continue;
                }
            };

            // Combined injection matches share one layer and may still reuse that layer's old
            // injections.
            let combined_layer = scope.and_then(|scope| {
                combined_injections
                    .get(&scope)
                    .or_else(|| preseeded.get(&scope))
                    .copied()
            });
            let reused_injection = self.reuse_injection(
                language,
                &matched_node_range,
                combined_layer,
                &mut old_injections,
            );
            // Only `injection.combined` layers keep their scope after the update. A
            // multi-content-node match is always re-run whole, so its layer doesn't need one.
            let combined_scope =
                scope.filter(|scope| matches!(scope, InjectionScope::Pattern { .. }));
            let layer = match scope {
                Some(scope @ InjectionScope::Match { .. }) if mat.last_match => {
                    combined_injections.remove(&scope).unwrap_or_else(|| {
                        self.init_injection(layer, language, reused_injection, combined_scope)
                    })
                }
                Some(scope) => match combined_injections.get(&scope) {
                    Some(&combined) => combined,
                    None => {
                        // Bind to the layer of the pattern's retained injections, if any.
                        let injection_layer = match preseeded.remove(&scope) {
                            Some(existing) => existing,
                            None => self.init_injection(
                                layer,
                                language,
                                reused_injection,
                                combined_scope,
                            ),
                        };
                        combined_injections.insert(scope, injection_layer);
                        injection_layer
                    }
                },
                None => self.init_injection(layer, language, reused_injection, combined_scope),
            };

            // The merge below sorts the injections into document order.
            for range in ranges {
                injections.push(Injection {
                    range,
                    layer,
                    pattern_range: mat.extent.clone(),
                    pattern: mat.pattern,
                });
            }
        }

        for injection in &mut unresolved {
            injection.ranges.sort_unstable_by_key(|range| {
                (range.range.start, range.range.end, range.marker_end_byte)
            });
            injection.ranges.dedup();
        }

        // Merge the kept injections with the re-queried ones.
        let mut final_injections = retained;
        final_injections.append(&mut injections);
        final_injections.sort_by_key(|injection| injection.range.start);

        debug_assert!(
            final_injections
                .windows(2)
                .all(|pair| pair[0].range.end <= pair[1].range.start),
            "injections must stay sorted and non-overlapping after splicing: {final_injections:?}"
        );
        let layer_data = &mut self.layer_mut(layer);
        layer_data.ranges = parent_ranges;
        layer_data.parse_tree = Some(parse_tree);
        layer_data.injections = final_injections;
        layer_data.unresolved = unresolved;
        self.update_children(layer, &mut parse_layer);
        Ok(())
    }

    /// Rebuilds the included ranges of the layer's children from its injections and queues
    /// children that haven't been visited yet.
    fn update_children(&mut self, layer: Layer, parse_layer: &mut impl FnMut(Layer)) {
        self.set_child_ranges(layer);
        let injections = take(&mut self.layer_mut(layer).injections);
        for injection in &injections {
            let flags = &mut self.layer_mut(injection.layer).flags;
            if !flags.touched {
                flags.touched = true;
                parse_layer(injection.layer);
            }
        }
        self.layer_mut(layer).injections = injections;
    }

    /// Rebuilds the included ranges of the layer's children from its injections.
    pub(crate) fn set_child_ranges(&mut self, layer: Layer) {
        let injections = take(&mut self.layer_mut(layer).injections);
        for injection in &injections {
            self.layer_mut(injection.layer).ranges.clear();
        }
        for injection in &injections {
            self.layer_mut(injection.layer)
                .ranges
                .push(tree_sitter::Range::new(
                    tree_sitter::Point::ZERO,
                    tree_sitter::Point::ZERO,
                    injection.range.start,
                    injection.range.end,
                ));
        }
        self.layer_mut(layer).injections = injections;
    }

    /// Maps the layer's injections through the edits. Injections no edit touched just shift.
    /// The others are approximate until the next parse re-queries them.
    pub(crate) fn map_injections(&mut self, layer: Layer, map: &EditMap) {
        let layer_data = self.layer(layer);
        let end = layer_data
            .injections
            .iter()
            .map(|injection| injection.pattern_range.end)
            .chain(
                layer_data
                    .unresolved
                    .iter()
                    .flat_map(|injection| &injection.ranges)
                    .map(|range| range.pattern_range.end),
            )
            .max();
        if map
            .edits
            .first()
            .is_none_or(|edit| end.is_none_or(|end| end < edit.start_byte))
        {
            return;
        }
        let layer_data = self.layer_mut(layer);
        for injection in &mut layer_data.injections {
            injection.range = map.down(injection.range.start)..map.down(injection.range.end);
            injection.pattern_range =
                map.down(injection.pattern_range.start)..map.up(injection.pattern_range.end);
        }
        // A deletion can leave an injection empty. A fresh parse never has empty injections.
        layer_data
            .injections
            .retain(|injection| !injection.range.is_empty());
        for injection in &mut layer_data.unresolved {
            for range in &mut injection.ranges {
                range.range = map.down(range.range.start)..map.down(range.range.end);
                range.pattern_range =
                    map.down(range.pattern_range.start)..map.up(range.pattern_range.end);
                // `down` keeps the zero of a marker named by the query.
                range.marker_end_byte = map.down(range.marker_end_byte);
            }
            injection.ranges.retain(|range| !range.range.is_empty());
        }
        layer_data
            .unresolved
            .retain(|injection| !injection.ranges.is_empty());
    }

    fn init_injection(
        &mut self,
        parent: Layer,
        language: Language,
        reuse: Option<Injection>,
        combined_scope: Option<InjectionScope>,
    ) -> Layer {
        match reuse {
            Some(old_injection) => {
                let layer_data = self.layer_mut(old_injection.layer);
                debug_assert_eq!(layer_data.parent, Some(parent));
                layer_data.flags.reused = true;
                layer_data.combined_scope = combined_scope;
                layer_data.ranges.clear();
                old_injection.layer
            }
            None => {
                let layer = self.layers.insert(LayerData {
                    language,
                    parse_tree: None,
                    ranges: Vec::new(),
                    injections: Vec::new(),
                    flags: LayerUpdateFlags::default(),
                    parent: Some(parent),
                    locals: Locals::default(),
                    combined_scope,
                    unresolved: Vec::new(),
                });
                Layer(layer as u32)
            }
        }
    }

    /// Picks the old injection whose layer the new match inherits. A bad pick only costs a
    /// fresh parse.
    fn reuse_injection(
        &mut self,
        language: Language,
        new_range: &Range,
        // The layer already chosen for this match's combined scope, if any.
        combined_layer: Option<Layer>,
        injections: &mut Peekable<impl Iterator<Item = Injection>>,
    ) -> Option<Injection> {
        while injections
            .next_if(|injection| injection.range.end <= new_range.start)
            .is_some()
        {}
        injections.next_if(|injection| {
            injection.range.start < new_range.end
                && self.layer(injection.layer).language == language
                && (!self.layer(injection.layer).flags.reused
                    || combined_layer == Some(injection.layer))
        })
    }
}

/// Where the content ranges of a match go in the sorted `accepted_ranges`, or `None` when an
/// accepted match already claims part of the matched node.
fn injection_insert_position(
    accepted_ranges: &[Range],
    matched_node_range: &Range,
) -> Option<usize> {
    // A parent node with an accepted injection normally suppresses nested candidates. When the
    // parent excludes children, its accepted ranges have holes where a child remains eligible.
    //
    // Precedence can present overlaps before document order, so keep the accepted ranges sorted.
    // Unresolved winners occupy the same list so a lower-precedence resolved target cannot become
    // visible merely because this process cannot load the winning language.
    if accepted_ranges
        .last()
        .is_none_or(|range| range.end <= matched_node_range.start)
    {
        return Some(accepted_ranges.len());
    }
    let position = accepted_ranges.partition_point(|range| range.end <= matched_node_range.start);
    (accepted_ranges[position].start >= matched_node_range.end).then_some(position)
}

fn insert_ranges(accepted_ranges: &mut Vec<Range>, insert_position: usize, ranges: &[Range]) {
    let old_length = accepted_ranges.len();
    accepted_ranges.extend(ranges.iter().cloned());
    if old_length != insert_position {
        let inserted = accepted_ranges.len() - old_length;
        accepted_ranges[insert_position..].rotate_right(inserted);
    }
}

fn intersect_ranges<'tree, 'p>(
    include_children: IncludedChildren,
    offset: Offset,
    node: Node<'tree>,
    parent_ranges: &'p [tree_sitter::Range],
) -> impl Iterator<Item = Range> + use<'tree, 'p> {
    let range = offset.apply(node.byte_range());
    let i = parent_ranges.partition_point(|parent_range| parent_range.end_byte <= range.start);
    let parent_ranges = parent_ranges[i..]
        .iter()
        .map(|range| range.start_byte..range.end_byte);
    // With `include-children` nothing is excluded, so skip walking the children.
    let excluded_ranges = (include_children != IncludedChildren::All)
        .then(|| node.children())
        .into_iter()
        .flatten()
        .filter(move |node| include_children == IncludedChildren::None || node.is_named())
        .map(|n| n.byte_range());

    intersect_ranges_impl(range, excluded_ranges, parent_ranges)
}

/// Creates an iterator over the subtraction of one set of ranges from another.
///
/// Given two iterators that yield a sorted series of ranges, this function
/// returns a new iterator that yields a series of ranges, equivalent to the
/// ranges from the first iterator, but excluding any ranges returned by the
/// second.
///
/// To reiterate, both iterators are assumed to return the ranges in sorted order.
fn exclude_ranges(
    mut ranges: impl Iterator<Item = Range>,
    excluded_ranges: impl Iterator<Item = Range>,
) -> impl Iterator<Item = Range> {
    let mut excluded_ranges = excluded_ranges.filter(|range| !range.is_empty());
    let mut next_range = ranges.next();
    let mut current_excluded_range = excluded_ranges.next();
    from_fn(move || {
        loop {
            let range = next_range.take()?;

            // Consume any ranges that precede the rest of the input ranges
            while let Some(excluded_range) = &current_excluded_range {
                if excluded_range.end <= range.start {
                    current_excluded_range = excluded_ranges.next()
                } else {
                    break;
                }
            }
            // Handle the next exclusion, if applicable
            if let Some(excluded_range) = &current_excluded_range {
                if ranges_intersect(&range, excluded_range) {
                    let preceding_range = range.start..excluded_range.start;
                    let remaining_range = excluded_range.end..range.end;

                    // Handle the rest of the range on the next iteration, if
                    // applicable, or take the next one.
                    if !remaining_range.is_empty() {
                        next_range = Some(remaining_range);
                        // This would also be handled by the loop above
                        current_excluded_range = excluded_ranges.next()
                    } else {
                        next_range = ranges.next()
                    }

                    // Return any part of the range that preceded the exclusion
                    if !preceding_range.is_empty() {
                        return Some(preceding_range);
                    } else {
                        continue;
                    }
                }
            }
            // Return any ranges that precede the next excluded range
            next_range = ranges.next();
            return Some(range);
        }
    })
}

/// Return an iterator over the ranges resulting from intersection calculation.
///
/// Given a range, a set of ranges to exclude, and a set of parent ranges,
/// this function calculates the intersection of range with the parent ranges,
/// minus the excluded ranges.
fn intersect_ranges_impl(
    mut range: Range,
    excluded_ranges: impl Iterator<Item = Range>,
    parent_ranges: impl Iterator<Item = Range>,
) -> impl Iterator<Item = Range> {
    // Skip ranges that end before the start of range
    let parent_ranges = parent_ranges.skip_while(move |r| r.end <= range.start);
    // filter by the excluded ranges
    let mut parent_ranges = exclude_ranges(parent_ranges, excluded_ranges);
    let mut next_parent_range = parent_ranges.next();
    from_fn(move || {
        loop {
            // If either range is exhausted, so is this iterator
            let Some(parent_range) = &next_parent_range else {
                return None;
            };
            if range.is_empty() {
                return None;
            }

            // Discard non-intersecting part of range
            if parent_range.start > range.start {
                range.start = parent_range.start;
            }

            // Consume some or all of the range. Adjacent parent ranges are not merged: they
            // belong to different injections of the parent layer.
            let intersection = range.start..std::cmp::min(range.end, parent_range.end);
            range.start = intersection.end;

            // Discard any parents that fully precede the new range
            while next_parent_range
                .as_ref()
                .is_some_and(|parent_range| parent_range.end <= range.start)
            {
                next_parent_range = parent_ranges.next();
            }

            // Return the part of the range that was consumed
            if !intersection.is_empty() {
                return Some(intersection);
            }
        }
    })
}

/// Maps old positions through `edits`. A position inside an edit snaps to the start (`down`)
/// or end (`up`) of its replacement, so mapped ranges never shrink.
pub(crate) struct EditMap<'a> {
    edits: &'a [tree_sitter::InputEdit],
    /// `offsets[i]` is the total size change of the edits before edit `i`. The last entry
    /// covers all edits.
    offsets: Vec<i32>,
}

impl<'a> EditMap<'a> {
    pub(crate) fn new(edits: &'a [tree_sitter::InputEdit]) -> Self {
        let offsets = iter::once(0)
            .chain(edits.iter().scan(0, |offset, edit| {
                *offset += edit.offset();
                Some(*offset)
            }))
            .collect();
        Self { edits, offsets }
    }

    fn map(&self, pos: u32, up: bool) -> u32 {
        let i = self.edits.partition_point(|edit| edit.old_end_byte < pos);
        let pos = match self.edits.get(i) {
            Some(edit) if edit.start_byte <= pos && up => edit.new_end_byte,
            Some(edit) if edit.start_byte <= pos => edit.start_byte,
            _ => pos,
        };
        (pos as i32 + self.offsets[i]) as u32
    }

    pub(crate) fn down(&self, pos: u32) -> u32 {
        self.map(pos, false)
    }

    pub(crate) fn up(&self, pos: u32) -> u32 {
        self.map(pos, true)
    }

    /// One edit that shifts a tree after the first `count` edits by their total size change.
    pub(crate) fn shift(&self, count: usize) -> tree_sitter::InputEdit {
        let offset = self.offsets[count];
        tree_sitter::InputEdit {
            start_byte: 0,
            old_end_byte: (-offset).max(0) as u32,
            new_end_byte: offset.max(0) as u32,
            start_point: tree_sitter::Point::ZERO,
            old_end_point: tree_sitter::Point::ZERO,
            new_end_point: tree_sitter::Point::ZERO,
        }
    }

    /// The text each edit inserted, in new coordinates.
    pub(crate) fn edited_regions(&self) -> Vec<Range> {
        self.edits
            .iter()
            .zip(&self.offsets)
            .map(|(edit, offset)| {
                (edit.start_byte as i32 + offset) as u32..(edit.new_end_byte as i32 + offset) as u32
            })
            .collect()
    }
}

/// Sorts `spans` and merges those that overlap or touch, dropping empty ones.
pub(crate) fn merge_spans(mut spans: Vec<Range>) -> Vec<Range> {
    spans.retain(|span| !span.is_empty());
    spans.sort_unstable_by_key(|span| span.start);
    spans.dedup_by(|next, prev| {
        let merge = next.start <= prev.end;
        if merge {
            prev.end = prev.end.max(next.end);
        }
        merge
    });
    spans
}

/// Grows the spans `range` intersects to cover it, merging any that then touch. Returns
/// whether a span grew.
pub(crate) fn absorb(spans: &mut Vec<Range>, range: &Range) -> bool {
    let mut lo = spans.partition_point(|span| span.end <= range.start);
    if !spans
        .get(lo)
        .is_some_and(|span| ranges_intersect(span, range))
    {
        return false;
    }
    let mut hi = lo + 1;
    let mut merged = spans[lo].start.min(range.start)..range.end;
    while lo > 0 && spans[lo - 1].end >= merged.start {
        lo -= 1;
        merged.start = spans[lo].start;
    }
    while hi < spans.len() && spans[hi].start <= merged.end {
        hi += 1;
    }
    merged.end = merged.end.max(spans[hi - 1].end);
    let grew = hi - lo > 1 || merged != spans[lo];
    spans.splice(lo..hi, [merged]);
    grew
}

/// Whether one of the sorted, non-overlapping `spans` contains `range`.
fn contains_any(spans: &[Range], range: &Range) -> bool {
    let i = spans.partition_point(|span| span.end < range.end);
    spans.get(i).is_some_and(|span| span.start <= range.start)
}

/// Whether `range` intersects any of the sorted, non-overlapping `spans`.
pub(crate) fn intersects_any(spans: &[Range], range: &Range) -> bool {
    let i = spans.partition_point(|span| span.end <= range.start);
    spans
        .get(i)
        .is_some_and(|span| ranges_intersect(span, range))
}

fn ranges_intersect(a: &Range, b: &Range) -> bool {
    // Adapted from <https://github.com/helix-editor/helix/blob/8df58b2e1779dcf0046fb51ae1893c1eebf01e7c/helix-core/src/selection.rs#L156-L163>
    a.start == b.start || (a.end > b.start && b.end > a.start)
}

#[cfg(test)]
#[allow(clippy::single_range_in_vec_init)]
mod tests {
    use super::*;

    #[test]
    fn exclude_ranges_no_exclusions() {
        let result: Vec<Range> =
            exclude_ranges([0..10, 20..30].into_iter(), [].into_iter()).collect();
        assert_eq!(result, vec![0..10, 20..30]);
    }

    #[test]
    fn exclude_ranges_excludes_prefix() {
        let result: Vec<Range> = exclude_ranges([0..10].into_iter(), [0..5].into_iter()).collect();
        assert_eq!(result, vec![5..10]);
    }

    #[test]
    fn exclude_ranges_excludes_suffix() {
        let result: Vec<Range> = exclude_ranges([0..10].into_iter(), [5..10].into_iter()).collect();
        assert_eq!(result, vec![0..5]);
    }

    #[test]
    fn exclude_ranges_excludes_middle() {
        let result: Vec<Range> = exclude_ranges([0..10].into_iter(), [3..7].into_iter()).collect();
        assert_eq!(result, vec![0..3, 7..10]);
    }

    #[test]
    fn exclude_ranges_full_exclusion() {
        let result: Vec<Range> = exclude_ranges([0..10].into_iter(), [0..10].into_iter()).collect();
        assert_eq!(result, vec![]);
    }

    #[test]
    fn exclude_ranges_multiple_exclusions() {
        let result: Vec<Range> =
            exclude_ranges([0..100].into_iter(), [10..20, 40..50, 70..80].into_iter()).collect();
        assert_eq!(result, vec![0..10, 20..40, 50..70, 80..100]);
    }

    #[test]
    fn exclude_ranges_spans_multiple_input_ranges() {
        let result: Vec<Range> =
            exclude_ranges([0..20, 30..50].into_iter(), [15..35].into_iter()).collect();
        assert_eq!(result, vec![0..15, 35..50]);
    }

    #[test]
    fn intersect_ranges_impl_basic() {
        let result: Vec<Range> =
            intersect_ranges_impl(10..50, [].into_iter(), [0..100].into_iter()).collect();
        assert_eq!(result, vec![10..50]);
    }

    #[test]
    fn intersect_ranges_impl_with_excluded_child() {
        let result: Vec<Range> =
            intersect_ranges_impl(0..100, [30..70].into_iter(), [0..100].into_iter()).collect();
        assert_eq!(result, vec![0..30, 70..100]);
    }

    #[test]
    fn intersect_ranges_impl_non_adjacent_parent_ranges() {
        let result: Vec<Range> =
            intersect_ranges_impl(0..100, [].into_iter(), [10..40, 60..90].into_iter()).collect();
        assert_eq!(result, vec![10..40, 60..90]);
    }

    #[test]
    fn intersect_ranges_impl_adjacent_parent_ranges() {
        // Adjacent parent ranges belong to different injections of the parent layer, so a child crossing the seam is split.
        let result: Vec<Range> =
            intersect_ranges_impl(0..100, [].into_iter(), [10..50, 50..80].into_iter()).collect();
        assert_eq!(result, vec![10..50, 50..80]);
        let result: Vec<Range> =
            intersect_ranges_impl(20..70, [].into_iter(), [10..30, 30..50, 50..80].into_iter())
                .collect();
        assert_eq!(result, vec![20..30, 30..50, 50..70]);
    }
}
