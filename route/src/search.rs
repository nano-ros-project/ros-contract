//! The one route search every chain is routed by (play_launch #31,
//! nano-ros#7164): [`longest_or_first`] over a [`route::Graph`]. derive's own
//! chains call it (`derive::graph`), and so do the realizers, which lower
//! their own graphs into the same data. It finds the route and what its
//! total was decided over; it gives no verdict. Response times, and whether
//! a route's total is a bound, are the realizer's composition.
//!
//! **Proof status.** `proofs/RlmProofs/Compose/Certified.lean`
//! (`certified_route`) proves the route sum over paths and transports. Two
//! terms here are not in that statement yet: a sampled read's wait on an
//! edge ([`route::Edge::wait`]) and a start's wait ([`route::Start::wait`]).
//! So a certificate claims [`Found::proved_total_ms`], the same search run
//! with every wait dropped, and never `total_ms`. The total less the waits
//! is not that figure: the waits can change which route wins, so the proved
//! search may take another route, with a larger total (ros-contract #163).
//! [`Found::assumed`] names each wait the route charged. The waits may decide
//! a verdict; they never widen a certified claim.

use std::collections::{BTreeMap, HashMap, VecDeque};

use crate::route;

/// A vertex as the search names it: `(node, path)`.
pub type Vertex = (String, Option<String>);

/// The route a search found.
#[derive(Clone, Debug, PartialEq)]
pub struct Found {
    /// The route's total, in ms: paths, their clocks, transports and waits.
    /// A step whose value is unknown is read as 0 here; [`Found::decided`]
    /// and [`Found::unknown_reads`] say where.
    pub total_ms: f64,
    /// The part of `total_ms` that clocks and waits add: no scheduling
    /// assignment can remove it.
    pub sampling_cost_ms: f64,
    /// The vertices the route traverses, from its start.
    pub vertices: Vec<Vertex>,
    /// What each of `vertices` charged of `sampling_cost_ms`, same order.
    pub vertex_sampling_ms: Vec<f64>,
    /// The readers on the route whose wait is unknown, charged nothing.
    pub unknown_reads: Vec<String>,
    /// The total the proved search gives: the same search with every edge
    /// and start wait dropped, so on the route that search picks, which need
    /// not be this one. The only figure a certificate may claim. Equal to
    /// `total_ms` when the graph states no wait.
    pub proved_total_ms: f64,
    /// The wait terms the route charged that `certified_route` does not yet
    /// cover, each named with its ms: stated, not proved.
    pub assumed: Vec<String>,
    /// Everything `total_ms` was decided over.
    pub decided: Decided,
}

/// What a route's total depends on, the losing branches included: a step
/// with an unknown value is read as 0, so it can lose to a stated one and
/// still be the longer. Whoever calls the total a bound must look here.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Decided {
    pub vertices: Vec<Vertex>,
    /// `(from, to)` node names of each hop.
    pub hops: Vec<(String, String)>,
    /// As [`Found::unknown_reads`], on every branch.
    pub unknown_reads: Vec<String>,
}

/// Why no route was found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteError {
    /// The graph's edges form a cycle.
    Cycle,
    /// No end is reached from a start.
    NoRoute,
}

/// Which of a vertex's two instants an arrival comes through: the FIRST
/// output that reflects the input, or the LAST, after which every output
/// does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Which {
    First = 0,
    Last = 1,
}

#[derive(Clone, Copy, Debug)]
struct Arrival {
    ms: f64,
    from: Option<(usize, Which)>,
}

/// How a vertex's FIRST instant was reached, for [`Decided`].
#[derive(Clone, Debug)]
enum Way {
    Start,
    Edge(usize),
    Cache(String),
}

fn later(a: Option<Arrival>, b: Arrival) -> Option<Arrival> {
    match a {
        Some(a) if a.ms >= b.ms => Some(a),
        _ => Some(b),
    }
}

/// A wait as the search reads it: `Some(None)` unknown.
fn wait_ms(w: Option<route::Wait>) -> Option<Option<f64>> {
    w.map(|w| match w {
        route::Wait::Known { ms } => Some(ms),
        route::Wait::Unknown => None,
    })
}

/// The arrays the search reads the graph through.
struct Search<'a> {
    g: &'a route::Graph,
    vertices: Vec<Vertex>,
    /// `(from, to, weight)`: the link's transport and a sampled read's wait.
    edges: Vec<(usize, usize, f64)>,
    start: Vec<Option<f64>>,
    fixed: Vec<bool>,
    waits: HashMap<(usize, usize), Option<f64>>,
    start_wait: Vec<Option<Option<f64>>>,
}

impl<'a> Search<'a> {
    fn of(g: &'a route::Graph) -> Self {
        let mut waits = HashMap::new();
        for e in &g.edges {
            if let Some(w) = wait_ms(e.wait) {
                waits.insert((e.from, e.to), w);
            }
        }
        Search {
            g,
            vertices: g
                .vertices
                .iter()
                .map(|v| (v.node.clone(), v.path.clone()))
                .collect(),
            edges: g
                .edges
                .iter()
                .map(|e| {
                    let wait = wait_ms(e.wait).flatten().unwrap_or(0.0);
                    (e.from, e.to, e.transport_ms.unwrap_or(0.0) + wait)
                })
                .collect(),
            start: g
                .vertices
                .iter()
                .map(|v| {
                    if v.stimulus {
                        Some(0.0)
                    } else {
                        v.start
                            .map(|s| s.before_ms + wait_ms(s.wait).flatten().unwrap_or(0.0))
                    }
                })
                .collect(),
            fixed: g.vertices.iter().map(|v| v.stimulus).collect(),
            waits,
            start_wait: g
                .vertices
                .iter()
                .map(|v| v.start.and_then(|s| wait_ms(s.wait)))
                .collect(),
        }
    }

    /// The vertex's own cost: its clock's sampling and its stated latency.
    fn cost(&self, v: usize) -> f64 {
        let v = &self.g.vertices[v];
        v.sampling_ms + v.exec_ms.unwrap_or(0.0)
    }
}

/// Kahn's algorithm; `None` on a cycle. Ascending seed order keeps the
/// result deterministic.
pub fn topo_sort(n: usize, edges: &[(usize, usize, f64)]) -> Option<Vec<usize>> {
    let mut indeg = vec![0usize; n];
    let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b, _) in edges {
        indeg[b] += 1;
        out[a].push(b);
    }
    let mut queue: VecDeque<usize> = (0..n).filter(|i| indeg[*i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(v) = queue.pop_front() {
        order.push(v);
        for &w in &out[v] {
            indeg[w] -= 1;
            if indeg[w] == 0 {
                queue.push_back(w);
            }
        }
    }
    (order.len() == n).then_some(order)
}

/// The forward DP every chain is routed by (rlm #71). Each vertex has two
/// instants: when it first puts out something that reflects the input, and
/// when everything it puts out from then on does.
///
/// - The last is the largest over every way in, and is all a latest route
///   needs.
/// - The first is the smallest where the ways in are alternatives, and the
///   largest at a `sync:` path, which waits for its matched set.
/// - **A value read from a cache counts from the last instant of what wrote
///   it, not the first.** Until every branch upstream has caught up, one of
///   them can overwrite the new value with one made from an older input, and
///   the reader finds that one (theorem 2, premise K). This holds wherever
///   the branches met, also before the cached topic. A hop no declared path
///   accounts for (the fallback vertex) may be such a read, so it is treated
///   as one.
/// - A path that reads two caches uses both values, so the first to be ready
///   counts between two subscriptions, and the last writer within one.
///
/// The last instant is right only if **each hop and path keeps the order** of
/// what passes through it, and nothing off the route writes the cache. No
/// contract key states either, so a bound through a cache rests on both
/// (rlm #72).
pub fn longest_or_first(g: &route::Graph) -> Result<Found, RouteError> {
    let mut found = search(g)?;
    let waits = g.edges.iter().any(|e| e.wait.is_some())
        || g.vertices
            .iter()
            .any(|v| v.start.is_some_and(|s| s.wait.is_some()));
    if waits {
        let mut proved = g.clone();
        for e in &mut proved.edges {
            e.wait = None;
        }
        for v in &mut proved.vertices {
            if let Some(s) = &mut v.start {
                s.wait = None;
            }
        }
        // The same vertices and edges, so the same ends are reached.
        found.proved_total_ms = search(&proved)?.total_ms;
    }
    Ok(found)
}

/// One run of [`longest_or_first`], waits and all.
fn search(g: &route::Graph) -> Result<Found, RouteError> {
    let s = Search::of(g);
    let n = s.vertices.len();
    let order = topo_sort(n, &s.edges).ok_or(RouteError::Cycle)?;
    let mut incoming: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (e, &(_, b, _)) in s.edges.iter().enumerate() {
        incoming[b].push(e);
    }
    let mut out: Vec<[Option<Arrival>; 2]> = vec![[None; 2]; n];
    let mut first_way: Vec<Option<Way>> = vec![None; n];
    for &v in &order {
        let begin = s.start[v].map(|ms| Arrival { ms, from: None });
        if s.fixed[v] {
            out[v] = [begin; 2];
            first_way[v] = begin.map(|_| Way::Start);
            continue;
        }
        let path = &s.vertices[v].1;
        let cost = s.cost(v);
        let sync = g.vertices[v].sync;
        let mut last: Option<Arrival> = None;
        let mut ways: Vec<(Arrival, Way)> = Vec::new();
        let mut cached: BTreeMap<String, Option<Arrival>> = BTreeMap::new();
        for &e in &incoming[v] {
            let (pred, _, transport) = s.edges[e];
            let via = |which: Which| {
                out[pred][which as usize].map(|a| Arrival {
                    ms: a.ms + transport,
                    from: Some((pred, which)),
                })
            };
            let (Some(first_in), Some(last_in)) = (via(Which::First), via(Which::Last)) else {
                continue;
            };
            last = later(last, last_in);
            match (&g.edges[e].cache, path) {
                (Some(sub), _) => {
                    let c = cached.entry(sub.clone()).or_default();
                    *c = later(*c, last_in);
                }
                (None, None) => {
                    let c = cached.entry(String::new()).or_default();
                    *c = later(*c, last_in);
                }
                (None, Some(_)) => ways.push((first_in, Way::Edge(e))),
            }
        }
        ways.extend(
            cached
                .into_iter()
                .filter_map(|(k, a)| a.map(|a| (a, Way::Cache(k)))),
        );
        let mut first: Option<(Arrival, Way)> = None;
        for (a, w) in ways {
            let keep = first
                .as_ref()
                .is_some_and(|(f, _)| if sync { f.ms >= a.ms } else { f.ms <= a.ms });
            if !keep {
                first = Some((a, w));
            }
        }
        // A source may start the route but must not truncate one: when the
        // input also comes from upstream, "nothing upstream" would drop the
        // hop that produced its data. An arrival that adds nothing (from the
        // stimulus, at no transport) still joins the route, so the stimulus
        // stays on it and is ranked.
        if let Some(b) = begin {
            last = Some(match last {
                Some(l) if l.ms >= b.ms => l,
                _ => b,
            });
            let joins = first
                .as_ref()
                .is_some_and(|(f, _)| (sync && f.ms >= b.ms) || (!sync && f.ms <= b.ms));
            if !joins {
                first = Some((b, Way::Start));
            }
        }
        let (first, way) = match first {
            Some((a, w)) => (Some(a), Some(w)),
            None => (None, None),
        };
        first_way[v] = way;
        out[v] = [first, last].map(|a| {
            a.map(|a| Arrival {
                ms: a.ms + cost,
                from: a.from,
            })
        });
    }

    let which = match g.route {
        route::Route::Latest => Which::Last,
        route::Route::Earliest => Which::First,
    };
    let mut best: Option<(usize, f64)> = None;
    for &v in &g.ends {
        let Some(a) = out[v][which as usize] else {
            continue;
        };
        if best.is_none_or(|(_, b)| match g.route {
            route::Route::Latest => a.ms > b,
            route::Route::Earliest => a.ms < b,
        }) {
            best = Some((v, a.ms));
        }
    }
    let (sink, total_ms) = best.ok_or(RouteError::NoRoute)?;

    // What the total was decided over: every way in where the slowest
    // counts (a last instant, a `sync:` path, every writer of a cache), the
    // chosen one where the first does (it bounds the first arrival whatever
    // the others cost).
    let wait_of = |p: Option<usize>, v: usize| match p {
        Some(p) => s.waits.get(&(p, v)).copied(),
        None => s.start_wait[v],
    };
    let mut decided = Decided::default();
    let mut seen = vec![[false; 2]; n];
    let mut named = vec![false; n];
    let mut stack: Vec<(usize, Which)> = match g.route {
        route::Route::Latest => g.ends.iter().map(|&v| (v, Which::Last)).collect(),
        route::Route::Earliest => vec![(sink, Which::First)],
    };
    while let Some((v, w)) = stack.pop() {
        if out[v][w as usize].is_none() || std::mem::replace(&mut seen[v][w as usize], true) {
            continue;
        }
        if !std::mem::replace(&mut named[v], true) {
            decided.vertices.push(s.vertices[v].clone());
        }
        if s.fixed[v] {
            continue;
        }
        let cache_of = |e: usize| -> Option<String> {
            match (&g.edges[e].cache, &s.vertices[v].1) {
                (Some(sub), _) => Some(sub.clone()),
                (None, None) => Some(String::new()),
                (None, Some(_)) => None,
            }
        };
        let every = |pick: &dyn Fn(usize) -> Option<Which>| -> Vec<(Option<usize>, Which)> {
            let mut from: Vec<(Option<usize>, Which)> = incoming[v]
                .iter()
                .filter_map(|&e| {
                    let p = s.edges[e].0;
                    let which = pick(e)?;
                    out[p][which as usize].map(|_| (Some(p), which))
                })
                .collect();
            if s.start[v].is_some() {
                from.push((None, w));
            }
            from
        };
        let from: Vec<(Option<usize>, Which)> = match w {
            Which::Last => every(&|_| Some(Which::Last)),
            Which::First if g.vertices[v].sync => every(&|e| {
                Some(if cache_of(e).is_some() {
                    Which::Last
                } else {
                    Which::First
                })
            }),
            Which::First => match &first_way[v] {
                Some(Way::Start) | None => vec![(None, w)],
                Some(Way::Edge(e)) => vec![(Some(s.edges[*e].0), Which::First)],
                Some(Way::Cache(k)) => incoming[v]
                    .iter()
                    .filter(|&&e| cache_of(e).as_deref() == Some(k.as_str()))
                    .filter_map(|&e| {
                        let p = s.edges[e].0;
                        out[p][Which::Last as usize].map(|_| (Some(p), Which::Last))
                    })
                    .collect(),
            },
        };
        for (p, which) in from {
            if wait_of(p, v) == Some(None) {
                let (node, path) = &s.vertices[v];
                decided
                    .unknown_reads
                    .push(format!("{node}/{}", path.as_deref().unwrap_or("?")));
            }
            if let Some(p) = p {
                decided
                    .hops
                    .push((s.vertices[p].0.clone(), s.vertices[v].0.clone()));
                stack.push((p, which));
            }
        }
    }

    // Walk back to the start. The sampling term is summed over the same
    // walk, so it is the sampling cost of the winning route alone.
    let mut traversed: Vec<Vertex> = Vec::new();
    let mut vertex_sampling_ms: Vec<f64> = Vec::new();
    let mut sampling_cost_ms = 0.0_f64;
    let mut unknown_reads: Vec<String> = Vec::new();
    let mut assumed: Vec<String> = Vec::new();
    let mut cur = Some((sink, which));
    while let Some((v, w)) = cur {
        let (name, path_name) = &s.vertices[v];
        let step = format!("{name}/{}", path_name.as_deref().unwrap_or("?"));
        traversed.push((name.clone(), path_name.clone()));
        let prev = out[v][w as usize].and_then(|a| a.from);
        let mut here = 0.0_f64;
        // A sampled read's wait for an input-triggered reader: on the edge
        // that reached it, or, at the route's start, before it.
        // The stimulus starts the route at its publication: a wait stated
        // before it is not charged, so it is neither summed nor named.
        let at_start = prev.is_none();
        let wait = if at_start && s.fixed[v] {
            None
        } else {
            wait_of(prev.map(|(p, _)| p), v)
        };
        match wait {
            Some(Some(ms)) => {
                here += ms;
                assumed.push(if at_start {
                    format!("the start wait of {step}, {ms} ms")
                } else {
                    format!("the sampled read's wait of {step}, {ms} ms")
                });
            }
            Some(None) => unknown_reads.push(step),
            None => {}
        }
        if !s.fixed[v] {
            here += g.vertices[v].sampling_ms;
        }
        sampling_cost_ms += here;
        vertex_sampling_ms.push(here);
        cur = prev;
    }
    traversed.reverse();
    vertex_sampling_ms.reverse();
    unknown_reads.reverse();
    assumed.reverse();
    Ok(Found {
        total_ms,
        proved_total_ms: total_ms,
        sampling_cost_ms,
        vertices: traversed,
        vertex_sampling_ms,
        unknown_reads,
        assumed,
        decided,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::route::{Edge, Graph, Route, Start, Vertex, Wait};

    fn vertex(node: &str, exec_ms: Option<f64>) -> Vertex {
        Vertex {
            node: node.into(),
            path: Some("p".into()),
            exec_ms,
            sampling_ms: 0.0,
            sync: false,
            stimulus: false,
            start: None,
        }
    }

    fn stimulus(node: &str) -> Vertex {
        Vertex {
            stimulus: true,
            start: Some(Start {
                before_ms: 0.0,
                wait: None,
            }),
            ..vertex(node, None)
        }
    }

    fn edge(from: usize, to: usize, wait: Option<Wait>) -> Edge {
        Edge {
            from,
            to,
            transport_ms: Some(1.0),
            cache: wait.map(|_| "/cached".into()),
            wait,
        }
    }

    /// The stimulus `a` and a reader `b` of 4 ms behind one hop of 1 ms.
    fn hop(wait: Option<Wait>) -> Graph {
        Graph {
            route: Route::Latest,
            vertices: vec![stimulus("/a"), vertex("/b", Some(4.0))],
            edges: vec![edge(0, 1, wait)],
            ends: vec![1],
        }
    }

    /// Extra 1: a sampled read's wait on an edge is charged, and an unknown
    /// one is named, never read as a number.
    #[test]
    fn a_sampled_reads_wait_is_charged_on_its_edge() {
        let none = longest_or_first(&hop(None)).unwrap();
        assert_eq!(none.total_ms, 5.0);
        let known = longest_or_first(&hop(Some(Wait::Known { ms: 3.0 }))).unwrap();
        assert_eq!(known.total_ms, 8.0);
        assert_eq!(known.vertex_sampling_ms, [0.0, 3.0]);
        let unknown = longest_or_first(&hop(Some(Wait::Unknown))).unwrap();
        assert_eq!(unknown.total_ms, 5.0);
        assert_eq!(unknown.unknown_reads, ["/b/p"]);
        assert_eq!(unknown.decided.unknown_reads, ["/b/p"]);
    }

    /// Extra 2: a start's wait is charged before the path it starts at.
    #[test]
    fn a_starts_wait_is_charged_before_its_path() {
        let g = |wait: Option<Wait>| Graph {
            route: Route::Latest,
            vertices: vec![Vertex {
                start: Some(Start {
                    before_ms: 1.0,
                    wait,
                }),
                ..vertex("/b", Some(4.0))
            }],
            edges: vec![],
            ends: vec![0],
        };
        assert_eq!(longest_or_first(&g(None)).unwrap().total_ms, 5.0);
        let known = longest_or_first(&g(Some(Wait::Known { ms: 2.0 }))).unwrap();
        assert_eq!(known.total_ms, 7.0);
        let unknown = longest_or_first(&g(Some(Wait::Unknown))).unwrap();
        assert_eq!(unknown.total_ms, 5.0);
        assert_eq!(unknown.unknown_reads, ["/b/p"]);
    }

    /// Extra 3: what the total was decided over includes a losing branch
    /// whose cost is unknown, read as 0, which may be the longer.
    #[test]
    fn a_losing_branch_of_unknown_cost_is_in_what_was_decided() {
        let g = Graph {
            route: Route::Latest,
            vertices: vec![
                stimulus("/a"),
                vertex("/known", Some(5.0)),
                vertex("/unknown", None),
                vertex("/end", Some(1.0)),
            ],
            edges: vec![
                edge(0, 1, None),
                edge(0, 2, None),
                edge(1, 3, None),
                edge(2, 3, None),
            ],
            ends: vec![3],
        };
        let found = longest_or_first(&g).unwrap();
        assert!(!found.vertices.iter().any(|(n, _)| n == "/unknown"));
        assert!(
            found.decided.vertices.iter().any(|(n, _)| n == "/unknown"),
            "{:?}",
            found.decided
        );
        assert!(
            found
                .decided
                .hops
                .contains(&("/unknown".to_string(), "/end".to_string()))
        );
    }

    /// The certificate guard: every wait a route charges is named as
    /// assumed, and the proved total is the search without waits. A route
    /// with no wait assumes nothing.
    #[test]
    fn a_charged_wait_is_assumed_never_proved() {
        let plain = longest_or_first(&hop(None)).unwrap();
        assert!(plain.assumed.is_empty());
        assert_eq!(plain.proved_total_ms, plain.total_ms);
        let waited = longest_or_first(&hop(Some(Wait::Known { ms: 3.0 }))).unwrap();
        assert_eq!(waited.assumed, ["the sampled read's wait of /b/p, 3 ms"]);
        assert_eq!(waited.total_ms, 8.0);
        assert_eq!(waited.proved_total_ms, plain.total_ms);
        // An unknown wait is charged nothing, so nothing is assumed of it:
        // it is named as unknown instead.
        let unknown = longest_or_first(&hop(Some(Wait::Unknown))).unwrap();
        assert!(unknown.assumed.is_empty());
    }

    /// The waits change which route wins, so the proved total is not the
    /// total less the waits (ros-contract #163, nros 241's probe): through /A,
    /// 10 ms with a 5 ms wait, 15; less the wait, 10; the search without
    /// waits goes through /B, 12.
    #[test]
    fn the_proved_total_is_searched_again_not_subtracted() {
        let g = Graph {
            route: Route::Latest,
            vertices: vec![
                stimulus("/s"),
                vertex("/A", Some(10.0)),
                vertex("/B", Some(12.0)),
                vertex("/end", Some(0.0)),
            ],
            edges: vec![
                Edge {
                    transport_ms: None,
                    ..edge(0, 1, Some(Wait::Known { ms: 5.0 }))
                },
                Edge {
                    transport_ms: None,
                    ..edge(0, 2, None)
                },
                Edge {
                    transport_ms: None,
                    ..edge(1, 3, None)
                },
                Edge {
                    transport_ms: None,
                    ..edge(2, 3, None)
                },
            ],
            ends: vec![3],
        };
        let found = longest_or_first(&g).unwrap();
        assert_eq!(found.total_ms, 15.0);
        assert!(found.vertices.iter().any(|(n, _)| n == "/A"));
        assert_eq!(found.assumed, ["the sampled read's wait of /A/p, 5 ms"]);
        assert_eq!(found.proved_total_ms, 12.0);
    }

    /// A stimulus starts the route at its publication: a start wait stated
    /// on it is charged nowhere, neither in the total nor in the sampling.
    #[test]
    fn a_stimulus_start_wait_is_charged_nowhere() {
        for wait in [Wait::Known { ms: 7.0 }, Wait::Unknown] {
            let mut g = hop(None);
            g.vertices[0].start = Some(Start {
                before_ms: 0.0,
                wait: Some(wait),
            });
            let found = longest_or_first(&g).unwrap();
            assert_eq!(found.total_ms, 5.0);
            assert_eq!(found.sampling_cost_ms, 0.0);
            assert_eq!(found.vertex_sampling_ms, [0.0, 0.0]);
            assert!(found.assumed.is_empty());
            assert!(found.unknown_reads.is_empty());
            assert_eq!(found.proved_total_ms, 5.0);
        }
    }
}
