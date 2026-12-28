//! Every route of a chain, one by one: [`every_route`] over a
//! [`route::Graph`].
//!
//! [`crate::search::longest_or_first`] answers "which route does the chain's
//! bound speak for". A realizer that gives one verdict per route needs the
//! other question answered, "which routes are there", and this is that
//! answer, over the same data. It returns each route's vertices and the
//! edges between them by index into the graph, so a caller reads each hop's
//! [`route::Edge`] for itself: `cache` and `wait` tell a sampled read from a
//! triggering one. It computes no total and gives no verdict.
//!
//! The routes are the ones the search ranks:
//!
//! - A route begins at a vertex that may start one: the stimulus, or a
//!   vertex with a [`route::Start`].
//! - A route never enters the stimulus: the chain starts at its publication,
//!   and nothing before it is the chain's.
//! - A start that is also reached from upstream begins a route of its own,
//!   and the routes through it from upstream are listed too, as the search
//!   keeps both.
//! - A route ends at any of [`route::Graph::ends`]. An end with edges onward
//!   is listed and the walk continues past it.
//!
//! **A cycle is skipped, not refused, and named.** An edge to a vertex
//! already on the route would repeat that vertex; the route does not take it,
//! and the edge is listed in [`Routes::closing_edges`]. A route is therefore
//! never longer than the graph has vertices. A verdict over these routes
//! speaks for one pass around each loop at most: no bound covers a loop
//! taken more than once, so a caller that finds `closing_edges` non-empty
//! must say so wherever it reports a bound.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::route;

/// One route from a start to an end.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Walk {
    /// The vertices, from the start, by index into [`route::Graph::vertices`].
    pub vertices: Vec<usize>,
    /// The edge taken into each vertex after the first, by index into
    /// [`route::Graph::edges`]: `edges[i]` goes from `vertices[i]` to
    /// `vertices[i + 1]`.
    pub edges: Vec<usize>,
}

/// Every route of a graph.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Routes {
    /// In a fixed order: by start vertex, then depth first, taking each
    /// vertex's edges in their order in the graph.
    pub routes: Vec<Walk>,
    /// The edges no route took because each would have repeated a vertex
    /// already on it, by index into [`route::Graph::edges`], ascending. Empty
    /// when the graph has no cycle.
    pub closing_edges: Vec<usize>,
}

/// Why [`every_route`] gave no list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EveryRouteError {
    /// No end is reached from a start.
    NoRoute,
    /// More routes than the caller's limit: a graph of `n` joins in a row
    /// has `2^n`. The limit is the caller's, so it is never a silent cut.
    TooMany { limit: usize },
}

/// Every route from a start to an end of `g`, at most `limit` of them.
pub fn every_route(g: &route::Graph, limit: usize) -> Result<Routes, EveryRouteError> {
    let n = g.vertices.len();
    let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, e) in g.edges.iter().enumerate() {
        if e.from < n && e.to < n {
            out[e.from].push(i);
        }
    }
    let ends: BTreeSet<usize> = g.ends.iter().copied().collect();
    let mut found = Routes::default();
    let mut closing: BTreeSet<usize> = BTreeSet::new();
    let starts = (0..n).filter(|&v| g.vertices[v].stimulus || g.vertices[v].start.is_some());
    for s in starts {
        let mut on = vec![false; n];
        let mut walk = Walk {
            vertices: vec![s],
            edges: Vec::new(),
        };
        on[s] = true;
        extend(
            g,
            &out,
            &ends,
            &mut on,
            &mut walk,
            &mut found,
            &mut closing,
            limit,
        )?;
    }
    if found.routes.is_empty() {
        return Err(EveryRouteError::NoRoute);
    }
    found.closing_edges = closing.into_iter().collect();
    Ok(found)
}

#[allow(clippy::too_many_arguments)]
fn extend(
    g: &route::Graph,
    out: &[Vec<usize>],
    ends: &BTreeSet<usize>,
    on: &mut [bool],
    walk: &mut Walk,
    found: &mut Routes,
    closing: &mut BTreeSet<usize>,
    limit: usize,
) -> Result<(), EveryRouteError> {
    let v = *walk.vertices.last().expect("a walk has a start");
    if ends.contains(&v) {
        if found.routes.len() == limit {
            return Err(EveryRouteError::TooMany { limit });
        }
        found.routes.push(walk.clone());
    }
    for &e in &out[v] {
        let to = g.edges[e].to;
        if g.vertices[to].stimulus {
            continue;
        }
        if on[to] {
            closing.insert(e);
            continue;
        }
        on[to] = true;
        walk.vertices.push(to);
        walk.edges.push(e);
        extend(g, out, ends, on, walk, found, closing, limit)?;
        walk.vertices.pop();
        walk.edges.pop();
        on[to] = false;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::route::{Edge, Graph, Route, Start, Vertex, Wait};

    fn vertex(node: &str) -> Vertex {
        Vertex {
            node: node.into(),
            path: Some("p".into()),
            exec_ms: Some(1.0),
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
            ..vertex(node)
        }
    }

    fn edge(from: usize, to: usize) -> Edge {
        Edge {
            from,
            to,
            transport_ms: Some(1.0),
            cache: None,
            wait: None,
        }
    }

    fn sampled(from: usize, to: usize) -> Edge {
        Edge {
            cache: Some("/cached".into()),
            wait: Some(Wait::Known { ms: 2.0 }),
            ..edge(from, to)
        }
    }

    fn graph(vertices: Vec<Vertex>, edges: Vec<Edge>, ends: Vec<usize>) -> Graph {
        Graph {
            route: Route::Latest,
            vertices,
            edges,
            ends,
        }
    }

    /// Both branches of a diamond are listed, each hop by its edge, so a
    /// sampled read is told from a triggering one by the edge it names.
    #[test]
    fn a_diamond_has_two_routes_and_each_hop_names_its_edge() {
        let g = graph(
            vec![stimulus("/a"), vertex("/b"), vertex("/c"), vertex("/d")],
            vec![edge(0, 1), sampled(0, 2), edge(1, 3), edge(2, 3)],
            vec![3],
        );
        let r = every_route(&g, 16).unwrap();
        assert_eq!(
            r.routes,
            [
                Walk {
                    vertices: vec![0, 1, 3],
                    edges: vec![0, 2],
                },
                Walk {
                    vertices: vec![0, 2, 3],
                    edges: vec![1, 3],
                },
            ]
        );
        assert!(r.closing_edges.is_empty());
        assert!(g.edges[r.routes[1].edges[0]].cache.is_some());
        assert!(g.edges[r.routes[0].edges[0]].cache.is_none());
    }

    /// A loop is taken at most once: the edge that would repeat a vertex is
    /// not taken, and it is named.
    #[test]
    fn a_cycle_is_skipped_and_named() {
        // a -> b -> c -> end, and c -> b closes a loop.
        let g = graph(
            vec![stimulus("/a"), vertex("/b"), vertex("/c"), vertex("/end")],
            vec![edge(0, 1), edge(1, 2), edge(2, 1), edge(2, 3)],
            vec![3],
        );
        let r = every_route(&g, 16).unwrap();
        assert_eq!(
            r.routes,
            [Walk {
                vertices: vec![0, 1, 2, 3],
                edges: vec![0, 1, 3],
            }]
        );
        assert_eq!(r.closing_edges, [2]);
    }

    /// Nothing enters the stimulus, and a start reached from upstream begins
    /// a route of its own beside the one through it.
    #[test]
    fn the_stimulus_is_never_entered_and_a_start_begins_its_own_route() {
        let mut mid = vertex("/mid");
        mid.start = Some(Start {
            before_ms: 0.0,
            wait: None,
        });
        let g = graph(
            vec![stimulus("/a"), mid, vertex("/end")],
            vec![edge(0, 1), edge(1, 0), edge(1, 2)],
            vec![2],
        );
        let r = every_route(&g, 16).unwrap();
        assert_eq!(
            r.routes,
            [
                Walk {
                    vertices: vec![0, 1, 2],
                    edges: vec![0, 2],
                },
                Walk {
                    vertices: vec![1, 2],
                    edges: vec![2],
                },
            ]
        );
        // The edge into the stimulus is not a loop: it is never taken.
        assert!(r.closing_edges.is_empty());
    }

    /// An end with edges onward is a route, and so is the longer one past it.
    #[test]
    fn an_end_with_edges_onward_is_listed_and_passed() {
        let g = graph(
            vec![stimulus("/a"), vertex("/b"), vertex("/c")],
            vec![edge(0, 1), edge(1, 2)],
            vec![1, 2],
        );
        let r = every_route(&g, 16).unwrap();
        assert_eq!(r.routes.len(), 2);
        assert_eq!(r.routes[0].vertices, [0, 1]);
        assert_eq!(r.routes[1].vertices, [0, 1, 2]);
    }

    /// The caller's limit is never a silent cut, and no route is an error.
    #[test]
    fn too_many_routes_and_no_route_are_errors() {
        // Three diamonds in a row: 8 routes.
        let mut vertices = vec![stimulus("/s")];
        let mut edges = Vec::new();
        let mut at = 0;
        for i in 0..3 {
            let (b, c, d) = (at + 1, at + 2, at + 3);
            vertices.extend([
                vertex(&format!("/b{i}")),
                vertex(&format!("/c{i}")),
                vertex(&format!("/d{i}")),
            ]);
            edges.extend([edge(at, b), edge(at, c), edge(b, d), edge(c, d)]);
            at = d;
        }
        let g = graph(vertices, edges, vec![at]);
        assert_eq!(every_route(&g, 8).unwrap().routes.len(), 8);
        assert_eq!(
            every_route(&g, 7),
            Err(EveryRouteError::TooMany { limit: 7 })
        );
        let g = graph(vec![stimulus("/a"), vertex("/b")], vec![], vec![1]);
        assert_eq!(every_route(&g, 8), Err(EveryRouteError::NoRoute));
    }
}
