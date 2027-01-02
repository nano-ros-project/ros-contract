use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Map, Value};

use crate::{
    error::{EncodeError, ParseError, Refusal},
    format::{BelowCase, ClusterCase, CoreCase, PoolCase, SystemCase, TwcaCase},
    rules::{self, CoreView, Mode},
};

/// One input line of `rta-check`: a case, which carries its format number.
// A line is built once and written once; boxing the larger cases would
// only add a step to every match.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Line {
    /// Formats 1 to 5: one core.
    Core(CoreCase),
    /// Format 8: one core with deadline-miss claims.
    Twca(TwcaCase),
    /// Formats 6, 7, 10, 13 and 18: a system of cores and streams.
    System(SystemCase),
    /// Formats 9, 12 and 15 to 17: a cluster under global fixed priority.
    Cluster(ClusterCase),
    /// Format 11: a pool of workers.
    Pool(PoolCase),
    /// Format 14: a core below a pool.
    Below(BelowCase),
}

impl Line {
    /// The case's format number.
    pub fn format(&self) -> u64 {
        match self {
            Line::Core(c) => c.format,
            Line::Twca(c) => c.format,
            Line::System(c) => c.format,
            Line::Cluster(c) => c.format,
            Line::Pool(c) => c.format,
            Line::Below(c) => c.format,
        }
    }

    /// The case's `id`, the key its answers are joined on.
    pub fn id(&self) -> &str {
        match self {
            Line::Core(c) => &c.id,
            Line::Twca(c) => &c.id,
            Line::System(c) => &c.id,
            Line::Cluster(c) => &c.id,
            Line::Pool(c) => &c.id,
            Line::Below(c) => &c.id,
        }
    }

    fn check(&self, mode: Mode) -> Result<(), Refusal> {
        match self {
            Line::Core(c) => {
                if !(1..=5).contains(&c.format) && c.format != 23 {
                    return Err(Refusal::new(
                        "format",
                        format!(
                            "a core case is format 1 to 5 or 23, not {}; a format 8 case is a TwcaCase",
                            c.format
                        ),
                    ));
                }
                rules::core(&CoreView::of_core(c), false, "")
            }
            Line::Twca(c) => {
                if c.format != 8 {
                    return Err(Refusal::new(
                        "format",
                        format!("a case with twca blocks is format 8, not {}", c.format),
                    ));
                }
                rules::core(&CoreView::of_twca(c), false, "")
            }
            Line::System(c) => rules::system(c),
            Line::Cluster(c) => rules::cluster(c, mode),
            Line::Pool(c) => rules::pool(c, mode, ""),
            Line::Below(c) => rules::below(c, mode),
        }
    }

    /// Writes the case as one JSON line, without a trailing newline.
    ///
    /// Refuses a key the case's format does not define (`np` in format 9,
    /// `set_late` below format 5, `routes` in format 6), a key the format
    /// requires and the case leaves out (`r_ends` from format 4, `irq`
    /// from format 12), and every other shape the checker refuses when it
    /// decodes. What it cannot refuse is a case the checker refuses by
    /// computing: a `set_late` task whose lateness is not covered.
    pub fn to_line(&self) -> Result<String, EncodeError> {
        self.check(Mode::Write)?;
        let out = match self {
            Line::Core(c) => to_string(c),
            Line::Twca(c) => to_string(c),
            Line::System(c) => to_string(c),
            Line::Cluster(c) => to_string(c),
            Line::Pool(c) => to_string(c),
            Line::Below(c) => to_string(c),
        };
        out.map_err(|e| EncodeError::Json(e.to_string()))
    }

    /// Reads one line, as the checker would.
    ///
    /// The shape is chosen as the checker chooses it: a line with a
    /// `streams` key is a system, whatever its format; otherwise the
    /// format number picks the shape. A key the checker does not read is
    /// ignored, as the checker ignores it, and is lost: it is not written
    /// back by [`Line::to_line`]. A key it refuses in that place is
    /// refused here.
    pub fn parse(line: &str) -> Result<Line, ParseError> {
        let v: Value =
            serde_json::from_str(line.trim()).map_err(|e| ParseError::NotJson(e.to_string()))?;
        let Some(o) = v.as_object() else {
            return Err(ParseError::Shape("a case is a JSON object".into()));
        };
        let line = if o.contains_key("streams") {
            if let Some(Value::Array(cs)) = o.get("cases") {
                for (c, case) in cs.iter().enumerate() {
                    if let Some(co) = case.as_object() {
                        core_raw(co, 5, &format!("cases[{c}]."))?;
                    }
                }
            }
            system_raw(o)?;
            Line::System(from_value(v)?)
        } else {
            let fmt = o.get("format").and_then(Value::as_u64);
            match fmt {
                Some(9 | 12 | 15 | 16 | 17) => {
                    if !matches!(fmt, Some(15..=17)) {
                        cluster_raw(o)?;
                    }
                    Line::Cluster(from_value(v)?)
                }
                Some(11) => Line::Pool(from_value(v)?),
                Some(14) => {
                    if let Some(Value::Object(co)) = o.get("core") {
                        let f = co.get("format").and_then(Value::as_u64).unwrap_or(0);
                        core_raw(co, f, "core.")?;
                    }
                    Line::Below(from_value(v)?)
                }
                Some(8) => {
                    core_raw(o, 8, "")?;
                    Line::Twca(from_value(v)?)
                }
                Some(f @ (1..=5 | 23)) => {
                    core_raw(o, f, "")?;
                    Line::Core(from_value(v)?)
                }
                Some(f) => {
                    return Err(Refusal::new(
                        "format",
                        format!("{f} is not a format this checker knows"),
                    )
                    .into());
                }
                None => {
                    return Err(match o.get("format") {
                        None => Refusal::new("format", "missing"),
                        Some(_) => Refusal::new("format", "not a natural number"),
                    }
                    .into());
                }
            }
        };
        line.check(Mode::Read)?;
        Ok(line)
    }
}

fn to_string<T: Serialize>(t: &T) -> serde_json::Result<String> {
    serde_json::to_string(t)
}

fn from_value<T: DeserializeOwned>(v: Value) -> Result<T, ParseError> {
    serde_json::from_value(v).map_err(|e| ParseError::Shape(e.to_string()))
}

/// The refusals of one core that the typed structs cannot see, because
/// the struct of that format has no place for the key: `reduction`
/// anywhere (stated with any value, `null` included) and a `twca` block
/// outside format 8.
fn core_raw(o: &Map<String, Value>, fmt: u64, p: &str) -> Result<(), ParseError> {
    let in_facts = o
        .get("facts")
        .and_then(Value::as_object)
        .is_some_and(|f| f.contains_key("reduction"));
    if o.contains_key("reduction") || in_facts {
        return Err(Refusal::new(
            format!("{p}reduction"),
            "a pool is stated as a format 11 case, not as a marker on a core",
        )
        .into());
    }
    if fmt != 8
        && let Some(Value::Array(cs)) = o.get("claims")
    {
        for (k, c) in cs.iter().enumerate() {
            if c.get("twca").is_some_and(|t| !t.is_null()) {
                return Err(Refusal::new(
                    format!("{p}claims[{k}].twca"),
                    format!("format {fmt} has no twca block; state format 8"),
                )
                .into());
            }
        }
    }
    Ok(())
}

/// A format 19 route states `hops` or `streams`, not both; the typed route
/// cannot tell an absent `streams` from an empty one.
fn system_raw(o: &Map<String, Value>) -> Result<(), ParseError> {
    if let Some(Value::Array(rs)) = o.get("routes") {
        for (k, r) in rs.iter().enumerate() {
            if r.get("hops").is_some_and(|h| !h.is_null()) && r.get("streams").is_some() {
                return Err(Refusal::new(
                    format!("routes[{k}].hops"),
                    "state hops or streams, not both",
                )
                .into());
            }
        }
    }
    Ok(())
}

/// Formats 9 and 12 refuse a task that names `np`, `requests` or `nests` with any
/// value, `null` included, which the typed struct would read as absent.
fn cluster_raw(o: &Map<String, Value>) -> Result<(), ParseError> {
    let tasks = o
        .get("facts")
        .and_then(|f| f.get("tasks"))
        .and_then(Value::as_array);
    for (m, t) in tasks.into_iter().flatten().enumerate() {
        if t.get("np").is_some() || t.get("requests").is_some() || t.get("nests").is_some() {
            return Err(Refusal::new(
                format!("facts.tasks[{m}].np"),
                "np, requests and nests are read only in formats 15 to 17",
            )
            .into());
        }
    }
    Ok(())
}
