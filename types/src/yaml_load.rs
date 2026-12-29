//! Loading a contract's YAML so that a predicate's quoting survives (rlm #170).
//!
//! `yaml_rust2`'s tree keeps no scalar style: `equals: LAND` and
//! `equals: "LAND"` both load as `Yaml::String("LAND")`. A predicate needs
//! the difference, because a quoted scalar is a string literal and a plain
//! upper snake case name is a message constant (contract-semantics 4.3,
//! since v0.3.77). This loader sees the event stream, and wraps a quoted
//! value of an `equals:` or `not_equals:` key that would otherwise read as a
//! constant name in a one-entry mapping keyed [`QUOTED_MARK`]. Only
//! `parse_predicate_map` reads that mapping. Every other value, and every
//! value under any other key, loads exactly as `YamlLoader` loads it.

use yaml_rust2::parser::{Event, MarkedEventReceiver, Parser};
use yaml_rust2::scanner::{Marker, ScanError, TScalarStyle};
use yaml_rust2::{Yaml, YamlLoader};

/// The key of the mapping a quoted constant-like predicate value is wrapped
/// in. It starts with NUL, which a plain YAML scalar cannot hold.
pub(crate) const QUOTED_MARK: &str = "\u{0}rlm-quoted";

/// The predicate keys whose value may be a string or a constant name. The
/// ordering operators compare numbers only.
const STRING_OPS: [&str; 2] = ["equals", "not_equals"];

/// Upper snake case, the form `PredicateValue::from_text` reads as a
/// message constant name.
pub(crate) fn looks_like_constant(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && chars.all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

enum Frame {
    Map {
        expect_key: bool,
        key: Option<String>,
    },
    Seq,
}

struct StyleLoader {
    inner: YamlLoader,
    stack: Vec<Frame>,
}

impl StyleLoader {
    /// A value of the innermost mapping is complete: the next scalar is a key.
    fn value_done(&mut self) {
        if let Some(Frame::Map { expect_key, .. }) = self.stack.last_mut() {
            *expect_key = true;
        }
    }

    fn in_key_position(&self) -> bool {
        matches!(
            self.stack.last(),
            Some(Frame::Map {
                expect_key: true,
                ..
            })
        )
    }

    fn under_string_op(&self) -> bool {
        matches!(
            self.stack.last(),
            Some(Frame::Map { expect_key: false, key: Some(k) }) if STRING_OPS.contains(&k.as_str())
        )
    }
}

impl MarkedEventReceiver for StyleLoader {
    fn on_event(&mut self, ev: Event, mark: Marker) {
        match ev {
            Event::MappingStart(..) => {
                self.inner.on_event(ev, mark);
                self.stack.push(Frame::Map {
                    expect_key: true,
                    key: None,
                });
            }
            Event::SequenceStart(..) => {
                self.inner.on_event(ev, mark);
                self.stack.push(Frame::Seq);
            }
            Event::MappingEnd | Event::SequenceEnd => {
                self.inner.on_event(ev, mark);
                self.stack.pop();
                self.value_done();
            }
            Event::Scalar(value, style, aid, tag) => {
                if self.in_key_position() {
                    if let Some(Frame::Map { expect_key, key }) = self.stack.last_mut() {
                        *expect_key = false;
                        *key = Some(value.clone());
                    }
                    self.inner
                        .on_event(Event::Scalar(value, style, aid, tag), mark);
                    return;
                }
                if style != TScalarStyle::Plain
                    && tag.is_none()
                    && self.under_string_op()
                    && looks_like_constant(&value)
                {
                    self.inner.on_event(Event::MappingStart(aid, None), mark);
                    self.inner.on_event(
                        Event::Scalar(QUOTED_MARK.to_string(), TScalarStyle::DoubleQuoted, 0, None),
                        mark,
                    );
                    self.inner
                        .on_event(Event::Scalar(value, style, 0, None), mark);
                    self.inner.on_event(Event::MappingEnd, mark);
                } else {
                    self.inner
                        .on_event(Event::Scalar(value, style, aid, tag), mark);
                }
                self.value_done();
            }
            Event::Alias(_) => {
                self.inner.on_event(ev, mark);
                self.value_done();
            }
            _ => self.inner.on_event(ev, mark),
        }
    }
}

/// Load YAML documents as `YamlLoader::load_from_str` does, except that a
/// quoted constant-like value of `equals:`/`not_equals:` keeps its quoting.
/// Errors are `YamlLoader`'s own: the source is loaded by it first.
pub(crate) fn load_from_str(source: &str) -> Result<Vec<Yaml>, ScanError> {
    let plain = YamlLoader::load_from_str(source)?;
    if !source.contains('"') && !source.contains('\'') {
        return Ok(plain);
    }
    let mut loader = StyleLoader {
        inner: YamlLoader::default(),
        stack: Vec::new(),
    };
    Parser::new(source.chars()).load(&mut loader, true)?;
    Ok(loader.inner.documents().to_vec())
}

/// The text of a value [`load_from_str`] wrapped: a quoted scalar.
pub(crate) fn quoted_text(v: &Yaml) -> Option<&str> {
    let Yaml::Hash(h) = v else { return None };
    if h.len() != 1 {
        return None;
    }
    let (k, v) = h.iter().next()?;
    match (k, v) {
        (Yaml::String(k), Yaml::String(t)) if k == QUOTED_MARK => Some(t),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_quoted_constant_like_value_of_a_string_op_is_wrapped() {
        let src = "a: { equals: \"LAND\" }\nb: { equals: LAND }\nc: { not_equals: 'MODE_2' }\n\
                   d: { equals: \"land\" }\ne: { name: \"LAND\" }\nf: [\"LAND\"]\n\
                   g: { equals: \"5\" }\n";
        let doc = &load_from_str(src).unwrap()[0];
        assert_eq!(quoted_text(&doc["a"]["equals"]), Some("LAND"));
        assert_eq!(doc["b"]["equals"], Yaml::String("LAND".into()));
        assert_eq!(quoted_text(&doc["c"]["not_equals"]), Some("MODE_2"));
        assert_eq!(doc["d"]["equals"], Yaml::String("land".into()));
        assert_eq!(doc["e"]["name"], Yaml::String("LAND".into()));
        assert_eq!(doc["f"][0], Yaml::String("LAND".into()));
        assert_eq!(doc["g"]["equals"], Yaml::String("5".into()));
    }

    #[test]
    fn a_tree_with_no_quoted_constant_is_the_plain_loader_s() {
        let src =
            "x:\n  - { equals: A, k: [1, \"two\", {q: 'r'}] }\n  - &a { equals: \"b\" }\n  - *a\n";
        assert_eq!(
            load_from_str(src).unwrap(),
            YamlLoader::load_from_str(src).unwrap()
        );
    }

    #[test]
    fn a_syntax_error_is_the_plain_loader_s() {
        let src = "a: \"unterminated\n";
        assert_eq!(
            load_from_str(src).unwrap_err().to_string(),
            YamlLoader::load_from_str(src).unwrap_err().to_string()
        );
    }
}
