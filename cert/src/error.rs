use std::fmt;

/// A line refused for its shape: a key its format does not read, a missing
/// required key, an index out of range, or a value the format rules out.
/// `path` names the key as the checker's own errors do (`facts.tasks[1].np`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub path: String,
    pub reason: String,
}

impl Refusal {
    pub(crate) fn new(path: impl Into<String>, reason: impl Into<String>) -> Self {
        Refusal {
            path: path.into(),
            reason: reason.into(),
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.reason)
    }
}

impl std::error::Error for Refusal {}

/// Why [`crate::Line::to_line`] wrote nothing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EncodeError {
    /// The case states something its format does not define, or leaves
    /// out something it requires; the checker would refuse the line.
    Refused(Refusal),
    /// serde_json could not write the value.
    Json(String),
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::Refused(r) => write!(f, "refused: {r}"),
            EncodeError::Json(e) => write!(f, "not written: {e}"),
        }
    }
}

impl std::error::Error for EncodeError {}

impl From<Refusal> for EncodeError {
    fn from(r: Refusal) -> Self {
        EncodeError::Refused(r)
    }
}

/// Why [`crate::Line::parse`] or [`crate::Answers::parse`] read nothing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParseError {
    /// The text is not one JSON value.
    NotJson(String),
    /// The JSON does not have the shape of any case or answer: a required
    /// key missing, a value of the wrong type, an unknown enum word.
    Shape(String),
    /// The shape reads, and the format's rules refuse it.
    Refused(Refusal),
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::NotJson(e) => write!(f, "not JSON: {e}"),
            ParseError::Shape(e) => write!(f, "not a case of this shape: {e}"),
            ParseError::Refused(r) => write!(f, "refused: {r}"),
        }
    }
}

impl std::error::Error for ParseError {}

impl From<Refusal> for ParseError {
    fn from(r: Refusal) -> Self {
        ParseError::Refused(r)
    }
}
