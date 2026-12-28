//! The TOML parser's tree as ours. Verus checks neither the parser, the `toml`
//! crate, nor the copying here; what the tree means is checked from there on.

use crate::load::Node;
use vstd::prelude::*;

verus! {

/// The tree of a TOML document, or nothing if `text` is not one.
#[cfg_attr(verus_only, verifier::external)]
pub fn parse(text: &[u8]) -> Option<Node> {
    let text = std::str::from_utf8(text).ok()?;
    let document: toml::Table = toml::from_str(text).ok()?;
    Some(node(toml::Value::Table(document)))
}

#[cfg_attr(verus_only, verifier::external)]
fn node(value: toml::Value) -> Node {
    match value {
        toml::Value::String(text) => Node::Text(text.chars().collect()),
        toml::Value::Integer(number) => Node::Number(number),
        toml::Value::Boolean(flag) => Node::Flag(flag),
        toml::Value::Array(items) => Node::List(items.into_iter().map(node).collect()),
        toml::Value::Table(table) => Node::Table(
            table
                .into_iter()
                .map(|(key, value)| (key.chars().collect(), node(value)))
                .collect(),
        ),
        toml::Value::Float(_) | toml::Value::Datetime(_) => Node::Other,
    }
}

} // verus!
