use dafny_generated::CardCatalog::{self, CardDefinition, ParsedCatalog, ParsedStrategy};
use dafny_generated::TurnEngine::Strategy;
use dafny_runtime::{
    dafny_runtime_conversions::unicode_chars_true::string_to_dafny_string, Rc, Sequence,
};
use std::collections::HashSet;
use std::path::PathBuf;

/// Find the shared catalog beside the repository's build tree, or use the configured file.
fn catalog_path() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("MTG_CARD_CATALOG") {
        return Ok(PathBuf::from(path));
    }
    find_data_file("cards.tsv")
}

fn find_data_file(name: &str) -> Result<PathBuf, String> {
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let cwd = std::env::current_dir().map_err(|error| error.to_string())?;
    executable
        .ancestors()
        .skip(1)
        .chain(cwd.ancestors())
        .map(|dir| dir.join(name))
        .find(|path| path.is_file())
        .ok_or_else(|| format!("data file {name} not found"))
}

/// Read the external catalog and validate its records through the generated Dafny parser.
pub fn load_definitions() -> Result<Sequence<Rc<CardDefinition>>, String> {
    let path = catalog_path()?;
    let content = std::fs::read_to_string(&path)
        .map_err(|error| format!("read card catalog {path:?}: {error}"))?;
    let rows =
        Sequence::from_array_owned(content.split('\n').map(string_to_dafny_string).collect());
    let parsed = CardCatalog::_default::ParseCatalog(&rows);
    let definitions = match parsed.as_ref() {
        ParsedCatalog::Catalog { definitions } => definitions.clone(),
        ParsedCatalog::InvalidCatalog { line, reason } => {
            return Err(format!("{}:{line:?}: {}", path.display(), text(reason)));
        }
    };
    let mut names = HashSet::new();
    for card in definitions.iter() {
        let name = text(card.name());
        let normalized = normalized_card_name(&name);
        if normalized.is_empty() || !names.insert(normalized) {
            return Err(format!(
                "{}: ambiguous printed card name {name:?}",
                path.display()
            ));
        }
    }
    Ok(definitions)
}

/// Convert a generated Dafny string into a native string.
pub fn text(value: &Sequence<dafny_runtime::DafnyChar>) -> String {
    value.iter().map(|character| character.0).collect()
}

/// Match printed card names independent of case and whitespace.
pub fn normalized_card_name(name: &str) -> String {
    name.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

/// Load a strategy using the same Dafny parser on both native targets.
pub fn load_strategy(path: Option<&str>) -> Result<Rc<Strategy>, String> {
    let path = match path
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("MTG_STRATEGY").map(PathBuf::from))
    {
        Some(path) => path,
        None => find_data_file("strategies/aggro.toml")?,
    };
    let content = std::fs::read_to_string(&path)
        .map_err(|error| format!("read strategy {path:?}: {error}"))?;
    let rows =
        Sequence::from_array_owned(content.split('\n').map(string_to_dafny_string).collect());
    match CardCatalog::_default::ParseStrategy(&rows).as_ref() {
        ParsedStrategy::ValidStrategy { policy } => Ok(policy.clone()),
        ParsedStrategy::InvalidStrategy { line, reason } => {
            Err(format!("{}:{line:?}: {}", path.display(), text(reason)))
        }
    }
}
