use wasm_bindgen::prelude::*;

/// Parse an Allium source string and return the AST as JSON.
#[wasm_bindgen]
pub fn parse(source: &str) -> String {
    let result = allium_parser::parse(source);
    serde_json::to_string(&result).unwrap_or_else(|e| {
        format!(r#"{{"error":"serialisation failed: {e}"}}"#)
    })
}

/// The domain model of an Allium source string, as JSON: what `allium model`
/// prints, without the parse diagnostics, which `parse` already returns.
#[wasm_bindgen]
pub fn model(source: &str) -> String {
    let result = allium_parser::parse(source);
    let model = allium_parser::extract_domain_model(&result.module, source);
    serde_json::to_string(&model).unwrap_or_else(|e| {
        format!(r#"{{"error":"serialisation failed: {e}"}}"#)
    })
}

/// The test plan of an Allium source string, as JSON: what `allium plan`
/// prints, without the parse diagnostics, which `parse` already returns.
#[wasm_bindgen]
pub fn plan(source: &str) -> String {
    let result = allium_parser::parse(source);
    let plan = allium_parser::generate_test_plan(&result.module, source);
    serde_json::to_string(&plan).unwrap_or_else(|e| {
        format!(r#"{{"error":"serialisation failed: {e}"}}"#)
    })
}
