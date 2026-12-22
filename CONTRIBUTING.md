# Contributing to Allium Tools

Read [AGENTS.md](AGENTS.md) for development conventions and the
[architecture overview](docs/project/architecture.md) for the larger picture.

## Pick a ticket

Start with the [roadmap](docs/project/plan.md) and the
[open issues](https://github.com/juxt/allium-tools/issues?q=is%3Aissue+is%3Aopen).
Choose a small, open item that matches the roadmap. Check the issue's
assignee, comments and linked pull requests before you start; leave work
already in progress to its contributor. Keep your PR focused and link the
ticket so reviewers can see the intended scope.

## Find the right workspace

| Path | What lives there |
| --- | --- |
| [`crates/allium-parser`](crates/allium-parser) | Rust lexer, parser, AST and structural diagnostics |
| [`crates/allium`](crates/allium) | Native `allium` CLI; Cargo package name `allium-cli` |
| [`crates/allium-wasm`](crates/allium-wasm) | Rust parser bindings built for Node.js as `packages/allium-parser-wasm` |
| [`packages/allium-lsp`](packages/allium-lsp) | TypeScript language server |
| [`extensions/allium`](extensions/allium) | VS Code integration and shared TypeScript language tools |

## Build and test

From the repository root with stable Rust:

```bash
cargo build --workspace
cargo test --workspace
```

The Node workspaces require the generated WASM parser, which is not checked in.
Use Node.js 20 (the version in [CI](.github/workflows/ci.yml)) and generate the
parser before installing dependencies. A development WASM build is enough for
local tests; rebuild it when the parser changes.

```bash
rustup target add wasm32-unknown-unknown
cargo install wasm-pack --locked
wasm-pack build crates/allium-wasm --dev --target nodejs --out-dir ../../packages/allium-parser-wasm
node <<'NODE'
const fs = require("node:fs");
const file = "./packages/allium-parser-wasm/package.json";
const pkg = JSON.parse(fs.readFileSync(file, "utf8"));
pkg.name = "allium-parser-wasm";
pkg.scripts = {build: "echo ok", test: "echo ok", lint: "echo ok"};
fs.writeFileSync(file, JSON.stringify(pkg, null, 2) + "\n");
NODE
npm ci
npm run build
npm run lint
npm test
```

Do not commit files generated under `packages/allium-parser-wasm`.

## Add a structural checker diagnostic

1. Confirm the expected behaviour in the [Allium v3 language reference](docs/allium-v3-language-reference.md).
2. For the native checker, add the AST-based check in
   [`analysis.rs`](crates/allium-parser/src/analysis.rs) and call it from
   `run_checks`. Use the nearby checks as examples for diagnostic code,
   severity and the source span.
3. Add focused tests for both the diagnostic and a valid case that must not
   trigger it. Start with `cargo test -p allium-parser`; use the
   [CLI tests](crates/allium/tests) if the change affects `allium check` output.
4. If the behaviour should also appear in editors, compare the
   [TypeScript analyzer](extensions/allium/src/language-tools/analyzer.ts).
   When changing that path, run the Node checks above as well. See
   [checker parity notes](docs/project/rust-checker-parity.md) for examples.

## Contribute a new editor integration

Thank you for your interest in expanding Allium support to more editors! This guide explains how to build and contribute a new editor integration.

### 1. What Allium Provides

Allium's core intelligence is exposed via two primary mechanisms:

#### Language Server (`allium-lsp`)

The LSP server implements the following capabilities:

- **Diagnostics**: Real-time error and warning reporting.
- **Hover**: Documentation and type information.
- **Go to Definition**: Cross-file symbol navigation.
- **Find References**: Project-wide usage discovery.
- **Rename**: Safe, workspace-aware renaming.
- **Formatting**: Document-wide style enforcement.
- **Code Actions**: Quick fixes and automated refactorings.
- **Document Symbols**: Hierarchical file outline.
- **Workspace Symbols**: Global symbol search.
- **Semantic Tokens**: Rich, syntax-aware highlighting.
- **Folding Ranges**: Logical block collapsing.
- **Completions**: Keyword and configuration key suggestions.

#### Tree-sitter Grammar ([tree-sitter-allium](https://github.com/juxt/tree-sitter-allium))

For fast, local syntax highlighting and structural navigation, Allium provides:

- **parser.c**: For native integrations (Emacs, Neovim).
- **tree-sitter-allium.wasm**: For web-based editors (VS Code).
- **Query Files**: Standard `highlights.scm`, `indents.scm`, and `folds.scm`.

### 2. Integration Strategy

Your integration should typically be a thin wrapper that:

1.  **Registers the `allium` filetype** (associated with `*.allium`).
2.  **Configures an LSP client** to launch `allium-lsp --stdio`.
3.  **Wires up Tree-sitter** for highlighting and indentation (if the editor supports it).

### 3. Repository Conventions

- **New Repository**: Create a new repo (e.g., `allium-<editor>` or `<editor>-allium`).
- **README**: Include a `README.md` explaining installation and setup.
- **Documentation**: Add a setup guide to `docs/editors/<editor>.md` in this repo, linking to the new repo.

### 4. Testing Your Integration

Before submitting a PR, verify the following features:

- Does the LSP server start automatically when an `.allium` file is opened?
- Are errors and warnings displayed correctly?
- Do "Go to Definition" and "Find References" work across multiple files?
- Is syntax highlighting accurate (test with `docs/project/specs/`)?
- Does formatting (`Ctrl+Shift+I` or equivalent) work?

### 5. Submission Checklist

- [ ] New repo created for the editor plugin.
- [ ] LSP client correctly configured for `allium-lsp`.
- [ ] Tree-sitter queries integrated (if applicable).
- [ ] `README.md` added to the new package.
- [ ] User guide added to `docs/editors/`.
- [ ] Integration tested with real Allium specifications.
- [ ] `AGENTS.md` and `README.md` at the root updated to include the new editor.
- [ ] All CI checks passing.
