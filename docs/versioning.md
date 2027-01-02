# Versioning policy

The Allium language is at version 3. All packages in this repo share a single version that tracks the language.

## Packages

| Package | Manifest | Version source |
|---|---|---|
| allium-parser | `crates/allium-parser/Cargo.toml` | Cargo workspace (`Cargo.toml`) |
| allium (Rust CLI) | `crates/allium/Cargo.toml` | Cargo workspace (`Cargo.toml`) |
| allium-lsp | `packages/allium-lsp/package.json` | Hardcoded |
| allium-vscode | `extensions/allium/package.json` | Hardcoded |

The canonical version lives in two places:

- `Cargo.toml` workspace version (Rust crates)
- `package.json` root version (npm packages)

These two must always agree.

The CLI requires the parser at exactly the workspace version, through `allium-parser` in `[workspace.dependencies]`, so a published `allium-cli` always builds against the parser released with it. `scripts/version-bump.mjs` moves that requirement with the version, and Cargo refuses to build if the two disagree.

## Using allium-parser as a library

Programs can call `allium-parser` directly: `parse`, the analysis functions, `extract_domain_model` and `generate_test_plan`. Within a major version, the domain model and test plan only gain fields and variants. Their types are marked `#[non_exhaustive]`, so adding one doesn't break code built against an earlier release, and their JSON form, which `allium model` and `allium plan` print, follows the same rule. Removing or renaming a field, or changing what it means, waits for the next major version.

The AST in `allium_parser::ast` is different, because it mirrors the grammar. A language change can add a node or variant in a minor release, as `Signature` did in 3.8.0, so code that matches on AST nodes should expect new ones.

## External editor plugins

Editor plugins in separate repos version independently and note compatible core versions in their README.

| Package | Repo |
|---|---|
| tree-sitter-allium | [juxt/tree-sitter-allium](https://github.com/juxt/tree-sitter-allium) |
| allium-mode | [juxt/allium-mode](https://github.com/juxt/allium-mode) |
| nvim-allium | [juxt/nvim-allium](https://github.com/juxt/nvim-allium) |

## Bumping versions

Use `scripts/version-bump.mjs` to update all package versions:

```bash
# Set all packages to 3.1.0
./scripts/version-bump.mjs 3.1.0

# Dry run — show what would change without writing
./scripts/version-bump.mjs --dry-run 3.1.0
```

The script also moves the versions in `Cargo.lock` and `package-lock.json`. CI runs `node scripts/check-versions.mjs`, which fails if any manifest or lockfile has a different version from the rest.

## Major language version release checklist

When the Allium language version changes (e.g. v2 → v3):

1. Run `scripts/version-bump.mjs <new-version>` to update all manifests.
2. Update the language version statement at the top of this file.
3. Update the "Compatibility" line in each external editor plugin README.
4. CI publishes the release, the crates and the Homebrew formula automatically. See `docs/releasing.md` for the full steps.

## Rules

1. A grammar or language-level change bumps the minor (or major) version.
2. A bugfix bumps the patch version.
3. All packages in this repo share the same version.
4. The two canonical version sources (Cargo workspace, root package.json) must always agree.
