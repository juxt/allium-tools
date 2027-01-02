# Changelog

Behaviour changes worth knowing before you upgrade. Releases ship from a single version tag, see `docs/releasing.md`.

## Unreleased

`allium model --format mermaid` prints the domain model as a Mermaid class diagram: entities and value types with their fields, enums, and an association for each relationship or field typed by another entity or value type, labelled with its multiplicity. A spec with nothing to draw prints a Mermaid note saying so, so the diagram is valid and says why it is empty. Diagnostics go to stderr, as with `plan --format tsv`. `--format json` is the default and unchanged. (#159)

`SHA256SUMS.txt` on each GitHub release now covers every file, including the CLI binaries. It listed only the VS Code extension and the language server. (#148)

The Homebrew formula now has checksums for Intel macOS and x86_64 Linux. The release workflow left both empty, so Homebrew could not verify those downloads. (#148)

## 3.10.0

`allium check` reports `allium.rule.undefinedBinding` for an unbound name used only through a method call (`command_args.contains(...)`), not just through member access (`flags.size`). Six specs under `docs/project/specs/` relied on the gap and now take `command_args` as a trigger parameter. (#142)

`check` now reports `allium.reference.unknownName` for a lowercase qualified name such as `team/name` when the imported module offers no name of that spelling (#141). Default instances and `config` still resolve. Because `team/name` parses like a division, it counts as a qualified reference only when written without spaces and where no field, parameter or other binding named `team` is in scope. `team / name` is always arithmetic.

`allium model` and `allium plan` are now library calls as well: `allium_parser::extract_domain_model` and `allium_parser::generate_test_plan` take a parsed module and its source and return what the commands print, apart from the parse diagnostics, which `allium_parser::parse` already returns. The two modules moved from the `allium-cli` binary into `allium-parser` unchanged, so a program can build on them without launching the CLI, and the WASM bindings gain `model` and `plan` beside `parse`. A test runs both commands over the parser fixtures and the project specs and compares their output with the library's. The returned types are `#[non_exhaustive]`; `docs/versioning.md` describes what the library keeps stable within a major version.

`allium-cli` now requires `allium-parser` at exactly its own version rather than any 3.x from 3.0.0 on, which would have let it build against a parser without these modules. `scripts/version-bump.sh` moves the requirement with the release version.

## 3.9.0

Allium no longer reads meaning from English plural names (ALP-30). A relationship states its cardinality in its type: `invitation: Invitation? with candidacy = this` is at most one and `slots: Set<InterviewSlot> with candidacy = this` any number, whatever the field is called. All instances of an entity are written with its name, `for user in User where ...` or `alias/Ticket`. Existing specs keep their meaning: a bare `slots: InterviewSlot with ...` still takes its cardinality from its name and `Users` still means every `User`, but both now warn (`allium.relationship.implicitCardinality`, `allium.collection.pluralName`) with the form to write, and the language server offers it as a quick fix. A relationship name that reads as neither singular nor plural gets both fixes and no default. Any other relationship type, such as `List<T>`, is an error (`allium.relationship.invalidType`), a relationship's target must be declared, and an undeclared capitalised name where a collection is expected, such as `People` in a spec that declares `Person`, warns as `allium.collection.unknownEntity`. A misspelt qualified collection (`tickets/Tikets`) is now reported as an unknown name instead of being exempt (#82). The language server drops its "relationship target looks plural" warning (`allium.relationship.nonSingularTarget`). `allium plan` words a relationship's obligation by its cardinality, the same for the bare and explicit forms, and `allium model` gives each relationship a `cardinality`.

The language server now uses the CLI's codes for an undeclared type or import alias wherever it appears: `allium.type.undefinedReference` replaces `allium.relationship.undefinedTarget`, and `allium.reference.undefinedImportedAlias` replaces the `type.`, `rule.`, `default.` and `relationship.` variants. Update any `allium-ignore` comments that name the old codes.

The language server placed diagnostics from the parser at the wrong position in files containing non-ASCII text, because the parser reports byte offsets. It now converts them.

## 3.8.0

Contract signatures are checked. The types a signature names, as parameters, return types or generic arguments, count as references, so a value or enum used only as a return type is no longer reported unused (#106). An undeclared type in a signature or contract field is now an error (validation rule 42): a spec that names an imported type there without its alias (`Report` rather than `core/Report`) will start failing `check`, as entity fields already did. `allium parse` gives each signature its own `Signature` node with typed parameters and a return type, where before it was misread as a projection. The unused message now names an enum as an enum rather than a value.

3.7.0 rejected `team.name` whenever a `use` alias was spelled `team`, even where `team` was a field, a `for` variable or a lambda parameter, and suggested a rewrite that changed the meaning (#137). The check now resolves the name by scope: any binding with the alias's name shadows it, and only a dotted reference that can only mean the alias is an error.

A variant's body is now read as its fields. The parser took `variant Leaf : Node { ... }` for a join lookup on `Node`, so every variant had no fields as far as the checks were concerned. Variant fields are now checked like entity fields, so an unused one draws `allium.field.unused`.

Open questions are reported at info severity rather than warning. They are written on purpose and stay until answered, so a warning treated a deliberate marker as a defect and failed `check` runs that fail on warnings.

A Nix flake packages the CLI and the language server: `nix profile install github:juxt/allium-tools`.

A qualified config reference `alias/config.param` whose `param` the aliased module's config block does not declare is now reported as `allium.config.undefinedReference` (warning), as a local `config.param` already was. It is checked in rules, invariants and config defaults, when the aliased module is in the check set. Because `check` exits 1 on warnings, a spec with such a reference now fails the check (#135).

`allium plan` now emits obligations for named prose annotations. Each `@guarantee` in a surface gives `surface-guarantee.<Surface>.<Guarantee>` (category `surface_guarantee`), and each `@invariant` in a contract gives `contract-invariant.<Contract>.<Invariant>` (category `contract_invariant`). The annotation's prose, whitespace collapsed, is the obligation's `expression`. `@guidance` still gives no obligation. Tools that check plan coverage can now see these annotations.

## 3.7.2

3.7.1 also reached crates.io only: the Homebrew bottle job asked for a macOS 14 runner, which GitHub retired in November 2026. Bottles are now built on macOS 15, so macOS 14 installs through Homebrew build from source. 3.7.2 is the same release as 3.7.0.

## 3.7.1

3.7.0 reached crates.io but not GitHub releases, the VS Code extension or Homebrew: the extension failed to package because a stale npm override pinned the packaging tool's `minimatch` to an incompatible version. 3.7.1 is the same release with the override removed.

## 3.7.0

`allium plan --format tsv` prints one obligation per line, with id, category, source construct, description and expression as tab-separated columns, so `grep`, `cut`, `sort` and `comm` can select, count and compare obligations. JSON stays the default. The positional obligations now carry the text they test as `expression`, so two from the same rule can be told apart: the `requires` clause for `rule-failure.<Rule>.<n>`, and the `.created(...)` calls for `rule-entity-creation.<Rule>.<n>`. Comments are dropped and whitespace is collapsed, so editing a comment or re-indenting leaves the text unchanged.

The new `allium diff old new` compares the test obligations of two specs, or of two `allium plan` outputs in either format, and works out which it has been given from the content. It prints one line per difference in the style of `git diff --name-status`: `A`, `D`, `M`, and `R` for an obligation whose content now sits under another id, as happens when a clause is added above it. `--format json` gives the same result as JSON. It exits 0 when there are no differences, 1 when there are and 2 on an error (#116).

A dot-method on a collection that is not one of the built-ins (`.count`, `.any()`, `.all()`, `.first`, `.last`, `.unique`, `.add()`, `.remove()`) is now an error, `allium.collection.unknownMethod`, as language reference rule 14a requires. Write domain operations as black box functions instead: `sum(sections, s => s.words)`, not `sections.sum(...)`. The check fires only where the receiver is certainly a collection: a `Set<T>` or `List<T>` field, a projection, a relationship whose name is the plural of its target, or an entity collection. Specs that use other dot-methods on these will now fail the check. The repo's copy of the language reference gains rule 14a, which it was missing (#110).

A declared edge in a status transition graph that no rule produces is now reported as `allium.status.unwitnessedTransition` (warning), as language reference rule 7c requires. A rule that assigns a status without a guard on the start state counts as producing every edge into that status. Because `check` exits 1 on warnings, a spec with an unwitnessed edge now fails the check (#105).

The dotted form `alias.Name` is no longer treated as a cross-module reference. The language has only ever written these as `alias/Name`. When the name before the dot is a `use` alias, `allium check` now reports `allium.reference.dottedAlias` (error) and points to the slash form, and the dotted form no longer stops the imported declaration being reported unused. Member access through any other name, such as `properties.Status` on a field, is ordinary member access and no longer draws `allium.reference.undefinedImportedAlias` (#97).

Five checker fixes. Four only remove false warnings. The fifth, #103, can add an error, but only to a spec that is already wrong.

- `x * alias/config.param` now reads the qualified name as one operand. It used to parse the `/` as division and warn `allium.config.undefinedReference` (#102).
- A `.created(status: value)` inside an ensures-level `for`, or bound by `let`, now counts as assigning that status, so the status no longer warns `allium.status.unreachableValue`. Those creations are now validated too, so an undeclared status there is reported as `allium.created.invalidStatus` (error) where it used to pass silently (#103).
- A qualified collection used as the receiver of a built-in method (`alias/Things.count`, `alias/Things.any(...)`) is exempt from the name check, as a `for … in` iterable already was. An unknown alias is still an error (#108).
- A trigger an importer emits by qualified name (`ensures: alias/Trigger(...)`) now makes the imported module's listeners reachable, as a qualified `provides:` already did (#109).
- An entity referenced only through its collection (`for s in Sequences`) is no longer reported `allium.entity.unused`. Regular English plurals are recognised. Irregular ones such as `People` are not (#111).

A misspelled field in a rule's `Entity.created(...)` call is now reported as `allium.created.unknownField` (warning), as a misspelled field in a `default` literal already was. Because `check` exits 1 on warnings, a spec with such a typo now fails the check. Qualified creations (`alias/Entity.created`) are not checked. A misspelled field in a member chain inside an entity or value block, such as `order.total.centz` in an invariant or derived value, is now reported as `allium.navigation.unknownField` (warning). The chain is followed only while its type is certain, so it stops at collections, relationships, primitives, imported types, bound names and types with variants.

`allium-format` no longer flattens indentation. Entries under a clause header such as `provides:` or `ensures:`, and the arguments of a multi-line call, keep their indentation relative to the header, re-expressed in the configured indent width. A `{` or `}` inside a string or a `--` comment no longer changes the nesting of every later line. The same function formats documents in the language server, so format-on-save is fixed too. Two project specs that the old formatter had damaged are re-indented (#114).

Surfaces are now offered to importers. A `related:` entry naming an imported module's surface (`related: alias/Wizard(expr)`) is the documented construct for a cross-module navigation link, but it drew a false `allium.reference.unknownName` because the offered-names set never contained surfaces. It now resolves; a surface name the imported module never declares still warns. The membership check remains a name-existence check, not a kind check, so any qualified reference to a declared surface name stops warning `unknownName` — including positions where a surface makes no sense, such as a `when:` subscription, which previously warned on the name and is now silent there. The same applies to a `default` literal typed to an imported surface (`default alias/Wizard f = { ... }`): the name warning was that construct's only diagnostic, and nothing replaces it — surfaces carry no field schema, so unlike an entity-typed default the literal's fields go unvalidated (deferred-root-typed defaults already behave this way). This change only removes warnings; it cannot turn a previously green gate red (#98).

## 3.6.1

Cross-module reference checking, new in 3.5.3, had three gaps. Closing them changes what `allium check` reports, and two of the changes can turn a previously green gate red on upgrade.

Dead local imports are now caught. A reference through a `use` path that resolves neither in the check set nor on disk draws `allium.reference.unresolvedImport` (warning), independent of the `allium.use.unresolvedPath` warning on the use line that a per-line `allium-ignore` can suppress. A spec whose imported file was renamed or deleted, and which previously checked clean, now fails the gate. That is the point of the fix: the old behaviour let one suppressed use-line warning silently disable name checking through the whole alias (#87).

Ambiguity that was always there is now visible. Every emission in an `ensures:` block exports to importers, not just the first statement, and `otherwise:` emissions export too. This removes false `unknownName` and `unreachableTrigger` findings. Where two imported modules both emit the same trigger and one did so after the first statement, the checker can now see the full picture and raise an `allium.use.ambiguousReference` (warning) it previously missed (#88).

Fewer false positives on config and deferred references. `alias/config.param` and `alias/DeferredName` now resolve, so the documented config-reference form no longer warns `unknownName`. Field-level checking of `alias/config.field` is not yet implemented, so a mistyped field name is currently silent rather than flagged (#89).

Import resolution now consults the filesystem, so `allium check` output can differ by platform. A wrong-case local path counts as present on a case-insensitive filesystem (macOS, Windows) and broken on a case-sensitive one (Linux CI). The divergence runs in the safe direction: CI is the stricter of the two.
