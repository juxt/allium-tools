import test from "node:test";
import assert from "node:assert/strict";
import {
  analyzeAllium,
  maskCommentsAndStrings,
} from "../src/language-tools/analyzer";

test("reports missing ensures", () => {
  const findings = analyzeAllium(`rule A {\n  when: Ping()\n}`);
  assert.ok(findings.some((f) => f.code === "allium.rule.missingEnsures"));
});

// --- Comment/string awareness of the regex lanes (issue #28) ---

test("mask: blanks comment content but keeps the -- and structure", () => {
  const input = "entity A -- deferred Foo\nrule B";
  const masked = maskCommentsAndStrings(input);
  assert.equal(masked, "entity A --             \nrule B");
  assert.equal(masked.length, input.length);
});

test("mask: blanks string content but keeps the quotes", () => {
  assert.equal(maskCommentsAndStrings('x: "deferred Y"'), 'x: "          "');
});

test("mask: honours backslash escapes inside strings", () => {
  // The escaped quote does not terminate the string, so the trailing content
  // stays masked rather than being treated as code.
  assert.equal(maskCommentsAndStrings('"a\\"b"'), '"    "');
});

test("mask: a lone CR does not end a -- comment", () => {
  // The Rust lexer ends line comments only at \n, so text after a lone \r is
  // still comment content and must be masked.
  assert.equal(maskCommentsAndStrings("-- a\rdeferred Z"), "--             ");
});

test("does not warn on deferred-shaped text inside a comment (#28)", () => {
  const findings = analyzeAllium("-- allium: 1\n-- deferred Foo\n");
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("does not warn on deferred-shaped text inside a string (#28)", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nentity Order {\n  note: "deferred Foo"\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("does not warn on deferred after a lone CR inside a comment (#28)", () => {
  const findings = analyzeAllium("-- allium: 1\n-- note\rdeferred Foo\n");
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("still warns on a real deferred declaration without a hint", () => {
  const findings = analyzeAllium("-- allium: 1\ndeferred Foo\n");
  assert.ok(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
  );
});

// String-literal value comparisons must use the raw literal text, not the
// masked view where same-length literals collapse to the same spaces.

test("neverFires: distinct same-length string literals are not contradictory", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nrule R {\n  when: Ping()\n  requires: order.state = "a"\n  requires: order.state != "b"\n  ensures: order.flag = done\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.neverFires"),
    false,
  );
});

test("neverFires: contradictory same-length string literals are detected", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nrule R {\n  when: Ping()\n  requires: order.state = "aa"\n  requires: order.state = "bb"\n  ensures: order.flag = done\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.neverFires"));
});

test("impossibleWhen: contradictory same-length string literals are detected", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nsurface Dash {\n  show grid when mode = "aa" and mode = "bb"\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.impossibleWhen"));
});

test("impossibleWhen: distinct expressions with string values are not contradictory", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nsurface Dash {\n  show grid when mode = "aa" and theme = "bb"\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.impossibleWhen"),
    false,
  );
});

test("still accepts a real deferred with a -- see: hint", () => {
  const findings = analyzeAllium("-- allium: 1\ndeferred Foo -- see: bar.allium\n");
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("surfaces WASM parse errors as findings (issue #25)", () => {
  // `deferred Foo.` is a parse error in `allium check`; previously the TS
  // analyzer discarded the WASM parse diagnostics and stayed silent.
  const findings = analyzeAllium(`-- allium: 1\ndeferred Foo.`);
  const parseError = findings.find((f) => f.code === "allium.parse.error");
  assert.ok(parseError, "expected an allium.parse.error finding");
  assert.equal(parseError?.severity, "error");
});

test("surfaces the missing-version-marker parse warning", () => {
  const findings = analyzeAllium(`entity Order {\n  total: Integer\n}`);
  const versionWarning = findings.find(
    (f) =>
      f.code === "allium.parse.warning" && /version marker/.test(f.message),
  );
  assert.ok(versionWarning, "expected a version-marker parse warning");
  assert.equal(versionWarning?.severity, "warning");
});

test("emits no parse findings for a well-formed spec", () => {
  const findings = analyzeAllium(
    `-- allium: 1\nentity Order {\n  total: Integer\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code.startsWith("allium.parse.")),
    false,
  );
});

test("reports missing when trigger", () => {
  const findings = analyzeAllium(`rule A {\n  ensures: Done()\n}`);
  const finding = findings.find((f) => f.code === "allium.rule.missingWhen");
  assert.ok(finding);
  assert.equal(finding?.start.line, 0);
  assert.equal(finding?.start.character, 5);
  assert.equal(finding?.end.line, 0);
  assert.equal(finding?.end.character, 6);
});

test("reports invalid trigger shape in when clause", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: totally invalid trigger\n  ensures: Done()\n}`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.invalidTrigger"));
});

test("accepts valid state-transition trigger shape", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: invitation: Invitation.status becomes accepted\n  ensures: Done()\n}`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.invalidTrigger"),
    false,
  );
});

test("accepts combined external-stimulus triggers joined by or", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Opened(doc) or Saved(doc)\n  ensures: Done()\n}`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.invalidTrigger"),
    false,
  );
});

test("reports typed external-stimulus trigger param at the trigger, not the body", () => {
  // allium-tools#42: a `name: Type` param is invalid; the diagnostic must land
  // on the trigger param and must not double-fire as undefinedBinding.
  const findings = analyzeAllium(
    `entity Account { name: String }\nentity Greeting { label: String }\n\nrule TypedParam {\n  when: AccountSeen(account: Account)\n  ensures: Greeting.created(label: account.name)\n}`,
  );
  const invalid = findings.filter(
    (f) => f.code === "allium.rule.invalidTrigger",
  );
  assert.equal(invalid.length, 1);
  assert.ok(invalid[0].message.includes("'account'"));
  assert.ok(invalid[0].message.includes("bare names"));
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedBinding"),
    false,
  );
});

test("accepts bare external-stimulus trigger param", () => {
  const findings = analyzeAllium(
    `entity Account { name: String }\nentity Greeting { label: String }\n\nrule UntypedParam {\n  when: AccountSeen(account)\n  ensures: Greeting.created(label: account.name)\n}`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.invalidTrigger"),
    false,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedBinding"),
    false,
  );
});

test("reports temporal trigger without guard", () => {
  const findings = analyzeAllium(
    `rule Expires {\n  when: invitation: Invitation.expires_at <= now\n  ensures: invitation.status = expired\n}`,
  );
  assert.ok(findings.some((f) => f.code === "allium.temporal.missingGuard"));
});

test("does not report temporal guard if requires exists", () => {
  const findings = analyzeAllium(
    `rule Expires {\n  when: invitation: Invitation.expires_at <= now\n  requires: invitation.status = pending\n  ensures: invitation.status = expired\n}`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.temporal.missingGuard"),
    false,
  );
});

test("reports duplicate config keys", () => {
  const findings = analyzeAllium(
    `config {\n  timeout: Integer = 1\n  timeout: Integer = 2\n}`,
  );
  assert.ok(findings.some((f) => f.code === "allium.config.duplicateKey"));
});

test("reports duplicate named default instances", () => {
  const findings = analyzeAllium(
    `default Role viewer = {\n  name: "viewer"\n}\n\ndefault Role viewer = {\n  name: "viewer_v2"\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.default.duplicateName"));
});

test("does not report distinct named default instances", () => {
  const findings = analyzeAllium(
    `default Role viewer = {\n  name: "viewer"\n}\n\ndefault Role editor = {\n  name: "editor"\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.default.duplicateName"),
    false,
  );
});

test("reports undefined type in default declaration", () => {
  const findings = analyzeAllium(`default MissingType item = {\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.default.undefinedType"));
});

test("does not report defined type in default declaration", () => {
  const findings = analyzeAllium(
    `entity Role {\n  name: String\n}\n\ndefault Role viewer = {\n  name: "viewer"\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.default.undefinedType"),
    false,
  );
});

test("reports duplicate let bindings", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  let x = 1\n  let x = 2\n  ensures: Done()\n}`,
  );
  assert.ok(findings.some((f) => f.code === "allium.let.duplicateBinding"));
});

test("warns when requires clauses are contradictory", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  requires: user.status = active\n  requires: user.status = suspended\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.neverFires"));
});

test("does not warn when requires clauses are compatible", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  requires: user.status = active\n  requires: user.region != blocked\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.neverFires"),
    false,
  );
});

test("reports expression type mismatch for ordered comparison with string", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  requires: user.age < "old"\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.expression.typeMismatch"));
});

test("reports expression type mismatch for arithmetic with string", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  ensures: user.score = "bad" + 1\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.expression.typeMismatch"));
});

test("reports circular dependencies between derived entity values", () => {
  const findings = analyzeAllium(`entity Stats {\n  a: b + 1\n  b: a + 1\n}\n`);
  assert.ok(
    findings.some((f) => f.code === "allium.derived.circularDependency"),
  );
});

test("reports undefined config reference", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  ensures: now + config.missing\n}`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.config.undefinedReference"),
  );
});

test("reports open question as info finding", () => {
  const findings = analyzeAllium(`open question "Needs decision?"`);
  const finding = findings.find(
    (f) => f.code === "allium.openQuestion.present",
  );
  assert.ok(finding);
  assert.equal(finding.severity, "info");
});

test("relaxed mode suppresses temporal guard warning", () => {
  const findings = analyzeAllium(
    `rule Expires {\n  when: invitation: Invitation.expires_at <= now\n  ensures: invitation.status = expired\n}`,
    { mode: "relaxed" },
  );
  assert.equal(
    findings.some((f) => f.code === "allium.temporal.missingGuard"),
    false,
  );
});

test("relaxed mode downgrades undefined config severity", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  ensures: now + config.missing\n}`,
    { mode: "relaxed" },
  );
  const finding = findings.find(
    (f) => f.code === "allium.config.undefinedReference",
  );
  assert.ok(finding);
  assert.equal(finding.severity, "info");
});

test("reports missing actor referenced by surface", () => {
  const findings = analyzeAllium(
    `surface ChildView {\n  facing parent: Parent\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.missingActor"));
});

test("reports unused actor when not referenced by any surface", () => {
  const findings = analyzeAllium(
    `actor Parent {\n  identified_by: User.email\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.actor.unused"));
});

test("suppresses finding using allium-ignore on previous line", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  -- allium-ignore allium.config.undefinedReference\n  ensures: now + config.missing\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.config.undefinedReference"),
    false,
  );
});

test("does not treat config references inside comments as findings", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  -- config.missing\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.config.undefinedReference"),
    false,
  );
});

test("reports implicit lambda shorthand in collection operators", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  requires: users.any(can_solo)\n  ensures: Done()\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.expression.implicitLambda"),
  );
});

test("does not report explicit lambda in collection operators", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  requires: users.any(u => u.can_solo)\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.expression.implicitLambda"),
    false,
  );
});

test("reports duplicate enum literals", () => {
  const findings = analyzeAllium(
    `enum Recommendation {\n  yes | no | yes\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.enum.duplicateLiteral"));
});

test("reports empty enum declarations", () => {
  const findings = analyzeAllium(`enum Recommendation {\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.enum.empty"));
});

test("reports duplicate context binding names", () => {
  const findings = analyzeAllium(
    `entity Pipeline {\n  status: String\n}\n\ngiven {\n  pipeline: Pipeline\n  pipeline: Pipeline\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.context.duplicateBinding"));
});

test("reports undefined context binding type", () => {
  const findings = analyzeAllium(`given {\n  pipeline: MissingType\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.context.undefinedType"));
});

test("does not report context type for imported alias reference", () => {
  const findings = analyzeAllium(
    `use "./shared.allium" as scheduling\n\ngiven {\n  calendar: scheduling/calendar\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.context.undefinedType"),
    false,
  );
});

test("reports undefined related surface reference", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing user: User\n  related:\n    MissingSurface\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.relatedUndefined"));
});

test("does not report related surface when declared", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing user: User\n  related:\n    DetailView\n}\n\nsurface DetailView {\n  facing user: User\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.relatedUndefined"),
    false,
  );
});

test("reports unused surface facing-binding", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  exposes:\n    System.status\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.unusedBinding"));
});

test("does not report used surface bindings", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    assignment.status\n  provides:\n    DashboardViewed(viewer: viewer)\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.unusedBinding"),
    false,
  );
});

test("reports undefined field path in surface clauses", () => {
  const findings = analyzeAllium(
    `entity SlotConfirmation {\n  status: String\n}\n\nsurface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    assignment.missing_field\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.undefinedPath"));
});

test("does not report valid field path in surface clauses", () => {
  const findings = analyzeAllium(
    `entity SlotConfirmation {\n  status: String\n}\n\nsurface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    assignment.status\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.undefinedPath"),
    false,
  );
});

test("reports surface iteration over non-collection expression", () => {
  const findings = analyzeAllium(
    `entity SlotConfirmation {\n  status: String\n}\n\nsurface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    for item in assignment.status:\n      item\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.surface.nonCollectionIteration"),
  );
});

test("does not report surface iteration over collection expression", () => {
  const findings = analyzeAllium(
    `entity SlotConfirmation {\n  statuses: List<String>\n}\n\nsurface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    for item in assignment.statuses:\n      item\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.nonCollectionIteration"),
    false,
  );
});

test("reports surface path not observed in rule references", () => {
  const findings = analyzeAllium(
    `entity SlotConfirmation {\n  status: String\n  score: Integer\n}\n\nrule KeepStatus {\n  when: assignment: SlotConfirmation.created\n  ensures: assignment.status = active\n}\n\nsurface Dashboard {\n  facing viewer: User\n  context assignment: SlotConfirmation\n  exposes:\n    assignment.score\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.unusedPath"));
});

test("warns on contradictory surface when condition", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  provides:\n    Opened()\n      when viewer.status = active and viewer.status = suspended\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.surface.impossibleWhen"));
});

test("reports config parameter missing explicit type/default", () => {
  const findings = analyzeAllium(`config {\n  timeout: Integer\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.config.invalidParameter"));
});

test("reports unknown alias in external config reference", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping()\n  ensures: now + oauth/config.session_duration\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.config.undefinedExternalReference"),
  );
});

test("does not report known alias in external config reference", () => {
  const findings = analyzeAllium(
    `use "./oauth.allium" as oauth\n\nrule A {\n  when: Ping()\n  ensures: now + oauth/config.session_duration\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.config.undefinedExternalReference"),
    false,
  );
});

test("reports discriminator references without matching variant declarations", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nvariant Branch : Node {\n  children: List<Node>\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.sum.discriminatorUnknownVariant"),
  );
});

test("reports variant missing from base discriminator field", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nvariant Branch : Node {\n  children: List<Node>\n}\nvariant Trunk : Node {\n  rings: Integer\n}\nvariant Leaf : Node {\n  data: String\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.sum.variantMissingInDiscriminator"),
  );
});

test("reports direct base instantiation for sum type entity", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nvariant Branch : Node {\n  children: List<Node>\n}\nvariant Leaf : Node {\n  data: String\n}\n\nrule CreateNode {\n  when: Ping()\n  ensures: Node.created(kind: Branch)\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.sum.baseInstantiation"));
});

test("reports variant-like declaration missing keyword", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nBranch : Node {\n  children: List<Node>\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.sum.missingVariantKeyword"),
  );
});

test("reports unguarded variant-specific field access", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nvariant Branch : Node {\n  children: List<Node>\n}\n\nvariant Leaf : Node {\n  value: String\n}\n\nrule Invalid {\n  when: node: Node.created\n  ensures: Results.created(size: node.children.count)\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.sum.unguardedVariantFieldAccess"),
  );
});

test("does not report guarded variant-specific field access", () => {
  const findings = analyzeAllium(
    `entity Node {\n  kind: Branch | Leaf\n}\n\nvariant Branch : Node {\n  children: List<Node>\n}\n\nvariant Leaf : Node {\n  value: String\n}\n\nrule Valid {\n  when: node: Node.created\n  requires: node.kind = Branch\n  ensures: Results.created(size: node.children.count)\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.sum.unguardedVariantFieldAccess"),
    false,
  );
});

test("reports undefined local type reference in entity field", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  policy: MissingPolicy\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.type.undefinedReference"));
});

test("does not report declared local type references", () => {
  const findings = analyzeAllium(
    `value Policy {\n  retries: Integer\n}\n\nentity Invitation {\n  policy: Policy\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.type.undefinedReference"),
    false,
  );
});

test("reports unknown imported alias in type reference", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  policy: shared/Policy\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.reference.undefinedImportedAlias"),
  );
});

test("does not report known imported alias in type reference", () => {
  const findings = analyzeAllium(
    `use "./shared.allium" as shared\n\nentity Invitation {\n  policy: shared/Policy\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.reference.undefinedImportedAlias"),
    false,
  );
});

test("does not treat slash in inline comment as imported alias", () => {
  const findings = analyzeAllium(
    `entity Version {\n  is_display_version: Boolean     -- true for the ordered/booked version, or latest\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.reference.undefinedImportedAlias"),
    false,
  );
});

test("still reports unknown alias when not in a comment", () => {
  const findings = analyzeAllium(
    `entity Version {\n  policy: ordered/Policy\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.reference.undefinedImportedAlias"),
  );
});

test("strips inline comment before checking field type references", () => {
  const findings = analyzeAllium(
    `entity Order {\n  status: String  -- the current status\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.type.undefinedReference"),
    false,
  );
});

test("reports undefined relationship targets in every relationship form", () => {
  for (const [field, target] of [
    ["items: LineItem with order = this", "LineItem"],
    ["items: Set<LineItem> with order = this", "LineItem"],
    ["item: LineItem? with order = this", "LineItem"],
    // No longer a plural-name warning: an undeclared target is undefined.
    ["items: Set<Orders> with order = this", "Orders"],
  ]) {
    const src = `entity Order {\n  ${field}\n}\n`;
    assert.deepEqual(
      flaggedText(src, analyzeAllium(src), "allium.type.undefinedReference"),
      [target],
      field,
    );
  }
});

test("a declared relationship target is not reported", () => {
  const findings = analyzeAllium(
    `entity User {\n  team: Team\n}\nentity Team {\n  members: Set<User> with team = this\n  lead: User? with team = this\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code.startsWith("allium.relationship.")),
    false,
  );
});

test("reports duplicate named requires blocks in surface", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  requires Visibility:\n    viewer.id != null\n  requires Visibility:\n    viewer.active = true\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.surface.duplicateRequiresBlock"),
  );
});

test("warns for named requires block without deferred hint", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  requires ApprovalFlow:\n    viewer.id != null\n}\n`,
  );
  const finding = findings.find(
    (f) => f.code === "allium.surface.requiresWithoutDeferred",
  );
  assert.ok(finding);
  assert.equal(finding.severity, "warning");
});

test("does not warn when named requires block has deferred hint", () => {
  const findings = analyzeAllium(
    `deferred Dashboard.ApprovalFlow\n\nsurface Dashboard {\n  facing viewer: User\n  requires ApprovalFlow:\n    viewer.id != null\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.requiresWithoutDeferred"),
    false,
  );
});

test("does not warn when deferred hint is module-qualified", () => {
  const findings = analyzeAllium(
    `deferred billing/InvoiceWorkflow\n\nsurface Billing {\n  facing viewer: User\n  requires InvoiceWorkflow:\n    viewer.id != null\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.requiresWithoutDeferred"),
    false,
  );
});

test("does not warn when module-qualified deferred hint has dotted name", () => {
  const findings = analyzeAllium(
    `deferred billing/Dashboard.ApprovalFlow\n\nsurface Dashboard {\n  facing viewer: User\n  requires ApprovalFlow:\n    viewer.id != null\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.requiresWithoutDeferred"),
    false,
  );
});

test("warns when requires block matches only the alias of a qualified deferred hint", () => {
  const findings = analyzeAllium(
    `deferred billing/InvoiceWorkflow\n\nsurface Billing {\n  facing viewer: User\n  requires billing:\n    viewer.id != null\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.surface.requiresWithoutDeferred"),
  );
});

test("reports duplicate named provides blocks in surface", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing viewer: User\n  provides Navigate:\n    Opened()\n  provides Navigate:\n    Refreshed()\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.surface.duplicateProvidesBlock"),
  );
});

test("reports undefined trigger type reference in rule", () => {
  const findings = analyzeAllium(
    `rule Expire {\n  when: invite: MissingType.expires_at <= now\n  ensures: Done()\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.rule.undefinedTypeReference"),
  );
});

test("reports undefined imported alias in rule type reference", () => {
  const findings = analyzeAllium(
    `rule Expire {\n  when: invite: shared/Invite.expires_at <= now\n  ensures: Done()\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.reference.undefinedImportedAlias"),
  );
});

test("does not report known rule type references", () => {
  const findings = analyzeAllium(
    `entity Invite {\n  expires_at: Timestamp\n}\n\nrule Expire {\n  when: invite: Invite.expires_at <= now\n  ensures: Invite.created(expires_at: now)\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedTypeReference"),
    false,
  );
});

test("reports undefined rule binding used in dotted reference", () => {
  const findings = analyzeAllium(
    `rule Notify {\n  when: Ping()\n  requires: user.status = active\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.undefinedBinding"));
});

test("does not report binding defined by trigger parameter", () => {
  const findings = analyzeAllium(
    `rule Notify {\n  when: UserUpdated(user)\n  requires: user.status = active\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedBinding"),
    false,
  );
});

test("does not report binding defined in context block", () => {
  const findings = analyzeAllium(
    `entity User {\n  status: String\n}\n\ngiven {\n  user: User\n}\n\nrule Notify {\n  when: Ping()\n  requires: user.status = active\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedBinding"),
    false,
  );
});

test("does not report lambda parameter as undefined binding", () => {
  const findings = analyzeAllium(
    `rule Check {\n  when: Ping(users)\n  requires: users.any(u => u.active)\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.undefinedBinding"),
    false,
  );
});

test("reports undefined binding in exists expression", () => {
  const findings = analyzeAllium(
    `rule Check {\n  when: Ping()\n  requires: exists candidate\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.undefinedBinding"));
});

test("reports undefined binding in for-in source", () => {
  const findings = analyzeAllium(
    `rule Iterate {\n  when: Ping()\n  for item in items:\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.undefinedBinding"));
});

test("reports entity declared but never referenced", () => {
  const findings = analyzeAllium(`entity Invitation {\n  status: String\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.entity.unused"));
});

test("reports unused named value declarations", () => {
  const findings = analyzeAllium(`value Amount {\n  cents: Integer\n}\n`);
  assert.ok(findings.some((f) => f.code === "allium.definition.unused"));
});

test("warns when rule trigger is not provided or emitted", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: InvitationExpired(invitation)\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.unreachableTrigger"));
});

test("unreachable trigger diagnostic range is anchored to trigger call in when clause", () => {
  const findings = analyzeAllium(
    `rule InvalidModeIsRejected {\n  when: CheckCommandInvoked(mode)\n  ensures: Done()\n}\n`,
  );
  const finding = findings.find(
    (item) => item.code === "allium.rule.unreachableTrigger",
  );
  assert.ok(finding);
  assert.equal(finding?.start.line, 1);
  assert.equal(finding?.start.character, 8);
  assert.equal(finding?.end.line, 1);
  assert.equal(finding?.end.character, 27);
});

test("does not warn when rule trigger is provided by a surface", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing user: User\n  provides:\n    InvitationExpired(invitation)\n}\n\nrule A {\n  when: InvitationExpired(invitation)\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.unreachableTrigger"),
    false,
  );
});

test("does not warn for qualified cross-spec trigger subscriptions", () => {
  // `emitter/Pinged(...)` subscribes to a trigger emitted by an imported
  // spec; single-file analysis cannot see the emitting module (issue #19).
  const findings = analyzeAllium(
    `use "./emitter.allium" as emitter\n\nrule HandlePing {\n  when: emitter/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.unreachableTrigger"),
    false,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.rule.invalidTrigger"),
    false,
  );
});

test("registers trigger emissions on conditional branches of ensures", () => {
  // The else-branch emission must register so same-file listeners are not
  // flagged as unreachable (issue #19).
  const findings = analyzeAllium(
    `rule AdvertRouted {\n  when: AdvertReceived(envelope)\n  ensures:\n    if exists envelope:\n      Logged(envelope: envelope)\n    else:\n      SensorAdvertDecoded(advert: envelope)\n}\n\nrule HandleDecoded {\n  when: SensorAdvertDecoded(advert)\n  ensures: Done(advert: advert)\n}\n\nrule HandleLogged {\n  when: Logged(envelope)\n  ensures: Done2(envelope: envelope)\n}\n`,
  );
  const unreachable = findings.filter(
    (f) => f.code === "allium.rule.unreachableTrigger",
  );
  // Only AdvertReceived itself has no emitter.
  assert.equal(unreachable.length, 1);
  assert.ok(unreachable[0].message.includes("'AdvertReceived'"));
});

test("registers trigger emissions inside for iterations of ensures", () => {
  const findings = analyzeAllium(
    `rule Fan {\n  when: Broadcast(msg)\n  ensures:\n    for user in Users:\n      Notified(user: user, msg: msg)\n}\n\nrule HandleNotified {\n  when: Notified(user, msg)\n  ensures: Done()\n}\n`,
  );
  const unreachable = findings.filter(
    (f) => f.code === "allium.rule.unreachableTrigger",
  );
  assert.equal(unreachable.length, 1);
  assert.ok(unreachable[0].message.includes("'Broadcast'"));
});

test("conditional branch calls outside ensures clauses do not register as emissions", () => {
  // The branch-emission lane is scoped to ensures clause extents: a call on
  // a conditional branch of a `let` must not satisfy a listener.
  const findings = analyzeAllium(
    `rule Route {\n  when: Ping(envelope)\n  let advert = if exists envelope: Decoded(envelope) else: Fallback(envelope)\n  ensures: Done()\n}\n\nrule HandleDecoded {\n  when: Decoded(advert)\n  ensures: Finished()\n}\n`,
  );
  assert.ok(
    findings.some(
      (f) =>
        f.code === "allium.rule.unreachableTrigger" &&
        f.message.includes("'Decoded'"),
    ),
  );
});

test("warns when two rules have duplicate behavior", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  requires: user.status = active\n  ensures: Done()\n}\n\nrule B {\n  when: Ping(user)\n  requires: user.status = active\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.duplicateBehavior"));
});

test("reports potential shadowed rule when requires are stricter", () => {
  const findings = analyzeAllium(
    `rule Broad {\n  when: Ping(user)\n  ensures: Done()\n}\n\nrule Narrow {\n  when: Ping(user)\n  requires: user.status = active\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.rule.potentialShadow"));
});

test("reports equality type mismatches between string and numeric literals", () => {
  const findings = analyzeAllium(
    `rule A {\n  when: Ping(user)\n  requires: "old" = 1\n  ensures: Done()\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.expression.typeMismatch"));
});

test("reports field declared but never referenced", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: String\n  ignored: String\n}\n\nrule TouchStatus {\n  when: invitation: Invitation.created\n  ensures: invitation.status = active\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.field.unused"));
});

test("does not report field when referenced", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: String\n}\n\nrule TouchStatus {\n  when: invitation: Invitation.created\n  ensures: invitation.status = active\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.field.unused"),
    false,
  );
});

test("reports external entity without import source hints", () => {
  const findings = analyzeAllium(
    `external entity DirectoryUser {\n  id: String\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.externalEntity.missingSourceHint"),
  );
});

test("does not report external entity source warning when imports exist", () => {
  const findings = analyzeAllium(
    `use "./directory.allium" as directory\n\nexternal entity DirectoryUser {\n  id: String\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.externalEntity.missingSourceHint"),
    false,
  );
});

test("reports deferred specification without location hint", () => {
  const findings = analyzeAllium(`deferred EscalationPolicy.at_level\n`);
  assert.ok(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
  );
});

test("does not report deferred specification with location hint", () => {
  const findings = analyzeAllium(
    `deferred EscalationPolicy.at_level "https://example.com/specs/escalation.allium"\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("does not report deferred specification with see-comment location hint", () => {
  const findings = analyzeAllium(
    `deferred EscalationPolicy.at_level    -- see: detailed/escalation.allium\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("reports deferred specification with a URL glued to the path", () => {
  // No space before the URL: the marker is part of the (unspaced) path, not a hint.
  const findings = analyzeAllium(`deferred Foohttps://x\n`);
  assert.ok(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
  );
});

test("reports deferred specification with a non-hint trailing comment", () => {
  const findings = analyzeAllium(
    `deferred EscalationPolicy.at_level    -- TODO write this\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
  );
});

test("does not report expression-shaped deferred path with a quote", () => {
  // Parity with the Rust analyzer: the quote falls in the suffix after the flat
  // name capture, so both sides treat it as a (malformed) location hint.
  for (const line of [`deferred Foo("x")\n`, `deferred Foo = "x"\n`]) {
    const findings = analyzeAllium(line);
    assert.equal(
      findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
      false,
    );
  }
});

test("treats a lone carriage return as a line boundary", () => {
  // `m`-flag anchors split at a bare `\r` — locked here for Rust parity, whose
  // replayed match uses the same terminator set.
  const findings = analyzeAllium(`deferred Foo\rdeferred Bar\n`);
  const hints = findings.filter(
    (f) => f.code === "allium.deferred.missingLocationHint",
  );
  assert.equal(hints.length, 2);
});

test("does not report parenthesised deferred path", () => {
  // The name pattern requires `deferred` + whitespace + `[A-Za-z_]`, so a
  // parenthesised path never matches — locked here for Rust parity.
  const findings = analyzeAllium(`deferred (Foo)\n`);
  assert.equal(
    findings.some((f) => f.code === "allium.deferred.missingLocationHint"),
    false,
  );
});

test("reports qualified deferred path under its flat name", () => {
  // The name capture stops at `/`; both analyzers warn and name `billing`.
  const findings = analyzeAllium(`deferred billing/InvoiceWorkflow\n`);
  const hint = findings.find(
    (f) => f.code === "allium.deferred.missingLocationHint",
  );
  assert.ok(hint);
  assert.ok(hint.message.includes("'billing'"));
});

test("reports undefined status assignment value", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: pending | active | completed\n}\n\nrule CloseInvitation {\n  when: invitation: Invitation.created_at <= now\n  ensures: invitation.status = archived\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.status.undefinedValue"));
});

test("does not report known status assignment value", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: pending | active | completed\n}\n\nrule CloseInvitation {\n  when: invitation: Invitation.created_at <= now\n  ensures: invitation.status = completed\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.undefinedValue"),
    false,
  );
});

test("warns when status enum value is never assigned by any rule", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: pending | active | completed\n}\n\nrule CloseInvitation {\n  when: invitation: Invitation.created_at <= now\n  ensures: invitation.status = completed\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.status.unreachableValue"));
});

test("warns when non-terminal status has no observed exit transition", () => {
  const findings = analyzeAllium(
    `entity Invitation {\n  status: pending | active | completed\n}\n\nrule ActivateInvitation {\n  when: invitation: Invitation.created_at <= now\n  requires: invitation.status = pending\n  ensures: invitation.status = active\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.status.noExit"));
});

test("reports provides trigger missing external stimulus definition", () => {
  const findings = analyzeAllium(
    `rule TriggerA {\n  when: UserRequested()\n  ensures: Done()\n}\n\nsurface Dashboard {\n  facing viewer: User\n  provides:\n    MissingTrigger(viewer: viewer)\n}\n`,
  );
  assert.ok(
    findings.some((f) => f.code === "allium.surface.undefinedProvidesTrigger"),
  );
});

test("does not report provides trigger when defined by external stimulus rule", () => {
  const findings = analyzeAllium(
    `rule TriggerA {\n  when: TriggerA(viewer)\n  ensures: Done()\n}\n\nsurface Dashboard {\n  facing viewer: User\n  provides:\n    TriggerA(viewer: viewer)\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.undefinedProvidesTrigger"),
    false,
  );
});

test("accepts transitions_to trigger shape", () => {
  const findings = analyzeAllium(
    `entity Order {\n  status: String\n}\n\nrule NotifyOnChange {\n  when: order: Order.status transitions_to shipped\n  ensures: Done()\n}\n`,
  );
  assert.equal(
    findings.filter((f) => f.code === "allium.rule.unknownTrigger").length,
    0,
  );
});

// Fix 1: related: clause parsing extracts only the surface name
test("related clause with parenthesised binding and when guard only reports surface name", () => {
  const findings = analyzeAllium(
    `surface QuoteVersions {\n  facing user: User\n}\n\nsurface Dashboard {\n  facing user: User\n  related:\n    QuoteVersions(quote) when quote.version_count > 1\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.relatedUndefined"),
    false,
  );
});

test("related clause with unknown surface still reports error", () => {
  const findings = analyzeAllium(
    `surface Dashboard {\n  facing user: User\n  related:\n    MissingSurface(quote) when quote.count > 1\n}\n`,
  );
  const related = findings.filter(
    (f) => f.code === "allium.surface.relatedUndefined",
  );
  assert.equal(related.length, 1);
  assert.ok(related[0].message.includes("MissingSurface"));
});

// Fix 2: v1 capitalised inline enum detection
test("reports v1 inline enum when capitalised pipe values have no variant declarations", () => {
  const findings = analyzeAllium(
    `entity Quote {\n  status: Quoted | OrderSubmitted | Filled\n}\n`,
  );
  assert.ok(findings.some((f) => f.code === "allium.sum.v1InlineEnum"));
});

// Fix 3: discard binding _ should not warn
test("does not report unused binding for discard binding _", () => {
  const findings = analyzeAllium(
    `surface QuoteFeed {\n  facing _: Service\n  exposes:\n    System.status\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.surface.unusedBinding"),
    false,
  );
});

// Fix 4: variable status assignment suppresses unreachable/noExit
test("does not report unreachable status when assigned from variable", () => {
  const findings = analyzeAllium(
    `entity Quote {\n  status: pending | quoted | filled\n}\n\nrule ApplyStatusUpdate {\n  when: update: Quote.status becomes pending\n  ensures: update.status = new_status\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.unreachableValue"),
    false,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.noExit"),
    false,
  );
});

// Issue #18: surface parameter types disambiguate shared status values
test("surface param types disambiguate shared status values across entities", () => {
  const findings = analyzeAllium(
    `entity Account {\n  status: active | suspended\n}\n\n` +
      `entity Subscription {\n  status: active | expired | cancelled\n}\n\n` +
      `surface AccountAdmin {\n  facing admin: Admin\n  provides:\n` +
      `    SuspendAccount(admin, account: Account)\n      when account.status = active\n` +
      `    ReinstateAccount(admin, account: Account)\n      when account.status = suspended\n}\n\n` +
      `surface SubscriptionAdmin {\n  facing admin: Admin\n  provides:\n` +
      `    CancelSubscription(admin, sub: Subscription)\n      when sub.status = active\n` +
      `    RenewSubscription(admin, sub: Subscription)\n      when sub.status != active\n` +
      `    ExpireSubscription(admin, sub: Subscription)\n      when sub.status = active\n}\n\n` +
      `rule AccountSuspended {\n  when: SuspendAccount(admin, account)\n  requires: account.status = active\n  ensures: account.status = suspended\n}\n\n` +
      `rule AccountReinstated {\n  when: ReinstateAccount(admin, account)\n  requires: account.status = suspended\n  ensures: account.status = active\n}\n\n` +
      `rule SubscriptionCancelled {\n  when: CancelSubscription(admin, sub)\n  requires: sub.status = active\n  ensures: sub.status = cancelled\n}\n\n` +
      `rule SubscriptionExpired {\n  when: ExpireSubscription(admin, sub)\n  requires: sub.status = active\n  ensures: sub.status = expired\n}\n\n` +
      `rule SubscriptionRenewed {\n  when: RenewSubscription(admin, sub)\n  requires: sub.status != active\n  ensures: sub.status = active\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.unreachableValue"),
    false,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.noExit"),
    false,
  );
});

// Issue #18: negated requires counts as an exit for the complement values
test("negated requires counts as exit for complement status values", () => {
  const findings = analyzeAllium(
    `entity Order {\n  status: draft | submitted | approved | rejected\n}\n\n` +
      `rule OrderSubmitted {\n  when: SubmitOrder(clerk, order)\n  requires: order.status = draft\n  ensures: order.status = submitted\n}\n\n` +
      `rule OrderApproved {\n  when: ApproveOrder(clerk, order)\n  requires: order.status = submitted\n  ensures: order.status = approved\n}\n\n` +
      `rule OrderRejected {\n  when: RejectOrder(clerk, order)\n  requires: order.status = submitted\n  ensures: order.status = rejected\n}\n\n` +
      `rule OrderReactivated {\n  when: ReactivateOrder(clerk, order)\n  requires: order.status != draft\n  ensures: order.status = draft\n}\n`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.unreachableValue"),
    false,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.status.noExit"),
    false,
  );
});

// Fix 5: external entity source hint downgraded when referenced in rules
test("downgrades external entity source hint to info when referenced in rule logic", () => {
  const findings = analyzeAllium(
    `external entity Client {\n  id: String\n}\n\nrule IngestQuote {\n  when: RawQuoteReceived(data)\n  ensures:\n    Client.lookup(data.client_id)\n}\n`,
  );
  const hint = findings.find(
    (f) => f.code === "allium.externalEntity.missingSourceHint",
  );
  assert.ok(hint);
  assert.equal(hint?.severity, "info");
});

// List literals (allium/#43 Gap A)
test("accepts a list literal and flags heterogeneous elements", () => {
  const ok = analyzeAllium(
    `entity E {\n  items: List<String>\n}\ndefault E e = { items: ["a", "b"] }`,
  );
  assert.equal(
    ok.some((f) => f.code === "allium.parse.error"),
    false,
  );
  assert.equal(
    ok.some((f) => f.code === "allium.list.mixedElementTypes"),
    false,
  );

  const bad = analyzeAllium(
    `entity E {\n  items: List<Integer>\n}\ndefault E e = { items: ["a", 5] }`,
  );
  assert.ok(bad.some((f) => f.code === "allium.list.mixedElementTypes"));
});

test("does not flag empty or non-literal list elements", () => {
  const empty = analyzeAllium(
    `entity E {\n  items: List<String>\n}\ndefault E e = { items: [] }`,
  );
  assert.equal(
    empty.some((f) => f.code === "allium.list.mixedElementTypes"),
    false,
  );
  const idents = analyzeAllium(
    `entity E {\n  items: List<String>\n}\ndefault E e = { items: [foo, bar] }`,
  );
  assert.equal(
    idents.some((f) => f.code === "allium.list.mixedElementTypes"),
    false,
  );
});

// Qualified type names in default declarations (allium/#43 Gap B)
test("accepts a qualified type name in a default declaration", () => {
  const findings = analyzeAllium(
    `use "./parent.allium" as gp\n\ndefault gp/Policy my_policy = { id: "p1" }`,
  );
  assert.equal(
    findings.some((f) => f.code === "allium.parse.error"),
    false,
  );
});

// Default field-schema drift + rule 14c (allium/#43 follow-up)
test("flags unknown fields in a default (drift), including nested", () => {
  const top = analyzeAllium(
    `entity Policy {\n  id: String\n}\ndefault Policy p = { id: "x", naem: "typo" }`,
  );
  assert.ok(top.some((f) => f.code === "allium.default.unknownField"));

  const nested = analyzeAllium(
    `value P {\n  clause_order: List<String>\n}\nentity Policy {\n  id: String\n  predicate: P\n}\ndefault Policy p = { id: "x", predicate: { bogus: 5 } }`,
  );
  assert.ok(nested.some((f) => f.code === "allium.default.unknownField"));
});

test("does not flag known fields, or fields on a qualified (imported) default", () => {
  const known = analyzeAllium(
    `entity E {\n  id: String\n  label: String\n}\ndefault E e = { id: "x", label: "y" }`,
  );
  assert.equal(
    known.some((f) => f.code === "allium.default.unknownField"),
    false,
  );
  const qualified = analyzeAllium(
    `use "./p.allium" as gp\n\ndefault gp/Policy p = { anything: 1, goes: 2 }`,
  );
  assert.equal(
    qualified.some((f) => f.code === "allium.default.unknownField"),
    false,
  );
});

test("warns on a .created() argument the entity does not declare (#75)", () => {
  const payment = `entity Payment {\n  amount: Integer\n  payer: String\n}\n`;
  const typo = analyzeAllium(
    `${payment}rule Pay {\n  when: Paid(p, a)\n  ensures: Payment.created(amount: a, payerz: p)\n}`,
  );
  const found = typo.filter((f) => f.code === "allium.created.unknownField");
  assert.equal(found.length, 1);
  assert.equal(found[0].severity, "warning");
  assert.ok(found[0].message.includes("'payerz'"));

  const ok = analyzeAllium(
    `${payment}rule Pay {\n  when: Paid(p, a)\n  ensures: Payment.created(amount: a, payer: p)\n}`,
  );
  assert.equal(
    ok.some((f) => f.code === "allium.created.unknownField"),
    false,
  );

  const variant = analyzeAllium(
    `entity Note {\n  to: String\n  kind: Email | Sms\n}\nvariant Email : Note {\n  subject: String\n}\nvariant Sms : Note {\n  number: String\n}\nrule N {\n  when: Send(t)\n  ensures: Email.created(to: t, subject: "s", numbr: "1")\n}`,
  );
  const variantFound = variant.filter(
    (f) => f.code === "allium.created.unknownField",
  );
  assert.equal(variantFound.length, 1);
  assert.ok(variantFound[0].message.includes("'numbr'"));

  const qualified = analyzeAllium(
    `use "./b.allium" as b\n\nrule M {\n  when: Go()\n  ensures: b/Thing.created(anything: 1)\n}`,
  );
  assert.equal(
    qualified.some((f) => f.code === "allium.created.unknownField"),
    false,
  );
});

test("warns on a member chain naming an undeclared field (#75)", () => {
  const types =
    "value Money {\n  cents: Integer\n}\nentity Order {\n  total: Money\n  lines: Set<Order>\n}\n";
  const typo = analyzeAllium(
    `${types}entity Payment {\n  order: Order\n  amount: Money\n  invariant Within {\n    amount.cents <= order.total.centz\n  }\n}`,
  );
  const found = typo.filter((f) => f.code === "allium.navigation.unknownField");
  assert.equal(found.length, 1);
  assert.equal(found[0].message, "'centz' is not a field of 'Money'.");

  const clean = analyzeAllium(
    `${types}entity Payment {\n  order: Order\n  amount: Money\n  x: Integer\n  a: this.order.total.cents\n  b: order.lines.any(order => order.anything)\n  c: x.whatever\n  invariant Within {\n    amount.cents <= order.total.cents\n  }\n}`,
  );
  assert.equal(
    clean.some((f) => f.code === "allium.navigation.unknownField"),
    false,
  );
});

test("warns on a declared status edge no rule produces (#105)", () => {
  const ticket =
    "entity Ticket {\n  status: open | review | closed\n\n  transitions status {\n    open -> review\n    open -> closed\n    review -> closed\n    terminal: closed\n  }\n}\n\nrule Open {\n  when: OpenRequested()\n  ensures: Ticket.created(status: open)\n}\n\nrule Submit {\n  when: SubmitRequested(ticket)\n  requires: ticket.status = open\n  ensures: ticket.status = review\n}\n\n";
  const missing = analyzeAllium(
    `${ticket}rule Close {\n  when: CloseRequested(ticket)\n  requires: ticket.status = review\n  ensures: ticket.status = closed\n}\n`,
  ).filter((f) => f.code === "allium.status.unwitnessedTransition");
  assert.equal(missing.length, 1);
  assert.ok(missing[0].message.includes("'open' → 'closed'"));

  const unguarded = analyzeAllium(
    `${ticket}rule ForceClose {\n  when: ForceClose(ticket)\n  ensures: ticket.status = closed\n}\n`,
  );
  assert.equal(
    unguarded.some((f) => f.code === "allium.status.unwitnessedTransition"),
    false,
  );
});

test("rejects unknown dot-methods on collections (#110)", () => {
  const bad = analyzeAllium(
    "entity Section {\n  document: Document\n  words: Integer\n  open: Boolean\n}\nentity Document {\n  sections: Section with document = this\n  tags: Set<String>\n  live: sections where open = true\n  a: sections.sum(s => s.words)\n  b: tags.contains(\"x\")\n  c: live.map(s => s.words)\n}\ninvariant I {\n  Sections.exists(s => s.open)\n}",
  ).filter((f) => f.code === "allium.collection.unknownMethod");
  assert.equal(bad.length, 4);
  assert.equal(bad[0].severity, "error");

  const ok = analyzeAllium(
    "entity Invitation {\n  candidacy: Candidacy\n  expires_at: Timestamp\n}\nentity Candidacy {\n  invitation: Invitation with candidacy = this\n  slots: List<Invitation>\n  a: invitation.expires_at\n  b: slots.count\n  c: slots.any(s => s.expires_at <= now)\n}",
  );
  assert.equal(
    ok.some((f) => f.code === "allium.collection.unknownMethod"),
    false,
  );
});

test("rule 14c: empty list literal must target a List<T> field", () => {
  const bad = analyzeAllium(
    `entity E {\n  id: String\n}\ndefault E e = { id: [] }`,
  );
  assert.ok(bad.some((f) => f.code === "allium.list.emptyListNoElementType"));

  const ok = analyzeAllium(
    `entity E {\n  tags: List<String>\n}\ndefault E e = { tags: [] }`,
  );
  assert.equal(
    ok.some((f) => f.code === "allium.list.emptyListNoElementType"),
    false,
  );
});

// --- Contract signatures (#106) ---

/** The source text each finding with `code` covers, in source order. */
function flaggedText(
  src: string,
  findings: ReturnType<typeof analyzeAllium>,
  code: string,
): string[] {
  const lines = src.split("\n");
  return findings
    .filter((f) => f.code === code)
    .sort(
      (a, b) =>
        a.start.line - b.start.line || a.start.character - b.start.character,
    )
    .map((f) =>
      lines[f.start.line].slice(f.start.character, f.end.character),
    );
}

/** Codes this issue is about; other checks are out of scope here. */
const typeCodes = [
  "allium.definition.unused",
  "allium.type.undefinedReference",
];

test("contract types from #106 are all referenced", () => {
  const findings = analyzeAllium(
    "-- allium: 3\nvalue Report {\n    path: String\n}\n\nenum Mode { quick | full }\n\nenum Kind { a | b }\n\ncontract Checker {\n    run_check: (mode: Mode) -> Report\n    list_kinds: () -> List<Kind>\n}\n",
  );
  assert.deepEqual(
    findings.filter((f) => typeCodes.includes(f.code)),
    [],
  );
});

test("undeclared types in contract signatures are errors at the name", () => {
  const src =
    "value Report {\n    path: String\n}\n\ncontract Checker {\n    run_check: (mode: Moed) -> Reprot\n    list_kinds: (filter: Set<Filtre>) -> List<Knid>?\n    save: (report: Report) -> Report\n    raw: (x: Any) -> Void\n}\n";
  const findings = analyzeAllium(src);
  assert.deepEqual(
    flaggedText(src, findings, "allium.type.undefinedReference"),
    ["Moed", "Reprot", "Filtre", "Knid"],
  );
});

// --- ALP-30: meaning no longer comes from plural names ---
// Mirrors the Rust tests under the same heading in
// crates/allium-parser/src/analysis.rs.

const SLOTS =
  "entity Candidacy {\n    status: open | closed\n    {field}\n}\n\n" +
  "entity InterviewSlot {\n    candidacy: Candidacy\n    status: proposed | confirmed\n}\n\n" +
  "entity Invitation {\n    candidacy: Candidacy\n}\n\n" +
  "entity Person {\n    candidacy: Candidacy\n}\n";

function relationship(field: string): [string, ReturnType<typeof analyzeAllium>] {
  const src = SLOTS.replace("{field}", field);
  return [src, analyzeAllium(src)];
}

function messagesFor(
  findings: ReturnType<typeof analyzeAllium>,
  code: string,
): string[] {
  return findings.filter((f) => f.code === code).map((f) => f.message);
}

test("ALP-30: a relationship that states its cardinality draws nothing", () => {
  for (const field of [
    "slots: Set<InterviewSlot> with candidacy = this",
    "invitation: Invitation? with candidacy = this",
    "staff: Set<Person> with candidacy = this",
    "lead: Person? with candidacy = this",
  ]) {
    const [, findings] = relationship(field);
    assert.deepEqual(
      findings.filter(
        (f) =>
          f.code.startsWith("allium.relationship.") ||
          f.code === "allium.type.undefinedReference",
      ),
      [],
      field,
    );
  }
});

test("ALP-30: a bare relationship is deprecated with the type its name implied", () => {
  for (const [field, target, advice] of [
    [
      "slots: InterviewSlot with candidacy = this",
      "InterviewSlot",
      "Its plural name makes it a collection, so write `Set<InterviewSlot>`.",
    ],
    [
      "invitation: Invitation with candidacy = this",
      "Invitation",
      "Its singular name makes it at most one, so write `Invitation?`.",
    ],
    [
      "staff: Person with candidacy = this",
      "Person",
      "Its name does not say how many: write `Person?` for at most one or `Set<Person>` for any number.",
    ],
  ]) {
    const [src, findings] = relationship(field);
    const code = "allium.relationship.implicitCardinality";
    assert.deepEqual(flaggedText(src, findings, code), [target], field);
    const [message] = messagesFor(findings, code);
    const name = field.split(":")[0];
    assert.equal(
      message,
      `Relationship '${name}' takes its cardinality from its name, which is deprecated. ${advice} Allium no longer reads meaning from plural names (ALP-30); guidance that says otherwise predates the change.`,
    );
    assert.equal(findings.find((f) => f.code === code)?.severity, "warning");
  }
});

test("ALP-30: a relationship is at most one or a set", () => {
  for (const [field, ty] of [
    ["slots: List<InterviewSlot> with candidacy = this", "List<InterviewSlot>"],
    ["slots: Sequence<InterviewSlot> with candidacy = this", "Sequence<InterviewSlot>"],
    ["slots: Set<InterviewSlot>? with candidacy = this", "Set<InterviewSlot>?"],
  ]) {
    const [src, findings] = relationship(field);
    const code = "allium.relationship.invalidType";
    assert.deepEqual(flaggedText(src, findings, code), [ty], field);
    assert.equal(
      messagesFor(findings, code)[0],
      `Relationship 'slots' has type \`${ty}\`. A relationship holds \`T?\` (at most one) or \`Set<T>\` (any number) of an entity \`T\`.`,
    );
    assert.equal(findings.find((f) => f.code === code)?.severity, "error");
  }
});

test("ALP-30: a relationship target must be declared", () => {
  for (const [field, target] of [
    ["slots: Set<InterviewSlots> with candidacy = this", "InterviewSlots"],
    ["slots: Slot? with candidacy = this", "Slot"],
  ]) {
    const [src, findings] = relationship(field);
    assert.deepEqual(
      flaggedText(src, findings, "allium.type.undefinedReference"),
      [target],
      field,
    );
  }
});

test("ALP-30: reverse and variant relationships are read the same way", () => {
  for (const [src, target, name] of [
    [
      "entity ShardGroup {\n    name: String\n}\n\nentity Shard {\n    group: ShardGroup\n    ShardGroup.shards: Shard with group = this\n    ShardGroup.primary: Shard? with group = this\n}\n",
      "Shard",
      "shards",
    ],
    [
      "entity Node {\n    kind: Leaf\n}\n\nvariant Leaf : Node {\n    tags: Tag with node = this\n}\n\nentity Tag {\n    node: Node\n}\n",
      "Tag",
      "tags",
    ],
  ]) {
    const findings = analyzeAllium(src);
    const code = "allium.relationship.implicitCardinality";
    assert.deepEqual(flaggedText(src, findings, code), [target]);
    assert.ok(messagesFor(findings, code)[0].includes(`'${name}'`));
  }
});

test("ALP-30: a set relationship is a collection and an optional one is not", () => {
  const [src, findings] = relationship(
    "slots: Set<InterviewSlot> with candidacy = this\n    " +
      "invitation: Invitation? with candidacy = this\n    " +
      "busy: Boolean = slots.overlapping(status)\n    " +
      "sent: Boolean = invitation.delivered",
  );
  assert.deepEqual(
    flaggedText(src, findings, "allium.collection.unknownMethod"),
    ["overlapping"],
  );
});

test("ALP-30: collection-ness of relationships for unknown methods", () => {
  for (const [field, flagged] of [
    ["slots: InterviewSlot with candidacy = this", ["overlapping"]],
    ["slot: InterviewSlot with candidacy = this", []],
    ["staff: InterviewSlot with candidacy = this", []],
  ] as const) {
    const name = field.split(":")[0];
    const [src, findings] = relationship(
      `${field}\n    busy: Boolean = ${name}.overlapping(status)`,
    );
    assert.deepEqual(
      flaggedText(src, findings, "allium.collection.unknownMethod"),
      flagged,
      field,
    );
  }
});

test("ALP-30: a bare entity name is not a collection for unknown methods", () => {
  const src =
    "entity User {\n    active: Boolean\n}\n\nrule R {\n    when: Go()\n    ensures: User.created(active: true)\n}\n\nrule S {\n    when: User.active becomes true\n    ensures: Done()\n}\n";
  assert.deepEqual(
    flaggedText(src, analyzeAllium(src), "allium.collection.unknownMethod"),
    [],
  );
});

const USERS =
  "entity User {\n    active: Boolean\n}\n\n" +
  "entity Person {\n    active: Boolean\n}\n\n" +
  "rule Sweep {\n    when: SweepRequested()\n    {body}\n}\n";

function collection(body: string): [string, ReturnType<typeof analyzeAllium>] {
  const src = USERS.replace("{body}", body);
  return [src, analyzeAllium(src)];
}

test("ALP-30: an entity name as a value means all its instances", () => {
  for (const body of [
    "for u in User where active:\n        ensures: u.active = false",
    "let n = User.count\n    ensures: Report.created(total: n)",
    "requires: User.any(u => u.active)\n    ensures: Done()",
    "let live = User where active\n    ensures: Done(live)",
  ]) {
    const [, findings] = collection(body);
    assert.deepEqual(
      findings.filter((f) => f.code.startsWith("allium.collection.")),
      [],
      body,
    );
  }
});

test("ALP-30: a plural entity name is deprecated wherever it appears", () => {
  for (const body of [
    "for u in Users where active:\n        ensures: u.active = false",
    "let n = Users.count\n    ensures: Report.created(total: n)",
    "requires: Users.any(u => u.active)\n    ensures: Done()",
    "let live = Users where active\n    ensures: Done(live)",
    "requires: someone in Users\n    ensures: Done()",
    "ensures: Report.created(group: Users)",
  ]) {
    const [src, findings] = collection(body);
    const code = "allium.collection.pluralName";
    assert.deepEqual(flaggedText(src, findings, code), ["Users"], body);
    assert.equal(
      messagesFor(findings, code)[0],
      "`Users` for all instances of `User` is deprecated. Write `User`: an entity's name used as a value means all its instances. Allium no longer reads meaning from plural names (ALP-30); guidance that says otherwise predates the change.",
    );
  }
});

test("ALP-30: an undeclared name in a collection position is unknown", () => {
  for (const body of [
    "for p in People:\n        ensures: p.active = false",
    "let n = People.count\n    ensures: Report.created(total: n)",
    "let live = People where active\n    ensures: Done(live)",
    "requires: someone in People\n    ensures: Done()",
  ]) {
    const [src, findings] = collection(body);
    const code = "allium.collection.unknownEntity";
    assert.deepEqual(flaggedText(src, findings, code), ["People"], body);
    assert.equal(
      messagesFor(findings, code)[0],
      "`People` is not a declared entity. For all instances of an entity, write the entity's name. Allium no longer reads meaning from plural names (ALP-30); guidance that says otherwise predates the change.",
    );
  }
});

test("ALP-30: plural-looking names that are declared or called are left alone", () => {
  // A declared entity named like a plural is that entity.
  const declared = analyzeAllium(
    "entity Setting {\n    on: Boolean\n}\n\nentity Settings {\n    on: Boolean\n}\n\nrule R {\n    when: Go()\n    for s in Settings:\n        ensures: s.on = true\n}\n",
  );
  assert.equal(
    declared.some((f) => f.code === "allium.collection.pluralName"),
    false,
  );
  // A trigger whose name looks plural is a call, not a collection.
  const [, called] = collection("ensures: Users()");
  assert.equal(
    called.some((f) => f.code.startsWith("allium.collection.")),
    false,
  );
});

test("ALP-30: an entity used only through its deprecated plural is not unused", () => {
  const [, findings] = collection(
    "for u in Users:\n        ensures: u.active = false",
  );
  const unused = findings
    .filter((f) => f.code === "allium.entity.unused")
    .map((f) => f.message);
  assert.deepEqual(unused, [
    "Entity 'Person' is declared but not referenced elsewhere in this specification.",
  ]);
});

test("ALP-30: surfaces iterate over relationships that hold any number", () => {
  const spec = (field: string) =>
    `entity Slot {\n    team: Team\n}\n\nentity Team {\n    ${field}\n}\n\nsurface Roster {\n    facing viewer: Team\n    exposes:\n        for s in viewer.slots:\n            s.team\n}\n`;
  for (const [field, iterable] of [
    ["slots: Set<Slot> with team = this", true],
    ["slots: Slot with team = this", true],
    ["slots: Slot? with team = this", false],
  ] as const) {
    const findings = analyzeAllium(spec(field));
    assert.equal(
      findings.some((f) => f.code === "allium.surface.nonCollectionIteration"),
      !iterable,
      field,
    );
  }
});

test("AST findings are placed by character, not UTF-8 byte", () => {
  const src =
    "-- naïve café\nentity User {\n    active: Boolean\n}\n\nrule R {\n    when: Go()\n    for u in Users:\n        ensures: u.active = false\n}\n";
  assert.deepEqual(
    flaggedText(src, analyzeAllium(src), "allium.collection.pluralName"),
    ["Users"],
  );
});
