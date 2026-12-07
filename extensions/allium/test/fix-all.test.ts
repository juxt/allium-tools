import test from "node:test";
import assert from "node:assert/strict";
import { planSafeFixesByCategory } from "../src/language-tools/fix-all";

test("plans missing ensures scaffold edits", () => {
  const text = `rule A {\n  when: Ping()\n}\n`;
  const edits = planSafeFixesByCategory(text, "strict", "missingEnsures");
  assert.equal(edits.length, 1);
  assert.match(edits[0].text, /ensures: TODO\(\)/);
});

test("plans temporal guard edits", () => {
  const text = `entity Invitation {\n  expires_at: Timestamp\n  status: String\n}\n\nrule Expire {\n  when: invitation: Invitation.expires_at <= now\n  ensures: invitation.status = expired\n}\n`;
  const edits = planSafeFixesByCategory(text, "strict", "temporalGuards");
  assert.equal(edits.length, 1);
  assert.match(edits[0].text, /requires: TODO\(\) -- add temporal guard/);
});

test("applies plural-form fixes that keep their meaning (ALP-30)", () => {
  const text =
    "entity Slot {\n  team: Team\n}\n\n" +
    "entity Team {\n" +
    "  slots: Slot with team = this\n" +
    "  slot: Slot with team = this\n" +
    "  staff: Slot with team = this\n" +
    "}\n\n" +
    "rule Sweep {\n  when: Go()\n  for s in Slots:\n    ensures: Done(s)\n}\n";
  const edits = planSafeFixesByCategory(text, "strict", "all");
  let fixed = text;
  for (const edit of edits) {
    fixed =
      fixed.slice(0, edit.startOffset) + edit.text + fixed.slice(edit.endOffset);
  }
  assert.match(fixed, /slots: Set<Slot> with/);
  assert.match(fixed, /slot: Slot\? with/);
  // An undecided relationship needs the author's choice.
  assert.match(fixed, /staff: Slot with/);
  assert.match(fixed, /for s in Slot:/);
});

test("plural-form fixes respect suppressions", () => {
  const text =
    "entity Slot {\n  active: Boolean\n}\n\n" +
    "rule Sweep {\n  when: Go()\n  -- allium-ignore allium.collection.pluralName\n  for s in Slots:\n    ensures: Done(s)\n}\n";
  const edits = planSafeFixesByCategory(text, "strict", "all");
  assert.equal(edits.some((e) => e.text === "Slot"), false);
});
