#!/usr/bin/env node
// Set every package in this repo to one version.
// See docs/versioning.md for the versioning policy.
//
// Usage: ./scripts/version-bump.mjs [--dry-run] <version>
//
// The lockfiles are edited directly, because `cargo update` and `npm install`
// could also move third-party dependencies.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const args = process.argv.slice(2);
const dryRun = args[0] === "--dry-run";
if (dryRun) args.shift();
const [version] = args;
if (args.length !== 1 || !/^\d+\.\d+\.\d+$/.test(version)) {
  console.error("Usage: version-bump.mjs [--dry-run] <major.minor.patch>");
  process.exit(1);
}

const edited = new Map();

/** Put the new version between the two groups of every match of `pattern`. */
function setVersion(file, pattern) {
  const text =
    edited.get(file) ?? fs.readFileSync(path.join(root, file), "utf8");
  if (text.search(pattern) < 0) {
    throw new Error(`${file}: no version found by ${pattern}`);
  }
  edited.set(
    file,
    text.replace(pattern, (_, before, after) => before + version + after),
  );
}

setVersion("Cargo.toml", /^(version = ")[^"]*(")/m);
setVersion("Cargo.toml", /^(allium-parser = .*version = "=)[^"]*(")/m);
// The workspace's own crates are the ones without a `source`.
setVersion("Cargo.lock", /^(name = ".*"\nversion = ")[^"]*("\n(?!source))/gm);
for (const dir of ["", "packages/allium-lsp/", "extensions/allium/"]) {
  setVersion(`${dir}package.json`, /^( {2}"version": ")[^"]*(")/m);
}
setVersion("package-lock.json", /^( {2}"version": ")[^"]*(")/m);
// The workspace's own packages are the ones outside any node_modules.
setVersion(
  "package-lock.json",
  /^( {4}"(?!.*node_modules\/).*": \{\n(?: {6}"name": .*\n)? {6}"version": ")[^"]*(")/gm,
);

// Written only once every version has been found, so a failure changes nothing.
for (const [file, text] of edited) {
  if (!dryRun) fs.writeFileSync(path.join(root, file), text);
  console.log(`  ${dryRun ? "WOULD SET" : "SET"} ${file} to ${version}`);
}
