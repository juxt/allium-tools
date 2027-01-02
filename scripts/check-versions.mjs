#!/usr/bin/env node
// Check that every manifest and lockfile in this repo has the same version.
//
// Usage:
//   node scripts/check-versions.mjs              # they agree with each other
//   node scripts/check-versions.mjs --tag v3.1.0 # and with a release tag
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = (file) => fs.readFileSync(path.join(root, file), "utf8");
const match = (text, pattern) => text.match(pattern)?.[1] ?? "(not found)";

function collectVersions() {
  const versions = [];
  const add = (source, version) => versions.push({ source, version });

  const cargo = read("Cargo.toml");
  add("Cargo.toml", match(cargo, /^version = "([^"]+)"$/m));
  add(
    "Cargo.toml (allium-parser requirement)",
    match(cargo, /^allium-parser = \{.*version = "=([^"]+)"/m),
  );
  const cargoLock = read("Cargo.lock");
  for (const name of ["allium-parser", "allium-cli", "allium-wasm"]) {
    const pattern = new RegExp(`^name = "${name}"\\nversion = "([^"]+)"`, "m");
    add(`Cargo.lock (${name})`, match(cargoLock, pattern));
  }

  for (const file of [
    "package.json",
    "packages/allium-lsp/package.json",
    "extensions/allium/package.json",
  ]) {
    add(file, JSON.parse(read(file)).version);
  }
  const npmLock = JSON.parse(read("package-lock.json"));
  add("package-lock.json", npmLock.version);
  // The WASM parser package is generated and git-ignored, and `npm install`
  // copies the version of whatever build is on disk into the lockfile.
  const generated = "packages/allium-parser-wasm";
  for (const [name, entry] of Object.entries(npmLock.packages)) {
    if (!name.includes("node_modules/") && name !== generated) {
      add(`package-lock.json (${name || "root"})`, entry.version);
    }
  }
  return versions;
}

function main(argv) {
  if (argv.length > 0 && (argv[0] !== "--tag" || argv.length !== 2)) {
    process.stderr.write("Usage: check-versions.mjs [--tag v<version>]\n");
    return 2;
  }
  const versions = collectVersions();
  const expected =
    argv.length > 0 ? argv[1].replace(/^v/, "") : versions[0].version;
  const wrong = versions.filter(({ version }) => version !== expected);
  for (const { source, version } of wrong) {
    process.stderr.write(`${source}: ${version}, expected ${expected}\n`);
  }
  if (wrong.length > 0) {
    process.stderr.write(
      "Run ./scripts/version-bump.mjs <version> to bring them together.\n",
    );
    return 1;
  }
  process.stdout.write(`All ${versions.length} versions are ${expected}.\n`);
  return 0;
}

process.exitCode = main(process.argv.slice(2));
