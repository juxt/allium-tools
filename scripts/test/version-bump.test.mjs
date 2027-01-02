import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const root = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../..",
);

/** A copy of the files a version bump reads and writes. */
function copyOfRepo(t) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "allium-version-bump-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  for (const entry of [
    "Cargo.toml",
    "Cargo.lock",
    "crates",
    "package.json",
    "package-lock.json",
    "packages/allium-lsp/package.json",
    "extensions/allium/package.json",
    "scripts",
  ]) {
    fs.cpSync(path.join(root, entry), path.join(dir, entry), {
      recursive: true,
    });
  }
  return dir;
}

const run = (dir, command, ...args) =>
  spawnSync(command, args, { cwd: dir, encoding: "utf8" });
const bump = (dir, ...args) => run(dir, "./scripts/version-bump.mjs", ...args);
const check = (dir, ...args) =>
  run(dir, "node", "scripts/check-versions.mjs", ...args);

test("a bump moves every manifest and lockfile to the new version", (t) => {
  const dir = copyOfRepo(t);
  const bumped = bump(dir, "99.1.2");
  assert.equal(bumped.status, 0, bumped.stderr);
  const checked = check(dir, "--tag", "v99.1.2");
  assert.equal(checked.status, 0, checked.stderr);
});

test("cargo accepts the bumped Cargo.lock without changing it", (t) => {
  const dir = copyOfRepo(t);
  assert.equal(bump(dir, "99.1.2").status, 0);
  const metadata = run(
    dir,
    "cargo",
    "metadata",
    "--locked",
    "--format-version",
    "1",
  );
  assert.equal(metadata.status, 0, metadata.stderr);
});

test("a bump leaves third-party packages in package-lock.json alone", (t) => {
  const dir = copyOfRepo(t);
  const thirdParty = () => {
    const { packages } = JSON.parse(
      fs.readFileSync(path.join(dir, "package-lock.json"), "utf8"),
    );
    return Object.entries(packages).filter(([name]) =>
      name.includes("node_modules/"),
    );
  };
  const before = thirdParty();
  assert.equal(bump(dir, "99.1.2").status, 0);
  assert.deepEqual(thirdParty(), before);
});

test("a bump that can't find a version changes nothing", (t) => {
  const dir = copyOfRepo(t);
  const cargo = path.join(dir, "Cargo.toml");
  const before = fs.readFileSync(cargo, "utf8");
  fs.writeFileSync(path.join(dir, "extensions/allium/package.json"), "{}");
  const bumped = bump(dir, "99.1.2");
  assert.equal(bumped.status, 1);
  assert.match(bumped.stderr, /extensions\/allium\/package\.json: no version/);
  assert.equal(fs.readFileSync(cargo, "utf8"), before);
});

test("a malformed version is refused", (t) => {
  const dir = copyOfRepo(t);
  for (const args of [
    [],
    ["3.1"],
    ["v3.1.0"],
    ["3.1.0", "3.2.0"],
    ["--dryrun", "3.1.0"],
  ]) {
    const bumped = bump(dir, ...args);
    assert.equal(bumped.status, 1, args.join(" "));
    assert.match(bumped.stderr, /^Usage/);
  }
});

test("a dry run writes nothing", (t) => {
  const dir = copyOfRepo(t);
  const files = [
    "Cargo.toml",
    "Cargo.lock",
    "package.json",
    "package-lock.json",
  ];
  const contents = () =>
    files.map((file) => fs.readFileSync(path.join(dir, file), "utf8"));
  const before = contents();
  assert.equal(bump(dir, "--dry-run", "99.1.2").status, 0);
  assert.deepEqual(contents(), before);
});

test("the version check ignores the generated WASM package", (t) => {
  const dir = copyOfRepo(t);
  const file = path.join(dir, "package-lock.json");
  const lock = JSON.parse(fs.readFileSync(file, "utf8"));
  lock.packages["packages/allium-parser-wasm"].version = "0.0.1";
  fs.writeFileSync(file, JSON.stringify(lock));
  const checked = check(dir);
  assert.equal(checked.status, 0, checked.stderr);
});

test("the version check names the file that is behind", (t) => {
  const dir = copyOfRepo(t);
  const file = path.join(dir, "packages/allium-lsp/package.json");
  const manifest = JSON.parse(fs.readFileSync(file, "utf8"));
  fs.writeFileSync(file, JSON.stringify({ ...manifest, version: "0.0.1" }));
  const checked = check(dir);
  assert.equal(checked.status, 1);
  assert.match(checked.stderr, /packages\/allium-lsp\/package\.json: 0\.0\.1/);
});
