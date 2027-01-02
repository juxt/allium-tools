import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const script = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../collect-release-assets.sh",
);

const ARTIFACTS = [
  "allium-x86_64-unknown-linux-gnu/allium-x86_64-unknown-linux-gnu.tar.gz",
  "allium-aarch64-unknown-linux-gnu/allium-aarch64-unknown-linux-gnu.tar.gz",
  "allium-x86_64-apple-darwin/allium-x86_64-apple-darwin.tar.gz",
  "allium-aarch64-apple-darwin/allium-aarch64-apple-darwin.tar.gz",
  "allium-x86_64-pc-windows-msvc/allium-x86_64-pc-windows-msvc.zip",
  "allium-bottle-aarch64-apple-darwin/allium-3.1.0.arm64_sequoia.bottle.tar.gz",
  "allium-release-artifacts/allium-vscode-3.1.0.vsix",
  "allium-release-artifacts/allium-lsp-3.1.0.tar.gz",
];

/** Workflow artifacts as actions/download-artifact leaves them. */
function downloadedArtifacts(t, files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "allium-release-assets-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  for (const file of files) {
    const target = path.join(dir, "artifacts", file);
    fs.mkdirSync(path.dirname(target), { recursive: true });
    fs.writeFileSync(target, file);
  }
  return dir;
}

const collect = (dir) =>
  spawnSync(script, ["3.1.0", "artifacts", "release"], {
    cwd: dir,
    encoding: "utf8",
  });

test("every release file has a checksum that verifies", (t) => {
  const dir = downloadedArtifacts(t, [
    ...ARTIFACTS,
    "allium-bottle-aarch64-apple-darwin/meta-aarch64-apple-darwin.txt",
    "allium-release-artifacts/SHA256SUMS.txt",
  ]);
  const collected = collect(dir);
  assert.equal(collected.status, 0, collected.stderr);

  const release = path.join(dir, "release");
  const names = ARTIFACTS.map((file) => path.basename(file)).sort();
  assert.deepEqual(
    fs.readdirSync(release).sort(),
    [...names, "SHA256SUMS.txt"].sort(),
  );
  const sums = fs.readFileSync(path.join(release, "SHA256SUMS.txt"), "utf8");
  const listed = sums.match(/(?<= \.\/).+$/gm).sort();
  assert.deepEqual(listed, names);
  const verified = spawnSync(
    "sh",
    [
      "-c",
      "if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi",
    ],
    { cwd: release, encoding: "utf8" },
  );
  assert.equal(verified.status, 0, verified.stderr);
});

for (const missing of [ARTIFACTS[0], ARTIFACTS[5]]) {
  test(`a release without ${path.basename(missing)} is refused`, (t) => {
    const dir = downloadedArtifacts(
      t,
      ARTIFACTS.filter((file) => file !== missing),
    );
    const collected = collect(dir);
    assert.equal(collected.status, 1);
    assert.match(collected.stderr, /Error: missing/);
    assert.equal(fs.existsSync(path.join(dir, "release")), false);
  });
}
