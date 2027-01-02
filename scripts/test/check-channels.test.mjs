import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const script = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../check-channels.sh",
);

const crate = (name, ...versions) =>
  versions
    .map(([vers, yanked = false]) =>
      JSON.stringify({ name, vers, deps: [], yanked }),
    )
    .join("\n");

/** What each channel serves when all of them are up to date. */
const UP_TO_DATE = {
  "releases/download/v3.1.0/SHA256SUMS.txt": "sums",
  "index.crates.io/al/li/allium-parser": crate("allium-parser", ["3.1.0"]),
  "index.crates.io/al/li/allium-cli": crate("allium-cli", ["3.1.0"]),
  "homebrew-allium/HEAD/Formula/allium.rb": '  version "3.1.0"\n',
  "aur.archlinux.org": '{"results":[{"Version":"3.1.0-1"}]}',
  "juxt/allium/HEAD/.claude-plugin/plugin.json": '{\n  "version": "3.5.0"\n}',
  "juxt/allium/HEAD/.codex-plugin/plugin.json": '{\n  "version": "3.5.0"\n}',
  "juxt/allium/refs/tags/v3.5.0/": "{}",
  "claude-plugins/HEAD/": '{\n  "version": "3.5.0"\n}',
};

/** Run the script with a `curl` that answers from `channels`. */
function checkChannels(t, channels, args = ["--tools", "3.1.0"]) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "allium-channels-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(dir, "channels.json"), JSON.stringify(channels));
  // Node's path can hold a space, which a `#!` line can't.
  fs.writeFileSync(
    path.join(dir, "curl"),
    `#!/bin/sh\nexec "${process.execPath}" "${dir}/curl.cjs" "$@"\n`,
    { mode: 0o755 },
  );
  fs.writeFileSync(
    path.join(dir, "curl.cjs"),
    `const channels = require("./channels.json");
const args = process.argv.slice(2);
const url = args.find((arg) => arg.startsWith("https://"));
const key = Object.keys(channels).find((part) => url.includes(part));
const body = key === undefined ? 404 : channels[key];
if (args.includes("-w")) process.stdout.write(typeof body === "number" ? String(body) : "206");
else if (typeof body === "number") process.exitCode = 22;
else process.stdout.write(body);
`,
  );
  const env = { ...process.env, PATH: `${dir}:${process.env.PATH}` };
  return spawnSync(script, args, { encoding: "utf8", env });
}

test("passes when every channel has the version", (t) => {
  const result = checkChannels(t, UP_TO_DATE);
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("fails and names a channel that is behind", (t) => {
  const result = checkChannels(t, {
    ...UP_TO_DATE,
    "homebrew-allium/HEAD/Formula/allium.rb": '  version "3.0.0"\n',
  });
  assert.equal(result.status, 1);
  assert.match(result.stdout, /^Homebrew +3\.0\.0 +expected 3\.1\.0$/m);
});

test("ignores a yanked crate version", (t) => {
  const result = checkChannels(t, {
    ...UP_TO_DATE,
    "index.crates.io/al/li/allium-cli": crate(
      "allium-cli",
      ["3.0.0"],
      ["3.1.0", true],
    ),
  });
  assert.equal(result.status, 1);
  assert.match(result.stdout, /^crates\.io allium-cli +3\.0\.0 +expected/m);
});

test("reports an outdated AUR package without failing", (t) => {
  const result = checkChannels(t, {
    ...UP_TO_DATE,
    "aur.archlinux.org": '{"results":[{"Version":"2.0.0-1"}]}',
  });
  assert.equal(result.status, 0);
  assert.match(result.stdout, /^AUR +2\.0\.0 +expected 3\.1\.0/m);
});

test("tells a channel it could not read from one that is behind", (t) => {
  for (const channel of [
    "releases/download/v3.1.0/SHA256SUMS.txt",
    "index.crates.io/al/li/allium-cli",
  ]) {
    const result = checkChannels(t, { ...UP_TO_DATE, [channel]: 503 });
    assert.equal(result.status, 2, channel);
    assert.match(result.stdout, /could not read/);
  }
});

test("does not call plugin channels behind when the plugin's version is unreadable", (t) => {
  const { version } = JSON.parse(
    fs.readFileSync(path.resolve(path.dirname(script), "../package.json")),
  );
  const channels = JSON.parse(
    JSON.stringify(UP_TO_DATE).replaceAll("3.1.0", version),
  );
  channels["juxt/allium/HEAD/.claude-plugin/plugin.json"] = 503;
  const result = checkChannels(t, channels, []);
  assert.equal(result.status, 2, result.stdout);
  assert.match(result.stdout, /marketplace +3\.5\.0 +nothing to compare with/);
});

test("compares the plugin's channels with the plugin's own version", (t) => {
  const { version } = JSON.parse(
    fs.readFileSync(path.resolve(path.dirname(script), "../package.json")),
  );
  const channels = JSON.parse(
    JSON.stringify(UP_TO_DATE).replaceAll("3.1.0", version),
  );
  assert.equal(checkChannels(t, channels, []).status, 0);

  channels["claude-plugins/HEAD/"] = '{\n  "version": "3.4.0"\n}';
  delete channels["juxt/allium/refs/tags/v3.5.0/"];
  const result = checkChannels(t, channels, []);
  assert.equal(result.status, 1);
  assert.match(
    result.stdout,
    /^Plugin release tag +missing +expected 3\.5\.0/m,
  );
  assert.match(result.stdout, /marketplace +3\.4\.0 +expected 3\.5\.0/);
});
