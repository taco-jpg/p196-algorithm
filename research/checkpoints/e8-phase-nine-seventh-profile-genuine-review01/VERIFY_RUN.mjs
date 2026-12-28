#!/usr/bin/env node
// Offline review reproduction only. No network, compiler, proof replay, or Git mutation.
import { readFileSync } from "node:fs";
import { dirname, resolve, relative, isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";
import { verifySeventhPeer } from "./VERIFY.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(process.argv[2] || resolve(here, "../../.."));
const read = path => readFileSync(path, "utf8");
const hash = (algorithm, bytes) => createHash(algorithm).update(bytes).digest("hex");
const textPin = text => {
  const bytes = Buffer.from(text, "utf8");
  return {
    git_blob: hash("sha1", Buffer.concat([Buffer.from("blob " + bytes.length + "\0"), bytes])),
    sha256: hash("sha256", bytes),
    bytes: bytes.length
  };
};
const same = (a, b) => a.git_blob === b.git_blob && a.sha256 === b.sha256 && a.bytes === b.bytes;
const required = [
  ["INTEGRITY_HELPER.js", {git_blob:"bf64ce3b3d936f120ef6fde3438353dfa885faa4",sha256:"07aa0a03265d8afb0062b4c2d17e8a58991621965c8e71b6fd6f0113ef0c8111",bytes:2342}],
  ["GIT_HASH_HELPER.js", {git_blob:"22b22ee560f7e90636b8544186ff42af8ea762bd",sha256:"c243d33ba6abdb2659beeae65aed4c61a2ecaff6db3b732faa65670acff8b55d",bytes:1659}],
  ["VERIFY.mjs", {"git_blob":"0fd64496da039283963a8c68f10225e11a5b4de8","sha256":"856b1548f5c0e58451e2725e0ea0e88e344f4f9309912dd97691d9b8dab11e15","bytes":24569}],
  ["INPUTS.json", {"git_blob":"c712222ef36828073f0f2a08593cd8c69d8ed466","sha256":"39026987d161669dcce8dfb8c77735c936c6b9d693c2b63cf95264897982bbd6","bytes":350175}],
  ["CHECKS.json", {"git_blob":"3a31c7d87f85bf3c6c2b69fbe79f4ec1f9ebed12","sha256":"2e01d2f389597428cfa0d585f579398b206a1ddb8fb9db67d0118c0802f1d56c","bytes":263552}]
];
for (const [name, pin] of required) {
  if (!same(textPin(read(resolve(here, name))), pin)) throw Error("Pinned file mismatch: " + name);
}
const integritySource = read(resolve(here, "INTEGRITY_HELPER.js"));
const load = key => {
  if (key !== "RootRecoveryUtilitiesSource") throw Error("Unknown helper dependency: " + key);
  return integritySource;
};
const H = eval(integritySource);
const G = eval(read(resolve(here, "GIT_HASH_HELPER.js")));
const input = JSON.parse(read(resolve(here, "INPUTS.json")));
const bodies = {};
const repositoryPath = path => {
  const full = resolve(root, path), part = relative(root, full);
  if (isAbsolute(path) || part === ".." || part.startsWith("../")) throw Error("Unsafe repository path");
  return full;
};
for (const file of input.input_files) {
  const text = read(repositoryPath(file.path));
  if (!same(textPin(text), file.pin)) throw Error("Input mismatch: " + file.path);
  bodies[file.pin.git_blob] = text;
}
for (const file of input.additional_inputs) {
  if (!/^[A-Z_]+$/.test(file.role)) throw Error("Unsafe input role");
  const text = read(resolve(here, "inputs", file.role + ".json"));
  if (!same(textPin(text), file.pin)) throw Error("Additional input mismatch: " + file.role);
  bodies[file.pin.git_blob] = text;
}
const result = verifySeventhPeer(input, bodies, G);
const expected = JSON.parse(read(resolve(here, "CHECKS.json")));
if (JSON.stringify(H.canon(result)) !== JSON.stringify(H.canon(expected))) throw Error("Reproduced checks differ from the full sealed checks");
process.stdout.write(JSON.stringify({
  status: result.status,
  check_count: result.check_count,
  passed: result.passed,
  failed: result.failed,
  source_compiled: false,
  native_acceptance: null,
  network_requests: 0,
  compiler_invocations: 0
}, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
