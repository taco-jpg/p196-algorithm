"use strict";
// Prepared fixed-data reproduction entry point. No execution result is supplied by its placement.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const vm = require("node:vm");
const assert = require("node:assert/strict");
if (process.argv.length !== 2) throw new Error("This entry point accepts no arguments.");
const repository = path.resolve(__dirname, "../../../..");
const inputs = [
  {
    "content_index": 61,
    "path": "research/motif-certificates/nine-motif/p53-prefix-counterdata/control-sources/check--0250cc540d03.js",
    "bytes": 2136,
    "sha256": "6672c9747aeda0f06141bea1cf6155d511a7c0e02dd661c6cfffd9fc73e6422c",
    "git_blob": "0250cc540d035573736f836d9b58d20a82728c48"
  },
  {
    "content_index": 1280,
    "path": "research/motif-certificates/nine-motif/p53-prefix-counterdata/control-sources/extract--28bf4c419878.js",
    "bytes": 854,
    "sha256": "1a0c0dc3fc5d637517a3fb186720dbcfb55402288fc9dba71427776d242d7357",
    "git_blob": "28bf4c419878e8179d2ea0175ff96d18dee25d82"
  },
  {
    "content_index": 861,
    "path": "research/motif-certificates/nine-motif/p53-prefix-counterdata/verification-records/cut59--1cdaa10103e0.json",
    "bytes": 150150,
    "sha256": "4a2e7fbd1d5da512844d45ed66d25591c8b944bfe20eb92c429ba5a2fe078aa6",
    "git_blob": "1cdaa10103e0e587596af47b83f052605081e6b8"
  },
  {
    "content_index": 7375,
    "path": "research/motif-certificates/nine-motif/p53-prefix-counterdata/verification-records/checks--e38bcb15e597.json",
    "bytes": 99339,
    "sha256": "4b0ed2e0f95035bf7923de1c2503cafe3c4e12ca4d3cbf492cb9917181cfb78c",
    "git_blob": "e38bcb15e597a46232b4a05889f3b27202c55571"
  }
];
const selected = new Map();
for (const item of inputs) {
  const filename = path.join(repository, item.path);
  const stat = fs.lstatSync(filename);
  if (!stat.isFile() || stat.isSymbolicLink() || stat.size !== item.bytes || stat.size > 262144) {
    throw new Error("Exact regular input required: " + item.path);
  }
  const bytes = fs.readFileSync(filename);
  const sha256 = crypto.createHash("sha256").update(bytes).digest("hex");
  const git = crypto.createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex");
  if (bytes.length !== item.bytes || sha256 !== item.sha256 || git !== item.git_blob) {
    throw new Error("Whole immutable input mismatch: " + item.path);
  }
  const raw = bytes.toString("utf8");
  if (!Buffer.from(raw, "utf8").equals(bytes)) throw new Error("Lossless UTF-8 input required.");
  selected.set(item.content_index, raw);
}
const savedData = JSON.parse(selected.get(861));
const savedChecks = JSON.parse(selected.get(7375));
assert.equal(savedData.cycle.period, 12);
assert.equal(savedData.cycle.length, 59);
assert.equal(savedData.source_rows.length, 13);
function invokeFixed(source, expression, label) {
  const context = vm.createContext(Object.create(null), {codeGeneration: {strings: false, wasm: false}});
  const script = new vm.Script(source + "\n" + expression, {filename: label});
  const result = script.runInContext(context, {timeout: 5000});
  return JSON.parse(JSON.stringify(result));
}
// Reconstructing through the literal extractor preserves the original state-key order
// required by the unchanged checker's JSON.stringify equality predicate.
const cycle = invokeFixed(selected.get(1280),
  "extractP53Cut59(" + JSON.stringify(savedData.source_rows) + ")",
  "original-fixed-cut59-extractor.js");
assert.deepEqual(cycle, savedData.cycle);
const report = invokeFixed(selected.get(61),
  "checkP53Cut59(" + JSON.stringify(cycle) + ")",
  "original-fixed-cut59-checker.js");
assert.equal(report.schema, "P53_CUT59_FIXED_DATA_CHECKS_V1");
assert.equal(report.status, "EXACT_INTEGER_JAVASCRIPT_CHECKS_ONLY_NOT_LEAN");
assert.equal(report.comparisons, 1554);
assert.deepEqual(report.findings, []);
assert.deepEqual(report, savedChecks);
process.stdout.write(JSON.stringify({
  schema: "P196_SAVED_P53_CUT59_REPRODUCTION_V1",
  status: "PASS_EXACT_SAVED_FIXED_DATA_ONLY",
  input_identities: inputs,
  comparisons: report.comparisons,
  findings: report.findings,
  original_report_matched: true,
  proof_scope: "Recorded finite prefix data only; no complete right cap, current Lean proof, official object replay, actual196 orbit or all-time recurrence.",
  original_endpoint_requests: 0,
  repository_writes: 0
}, null, 2) + "\n");
