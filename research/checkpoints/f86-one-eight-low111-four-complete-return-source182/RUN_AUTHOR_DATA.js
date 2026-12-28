"use strict";
const fs = require("fs");
const path = require("path");
const packet = path.resolve(process.argv[2] || __dirname);
const recipe = JSON.parse(fs.readFileSync(path.join(packet, "AUTHOR_DATA_INPUT_RECIPE.json"), "utf8"));
const helpers = fs.readFileSync(path.join(packet, recipe.hash_helper), "utf8");
const H = new Function(helpers + "; return {fingerprint};")();
const files = {};
for (const row of recipe.inputs) {
  const body = fs.readFileSync(path.join(packet, row.file), "utf8");
  const actual = H.fingerprint(body);
  for (const field of ["bytes", "sha256", "git_blob_sha1", "mode"]) {
    if (actual[field] !== row[field]) throw new Error("Input mismatch: " + row.file + ":" + field);
  }
  files[row.file] = body;
}
const code = fs.readFileSync(path.join(packet, recipe.checker), "utf8");
const verify = new Function(code + "; return verifyFourCompleteReturnSource;")();
const report = verify(files, H);
const expected = JSON.parse(fs.readFileSync(path.join(packet, "AUTHOR_DATA_REPORT.json"), "utf8"));
if (JSON.stringify(report) !== JSON.stringify(expected)) throw new Error("Current report mismatch");
if (process.argv[3]) fs.writeFileSync(process.argv[3], JSON.stringify(report, null, 2) + "\n");
process.stdout.write(JSON.stringify({status: report.status, passed: report.passed, failed: report.failed}) + "\n");
if (report.failed) process.exitCode = 1;
