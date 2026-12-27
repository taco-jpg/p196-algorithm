"use strict";
const fs = require("fs"), path = require("path"), vm = require("vm");
const packet = path.resolve(process.argv[2]), output = path.resolve(process.argv[3]);
const read = p => fs.readFileSync(path.join(packet, p), "utf8");
const recipe = JSON.parse(read("INPUT_RECIPE.json"));
const H = vm.runInNewContext(read(recipe.helper) + "\n({fingerprint, canon})");
for (const row of recipe.input_rows) {
  const actual = H.fingerprint(read(row.path));
  for (const key of ["bytes","sha256","git_blob_sha1","mode"])
    if (actual[key] !== row[key]) throw new Error("Input mismatch: " + row.path + " / " + key);
}
const I = JSON.parse(read(recipe.evidence)), M = recipe.input_mapping;
for (const [key, value] of Object.entries(M)) {
  I[key] = typeof value === "string" ? read(value) :
    Object.fromEntries(Object.entries(value).map(([name, file]) => [name, read(file)]));
}
const verify = vm.runInNewContext(read(recipe.checker) + "\nverifyCase39CurrentContextJoin");
const report = verify(I,H), text = H.canon(report) + "\n";
if (text !== read(recipe.expected_report)) throw new Error("Report differs from sealed evidence");
fs.writeFileSync(output, text);
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed.length}) + "\n");
