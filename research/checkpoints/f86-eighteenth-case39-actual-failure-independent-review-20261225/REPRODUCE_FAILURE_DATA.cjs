// Pure DATA only; all input texts must already be present. No network or decompression.
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const [reviewDir,inputDir,reportFile] = process.argv.slice(2);
if (!reviewDir || !inputDir || !reportFile) throw Error("usage: node REPRODUCE_FAILURE_DATA.cjs REVIEW_DIR INPUT_DIR REPORT.json");
const read = p => fs.readFileSync(p,"utf8");
const recipe = JSON.parse(read(path.join(reviewDir,"INPUT_RECIPE.json")));
const H = vm.runInNewContext(read(path.join(reviewDir,recipe.hash_helpers)) + "\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const I = {failure:{},original:{},git:JSON.parse(read(path.join(reviewDir,recipe.git_evidence)))};
for (const row of recipe.ordered_inputs) {
  const text = read(path.join(inputDir,row.input_file));
  const pin = H.fingerprint(text);
  for (const k of ["bytes","sha256","git_blob_sha1","mode"]) if (pin[k] !== row[k]) throw Error("input identity: "+row.input_file+" "+k);
  if (row.group === "reference") I[row.key] = text;
  else I[row.group][row.key] = text;
}
const verify = vm.runInNewContext(read(path.join(reviewDir,recipe.checker)) + "\nverifyCase39SavedFailure");
const report = verify(I,H);
const serialized = H.canon(report)+"\n";
if (serialized !== read(path.join(reviewDir,recipe.report))) throw Error("report bytes differ");
fs.writeFileSync(reportFile,serialized);
if (report.failed.length) process.exitCode=1;
