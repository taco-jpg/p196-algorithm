import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";

const root = path.resolve(process.argv[2] || ".");
const outputDir = path.resolve(process.argv[3] || path.join(root, "replayed"));
const pin = (text) => {
  const data = Buffer.from(text, "utf8");
  return {bytes:data.length,sha256:crypto.createHash("sha256").update(data).digest("hex"),
    git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+data.length+"\0")).update(data).digest("hex")};
};
const exact = (actual, expected, label) => {
  if (actual.bytes !== expected.bytes || actual.sha256 !== expected.sha256 || actual.git_blob !== expected.git_blob)
    throw new Error("Pin mismatch: "+label);
};
const recipe = JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const inputRaw = fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8");
const builderRaw = fs.readFileSync(path.join(root,"build_source.js"),"utf8");
exact(pin(inputRaw),recipe.input,"BUILD_INPUTS.json");
exact(pin(builderRaw),recipe.builder,"build_source.js");
const result = new Function(builderRaw+"\nreturn buildObstruction;")()(JSON.parse(inputRaw));
if (Object.keys(result.files).length !== recipe.expected_outputs.length) throw new Error("Output count mismatch");
for (const entry of recipe.expected_outputs) {
  const raw = result.files[entry.path];
  if (typeof raw !== "string") throw new Error("Missing output: "+entry.path);
  exact(pin(raw),entry,entry.path);
}
if (result.report.passed !== 205 || result.report.findings_count !== 16) throw new Error("Unexpected author counts");
fs.mkdirSync(outputDir,{recursive:true});
for (const entry of recipe.expected_outputs) {
  const destination = path.join(outputDir,entry.path);
  fs.mkdirSync(path.dirname(destination),{recursive:true});
  fs.writeFileSync(destination,result.files[entry.path],"utf8");
}
process.stdout.write(JSON.stringify({status:"PASS",checks:205,findings:16,outputs:recipe.expected_outputs.length,
  source:pin(result.source),audit:pin(result.audit),author_report:pin(result.files["AUTHOR_REVIEW.json"]),
  native_executed:false,whole_word_DP_rerun:false})+"\n");
