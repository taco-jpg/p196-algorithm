import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";

function pin(bytes) {
  return {
    bytes: bytes.length,
    sha256: crypto.createHash("sha256").update(bytes).digest("hex"),
    git_blob: crypto.createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex")
  };
}
function exact(bytes, expected, label) {
  const actual = pin(bytes);
  for (const key of ["bytes", "sha256", "git_blob"]) {
    if (actual[key] !== expected[key]) throw new Error(label + ": " + key + " differs");
  }
  const raw = bytes.toString("utf8");
  if (!Buffer.from(raw, "utf8").equals(bytes)) throw new Error(label + ": UTF-8 round trip differs");
  return raw;
}
const args = process.argv.slice(2);
if (args.length !== 4) throw new Error("Usage: node reproduce.mjs REPRODUCTION.json INPUT_DIRECTORY CHECKER.js EXPECTED_REPORT.json");
const [manifestPath, directory, checkerPath, reportPath] = args;
const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
if (manifest.schema !== "p196-owner356-complete-control-reproduction-v1") throw new Error("Wrong reproduction schema");
const input = { component: {}, host: {} };
for (const item of manifest.inputs) {
  if (!["component", "host"].includes(item.group) || !/^[a-z_]+$/.test(item.key)) throw new Error("Wrong bounded input key");
  if (item.path !== item.group + "/" + item.key + ".txt") throw new Error("Wrong exact input path");
  if (Object.prototype.hasOwnProperty.call(input[item.group], item.key)) throw new Error("Duplicate input");
  input[item.group][item.key] = exact(fs.readFileSync(path.join(directory, item.path)), item, item.path);
}
if (Object.keys(input.component).length !== 8 || Object.keys(input.host).length !== 11) throw new Error("Incomplete input corpus");
const checker = exact(fs.readFileSync(checkerPath), manifest.checker, "checker");
const expected = exact(fs.readFileSync(reportPath), manifest.report, "report");
const actual = JSON.stringify(Function("return (" + checker + ");")()(input), null, 2) + "\n";
if (actual !== expected) throw new Error("Complete independent report differs");
const result = JSON.parse(actual);
if (result.failed !== 0 || result.independent_checks !== 366 || result.findings_count !== 25) throw new Error("Final independent verdict differs");
process.stdout.write(JSON.stringify({
  status: "COMPLETE_REPORT_EXACT",
  report: pin(Buffer.from(actual)),
  independent_checks: result.independent_checks,
  findings: result.findings_count,
  native_processes: 0,
  provider_originals: 0
}, null, 2) + "\n");
