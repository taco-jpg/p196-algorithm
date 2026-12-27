import fs from "node:fs";
import crypto from "node:crypto";

const EXPECTED = {
  "code": {
    "bytes": 21312,
    "sha256": "c0ec51bd2eeaf16d5780c91afc8141371594e16545fe77aa1d386721e36ae54a",
    "git_blob": "1841fdd472fe93970f6fdb5ab0ddf1c6531cb5fa",
    "created": true,
    "readback": true
  },
  "input": {
    "bytes": 412991,
    "sha256": "e3924c57925a2fdf10c48c754a7d8631ef79c2486c9ccb791dca30a9ab7a3dff",
    "git_blob": "9f449499628a1042b767c85754dcb4ff4b2d5ca6",
    "created": true,
    "readback": true
  },
  "report": {
    "bytes": 261836,
    "sha256": "c0ba2819f5adb8930b0563fdb9742f0a259e87196817cf4d3f4f83e41f6299a7",
    "git_blob": "69396d165a8291e5db10940dbba5486dd5292f71",
    "created": true,
    "readback": false
  }
};
const pin = text => {
  const b = Buffer.from(text, "utf8");
  return {
    bytes: b.length,
    sha256: crypto.createHash("sha256").update(b).digest("hex"),
    git_blob: crypto.createHash("sha1").update(Buffer.from("blob " + b.length + "\0")).update(b).digest("hex")
  };
};
function verify(name, raw, expected) {
  const actual = pin(raw);
  for (const key of ["bytes", "sha256", "git_blob"])
    if (actual[key] !== expected[key]) throw Error(name + " " + key + " mismatch");
  return actual;
}
const [inputPath, codePath, reportPath, outputPath] = process.argv.slice(2);
if (!inputPath || !codePath || !reportPath)
  throw Error("Usage: node reproduce.mjs packed_inputs.json independent_review.js expected_report.json [fresh_output.json]");
const packedRaw = fs.readFileSync(inputPath, "utf8");
const code = fs.readFileSync(codePath, "utf8");
const expectedReport = fs.readFileSync(reportPath, "utf8");
verify("packed input", packedRaw, EXPECTED.input);
verify("code", code, EXPECTED.code);
verify("report", expectedReport, EXPECTED.report);
const unpack = () => {
  const packed = JSON.parse(packedRaw);
  const bodies = Object.fromEntries(Object.entries(packed.body_lines)
    .map(([name, ids]) => [name, ids.map(i => packed.lines[i]).join("\n")]));
  const input = {};
  for (const key of packed.decoded_keys) input[key] = key === "bodies" ? bodies : packed[key];
  verify("complete decoded input", JSON.stringify(input, null, 2) + "\n", packed.decoded_pin);
  return input;
};
const run = () => JSON.stringify(new Function("input", code)(unpack()), null, 2) + "\n";
const a = run(), b = run();
if (a !== b || a !== expectedReport) throw Error("Whole-report replay mismatch");
if (outputPath) fs.writeFileSync(outputPath, a, {encoding: "utf8", flag: "wx"});
const report = JSON.parse(a);
process.stdout.write(JSON.stringify({status: report.status, checks: report.checks,
  findings: report.findings_count, two_identical_replays: true, report: pin(a)}, null, 2) + "\n");
