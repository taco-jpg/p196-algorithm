import { readFileSync } from "node:fs";
const input = JSON.parse(readFileSync("INDEPENDENT_INPUTS.json", "utf8"));
const code = readFileSync("independent_actual_review.js", "utf8");
const report = new Function("INPUT", code)(input);
const actual = JSON.stringify(report, null, 2) + "\n";
const expected = readFileSync("INDEPENDENT_REVIEW.json", "utf8");
if (actual !== expected) throw new Error("Whole independent report mismatch");
console.log(JSON.stringify({status: report.status, checks: report.checks_passed, findings: report.findings_count, whole_report_byte_exact: true}));
