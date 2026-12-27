import { readFileSync } from "node:fs";
const input = JSON.parse(readFileSync("AUTHOR_INPUTS.json", "utf8"));
const code = readFileSync("author_check.js", "utf8");
const report = new Function("INPUT", code)(input);
const actual = JSON.stringify(report, null, 2) + "\n";
if (actual !== readFileSync("AUTHOR_REPORT.json", "utf8")) throw new Error("Whole report mismatch");
console.log(JSON.stringify({status: report.status, checks: report.checks_passed, findings: report.findings_count, exact: true}));
