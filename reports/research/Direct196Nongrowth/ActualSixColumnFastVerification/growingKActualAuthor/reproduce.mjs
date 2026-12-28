import { readFileSync, writeFileSync } from "node:fs";
const read = p => readFileSync(new URL(p, import.meta.url), "utf8");
const checker = read("./author/checker.js");
const input = JSON.parse(read("./author/complete_input.json"));
const report = new Function(checker)()(input);
const raw = JSON.stringify(report, null, 2) + "\n";
if (raw !== read("./author/report.json")) throw new Error("Report differs from saved author report");
writeFileSync(new URL("./author/reproduced_report.json", import.meta.url), raw);
process.stdout.write(JSON.stringify({ status: report.status, checks: report.checks, findings: report.findings }) + "\n");
