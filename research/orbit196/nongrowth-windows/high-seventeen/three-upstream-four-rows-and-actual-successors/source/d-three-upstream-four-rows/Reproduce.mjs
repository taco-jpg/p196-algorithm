import { readFileSync } from "node:fs";
const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const buildInput = JSON.parse(read("BuildInput.json"));
const built = new Function("input", read("Build.js"))(buildInput);
if (built.source !== read("ThreeFiveSixFourteenFifteenOlder.lean")) throw Error("source mismatch");
if (built.audit !== read("ImportedAuditFull36.lean")) throw Error("audit mismatch");
const report = new Function("input", read("AuthorChecker.js"))(JSON.parse(read("AuthorInput.json")));
if (JSON.stringify(report) !== JSON.stringify(JSON.parse(read("AuthorReport.json")))) throw Error("report mismatch");
process.stdout.write(JSON.stringify({status: report.status, checks: report.check_count, findings: report.finding_count, native: 0}) + "\n");
