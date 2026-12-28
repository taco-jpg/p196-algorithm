// Unexecuted standalone reproduction of the new source construction and bounded comparison only.
const fs = require("fs");
const path = require("path");
const root = process.argv[2] || ".";
const read = p => fs.readFileSync(path.join(root,p),"utf8");
const {H,U} = new Function(read("tools/sharedHU.js")+";return{H,U};")();
const build = new Function("return "+read("build/builder.js"))();
const built = build(JSON.parse(read("build/input.json")),H);
if(built.source!==read("source/P196/Direct196Nongrowth/FourEarlierRankZeroExclusion.lean"))throw Error("source differs");
if(built.audit!==read("audit/ImportedAudit.lean"))throw Error("audit differs");
const check = new Function("return "+read("author/checker.js"))();
const report = check(JSON.parse(read("author/input.json")),H,U);
const raw = JSON.stringify(report,null,2)+"\\n";
if(raw!==read("author/report.json"))throw Error("report differs");
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks,findings:report.findings.length,native:0})+"\\n");
