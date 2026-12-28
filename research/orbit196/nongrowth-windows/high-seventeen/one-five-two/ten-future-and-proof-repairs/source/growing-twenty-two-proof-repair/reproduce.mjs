import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const build=new Function(read("build.js")+"return buildActualPortModule;")();
const result=build(JSON.parse(read("BUILD_INPUT.json")));
for(const [key,path] of [["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(result[key]!==read(path))throw Error("whole build mismatch "+path);
const review=new Function(read("author_review.js")+"return reviewProofOrganization;")();
const report=review(JSON.parse(read("AUTHOR_INPUT.json")));
if(report!==read("AUTHOR_REPORT.json"))throw Error("whole author report mismatch");
process.stdout.write("PASS: exact source, audit, metadata and new39-check author report. Native compilation remains separate.\n");
