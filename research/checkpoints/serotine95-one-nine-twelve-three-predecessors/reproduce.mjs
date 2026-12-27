import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const I=JSON.parse(read("INPUTS.json"));
if(I.source!==read("OneNineTwelveThreePredecessorProfile.lean.txt")||I.audit!==read("ImportedAudit.lean.txt"))throw Error("Source/audit differs");
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const R=new Function(read("verify_source.js")+";return verifyHistorySource;")()(I,L);
if(JSON.stringify(R)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Result differs");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed}));
if(R.checks_failed)process.exitCode=1;
