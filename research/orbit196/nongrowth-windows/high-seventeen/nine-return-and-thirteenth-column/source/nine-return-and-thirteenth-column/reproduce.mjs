import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const build=new Function(read("build_additive.js")+";return buildAdditivePhysicalEndpoint;")();
const jobs=["NinePoint","NinePhysical","NineActual","AfterNinePoint","GrowingPoint","ThirteenthPhysical","ThirteenthActual"];
for(const d of jobs){const input=JSON.parse(read(d+"/BUILD_INPUT.json"));const a=build(input),b=build(input);if(JSON.stringify(a)!==JSON.stringify(b))throw Error(d+" replay mismatch");for(const[k,n]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(a[k]!==read(d+"/"+n))throw Error(d+"/"+n+" mismatch");}
for(const[d,fn]of[["AuthorNine","reviewNineReturnConsumers"],["AuthorThirteenth","reviewHigh17Thirteenth"]]){const run=new Function(read(d+"/review.js")+";return "+fn+";")(),input=JSON.parse(read(d+"/INPUTS.json")),a=run(input),b=run(input);if(JSON.stringify(a)!==JSON.stringify(b)||JSON.stringify(a,null,2)+"\n"!==read(d+"/REPORT.json"))throw Error(d+" report mismatch");}
console.log(JSON.stringify({status:"SOURCE_REPRODUCED_NOT_LEAN_COMPILED",builds:jobs.length,author_reviews:2,native:0}));
