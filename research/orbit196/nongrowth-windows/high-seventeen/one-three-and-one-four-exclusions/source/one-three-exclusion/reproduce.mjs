import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const builders={module:new Function(read("build_module.js")+";return buildActualPortModule;")(),additive:new Function(read("build_additive.js")+";return buildAdditivePhysicalEndpoint;")(),imports:new Function(read("build_imports.js")+";return buildAdditivePhysicalEndpointWithImports;")()};
const jobs=[["OlderFourFive","module"],["ForwardSixFifteen","module"],["PhysicalSixFifteen","imports"],["ActualSixFifteen","additive"]];
for(const[d,k]of jobs){const input=JSON.parse(read(d+"/BUILD_INPUT.json")),a=builders[k](input),b=builders[k](input);if(JSON.stringify(a)!==JSON.stringify(b))throw Error(d+" build disagreement");for(const[key,n]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(a[key]!==read(d+"/"+n))throw Error(d+"/"+n+" differs");}
const review=new Function(read("Author/review.js")+";return reviewHigh17OneThreeExclusion;")(),input=JSON.parse(read("Author/INPUTS.json")),a=review(input),b=review(input);if(JSON.stringify(a)!==JSON.stringify(b)||JSON.stringify(a,null,2)+"\n"!==read("Author/REPORT.json"))throw Error("whole author review differs");
console.log(JSON.stringify({status:"SOURCE_REPRODUCED_NOT_LEAN_COMPILED",builds:jobs.length,checks:a.checks,native:0}));
