import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const build=new Function(read("build_module.js")+";return buildActualPortModule;")(),input=JSON.parse(read("BUILD_INPUT.json")),a=build(input),b=build(input);if(JSON.stringify(a)!==JSON.stringify(b))throw Error("whole build disagreement");for(const[k,n]of[["source","Source.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(a[k]!==read(n))throw Error(n+" mismatch");
const review=new Function(read("Author/review.js")+";return reviewOneFourFourSmall;")(),ri=JSON.parse(read("Author/INPUTS.json")),ra=review(ri),rb=review(ri);if(JSON.stringify(ra)!==JSON.stringify(rb)||JSON.stringify(ra,null,2)+"\n"!==read("Author/REPORT.json"))throw Error("whole author disagreement");
console.log(JSON.stringify({status:"SOURCE_REPRODUCED_NOT_LEAN_COMPILED",checks:ra.checks,native:0}));
