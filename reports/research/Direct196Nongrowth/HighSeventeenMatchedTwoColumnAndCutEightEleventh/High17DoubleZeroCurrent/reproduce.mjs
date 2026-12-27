import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const specs=[
 ["Generic/build_source.js","buildHigh17DoubleZero","Generic/BUILD_INPUTS.json","Generic/HighSeventeenZeroForwardGuard.lean.txt","Generic/ImportedAudit.lean.txt","Generic/ENDPOINTS.json"],
 ["Actual/build_source.js","buildHigh17DoubleZeroActual","Actual/BUILD_INPUTS.json","Actual/HighSeventeenZeroActualGuard.lean.txt","Actual/ImportedAudit.lean.txt","Actual/ENDPOINTS.json"]
];
for(const [code,name,input,source,audit,metadata]of specs){
 const build=new Function(read(code)+";return "+name+";")();
 const out=build(JSON.parse(read(input)));
 for(const [key,path]of [["source",source],["audit",audit],["metadata",metadata]])if(out[key]!==read(path))throw Error("whole output mismatch: "+path);
}
const review=new Function(read("author_review.js")+";return reviewHigh17DoubleZero;")();
const report=JSON.stringify(review(JSON.parse(read("AUTHOR_INPUTS.json"))),null,2)+"\n";
if(report!==read("AUTHOR_REVIEW.json"))throw Error("whole author report mismatch");
process.stdout.write("PASS_SOURCE_ONLY_UNCOMPILED: both complete source constructions and the author report match exactly. Lean compiler not invoked.\n");
