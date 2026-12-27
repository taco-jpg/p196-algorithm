import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const build=new Function(read("build.js")+"\nreturn buildActualPortModule;")();
const out=build(JSON.parse(read("BUILD_INPUTS.json")));
for(const [k,n] of Object.entries({source:"HighSeventeenZeroActualGuard.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json"}))if(out[k]!==read(n))throw Error("Whole source construction differs: "+n);
const review=new Function(read("review.js")+"\nreturn reviewHigh17Actual;")();
if(JSON.stringify(review(JSON.parse(read("REVIEW_INPUTS.json"))),null,2)+"\n"!==read("AUTHOR_REVIEW.json"))throw Error("Whole review differs");
process.stdout.write("Exact canonical7 source and author review reproduced. SOURCE_ONLY_UNCOMPILED.\n");
