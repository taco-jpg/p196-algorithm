import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const build=new Function(read("build.js")+";return buildActualPortModule;")();
const out=build(JSON.parse(read("BUILD_INPUT.json")));
for(const[k,p]of Object.entries({source:"Source.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json"}))if(out[k]!==read(p))throw Error("Build mismatch "+p);
const review=new Function(read("author_review.js")+";return reviewOneFiveTwoTenFuture;")();
if(review(JSON.parse(read("AUTHOR_INPUT.json")))!==read("AUTHOR_REPORT.json"))throw Error("Author mismatch");
process.stdout.write("PASS full21/27/15 source and author227. Native Lean not run here.\n");
