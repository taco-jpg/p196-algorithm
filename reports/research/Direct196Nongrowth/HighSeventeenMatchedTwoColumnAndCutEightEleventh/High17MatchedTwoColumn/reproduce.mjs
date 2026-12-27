import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const build=new Function(read("build_source.js")+";return buildActualPortModule;")();
const out=build(JSON.parse(read("BUILD_INPUTS.json")));
for(const [key,path]of [["source","HighSeventeenDoubleZeroMatchedFollowing.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"]])if(out[key]!==read(path))throw Error("whole build mismatch "+path);
const review=new Function(read("author_review.js")+";return reviewHigh17MatchedTwoColumn;")();
if(JSON.stringify(review(JSON.parse(read("AUTHOR_INPUTS.json"))),null,2)+"\n"!==read("AUTHOR_REVIEW.json"))throw Error("whole review mismatch");
process.stdout.write("PASS_SOURCE_ONLY_UNCOMPILED: full30 source, audit, metadata and author report match. No Lean compiler invocation.\n");
