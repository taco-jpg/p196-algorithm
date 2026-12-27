import fs from "node:fs";
const [buildInputPath,reviewInputPath,buildCodePath,reviewCodePath,outDir]=process.argv.slice(2);
if(!outDir)throw Error("usage: node reproduce.mjs BUILD_INPUTS.json REVIEW_INPUTS.json build.js review.js OUTPUT_DIRECTORY");
const bi=JSON.parse(fs.readFileSync(buildInputPath,"utf8")),ri=JSON.parse(fs.readFileSync(reviewInputPath,"utf8"));
const build=new Function(fs.readFileSync(buildCodePath,"utf8")+";return buildActualPortModule;")();
const review=new Function(fs.readFileSync(reviewCodePath,"utf8")+";return reviewHigh17Profiles;")();
const out=build(bi);if(out.source!==ri.source||out.audit!==ri.audit)throw Error("frozen source mismatch");
const report=review(ri);fs.mkdirSync(outDir,{recursive:true});
for(const [name,body]of [["SOURCE.lean.txt",out.source],["AUDIT.lean.txt",out.audit],["ENDPOINTS.json",out.metadata],["AUTHOR_REVIEW.json",JSON.stringify(report,null,2)+"\n"]])fs.writeFileSync(outDir+"/"+name,body);
