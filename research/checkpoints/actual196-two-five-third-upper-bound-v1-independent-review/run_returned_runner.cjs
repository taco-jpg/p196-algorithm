"use strict";
const fs=require("node:fs");
const path=require("node:path");
async function main(){
 const root=process.argv[2]||__dirname;
 const manifest=JSON.parse(fs.readFileSync(path.join(root,"INPUTS.json"),"utf8"));
 const names=new Set(["INPUTS.json","COMBINED_REVIEW.json","REVIEW_CONFIG.json","hash_runtime.cjs","interface_runtime.cjs","check_source.cjs","check_report.cjs",...manifest.parts.map(x=>x.path),...manifest.programs.map(x=>x.path)]);
 const files=Object.fromEntries([...names].map(n=>[n,fs.readFileSync(path.join(root,n),"utf8")]));
 const {reproduce}=await import("./reproduce.mjs");
 const result=reproduce(files);
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.failed)process.exitCode=1;
}
if(require.main===module)main().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
module.exports={main};
