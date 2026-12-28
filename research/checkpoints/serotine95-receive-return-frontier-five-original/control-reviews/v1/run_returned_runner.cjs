"use strict";
const fs=require("node:fs"),path=require("node:path"),{pathToFileURL}=require("node:url");
async function main(){
 const dir=__dirname,manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUTS_MANIFEST.json"),"utf8"));
 const names=["INPUTS_MANIFEST.json","CONTROL_REVIEW.json","CHECKS.json","BINDING_CHECKS.json","REPORT_CONTRACT_CHECKS.json",...Object.keys(manifest.programs),...manifest.parts.map(x=>x.path)];
 const files=Object.fromEntries([...new Set(names)].map(n=>[n,fs.readFileSync(path.join(dir,n),"utf8")]));
 const {reproduce}=await import(pathToFileURL(path.join(dir,"reproduce.mjs")).href);
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
}
main().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
