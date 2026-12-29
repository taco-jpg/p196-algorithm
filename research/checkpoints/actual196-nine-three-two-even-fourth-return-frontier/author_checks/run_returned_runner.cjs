"use strict";
const fs=require("node:fs"),path=require("node:path");
async function main(){
 const root=process.argv[2]||__dirname,manifest=JSON.parse(fs.readFileSync(path.join(root,"INPUTS.json"),"utf8"));
 const names=new Set(["INPUTS.json",...manifest.parts.map(x=>x.path),...manifest.programs.map(x=>x.path)]);
 const files=Object.fromEntries([...names].map(p=>[p,fs.readFileSync(path.join(root,p),"utf8")]));
 const {reproduce}=await import("./reproduce.mjs");const result=reproduce(files);
 process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
}
if(require.main===module)main().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
module.exports={main};
