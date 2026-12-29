"use strict";
const fs=require("node:fs");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
(async()=>{
 const dir=process.argv[2]||__dirname;
 const manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8"));
 const names=new Set(["INPUTS.json",...manifest.parts.map(x=>x.path),...manifest.programs.map(x=>x.path)]);
 const files=Object.fromEntries([...names].map(n=>[n,fs.readFileSync(path.join(dir,n),"utf8")]));
 const {reproduce}=await import(pathToFileURL(path.join(dir,"reproduce.mjs")).href);
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
