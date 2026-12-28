"use strict";
const fs=require("node:fs/promises"),path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const {reproduce}=await import(pathToFileURL(path.join(__dirname,"reproduce.mjs")).href);
 const result=await reproduce(name=>fs.readFile(path.join(__dirname,name),"utf8"));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
