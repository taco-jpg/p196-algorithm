"use strict";
const fs=require("node:fs/promises"),path=require("node:path");
(async()=>{
 const {reproduce}=await import("./reproduce.mjs");
 const result=await reproduce(name=>fs.readFile(path.join(__dirname,name),"utf8"));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.source_checks_failed||result.contract_checks_failed)process.exitCode=1;
})().catch(error=>{process.stderr.write(String(error)+"\n");process.exitCode=1;});
