"use strict";
const fs=require("node:fs/promises");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
(async()=>{
  const root=__dirname;
  const {reproduce}=await import(pathToFileURL(path.join(root,"reproduce.mjs")).href);
  const result=await reproduce(p=>fs.readFile(path.join(root,p),"utf8"));
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
})().catch(e=>{process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;});
