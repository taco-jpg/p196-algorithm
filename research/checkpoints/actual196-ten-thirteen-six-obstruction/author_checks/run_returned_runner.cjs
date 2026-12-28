"use strict";
const fs=require("node:fs"),path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
  const dir=__dirname,manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8")),files={};
  for(const name of ["INPUTS.json","check_source.cjs","hash_runtime.cjs",...manifest.parts.map(p=>p.path)])files[name]=fs.readFileSync(path.join(dir,name),"utf8");
  const {reproduce}=await import(pathToFileURL(path.join(dir,"reproduce.mjs")).href);
  const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
})().catch(error=>{process.stderr.write(String(error.stack||error)+"\n");process.exitCode=1;});
