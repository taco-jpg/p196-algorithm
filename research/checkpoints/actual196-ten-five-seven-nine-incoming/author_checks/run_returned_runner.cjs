"use strict";
const fs=require("node:fs"),path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
  const names=["INPUTS.json","check_source.cjs","hash_runtime.cjs","interface_runtime.cjs","reproduce.mjs","run_returned_runner.cjs"];
  const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(__dirname,n),"utf8")]));
  const runner=await import(pathToFileURL(path.join(__dirname,"reproduce.mjs")).href);
  const result=runner.reproduce(files);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  process.exitCode=result.failed?1:0;
})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
