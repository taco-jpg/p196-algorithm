"use strict";
const fs=require("node:fs"),path=require("node:path");
(async()=>{const dir=process.argv[2]||__dirname,names=["INPUTS.json","check_source.cjs","hash_runtime.cjs","interface_runtime.cjs","reproduce.mjs","CHECKS.json"],files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(dir,n),"utf8")]));const mod=await import(path.join(dir,"reproduce.mjs"));const out=mod.reproduce(files);process.stdout.write(JSON.stringify(out,null,2)+"\n");if(out.checks_failed)process.exitCode=1;})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
