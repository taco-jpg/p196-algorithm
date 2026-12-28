"use strict";
const fs=require("node:fs"),path=require("node:path");
(async()=>{const here=__dirname;const names=["INPUTS.json","check_source.cjs","hash_runtime.cjs","interface_runtime.cjs","GAP_SUPPLIER_HANDOFF.json"];const files=Object.fromEntries(names.map(name=>[name,fs.readFileSync(path.join(here,name),"utf8")]));const {reproduce}=await import("./reproduce.mjs");const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;})().catch(err=>{process.stderr.write(String(err)+"\n");process.exitCode=1;});
