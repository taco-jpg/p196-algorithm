"use strict";
const fs=require("node:fs/promises"),path=require("node:path");
(async()=>{const root=__dirname;const {reproduce}=await import("./reproduce.mjs");
 const result=await reproduce(p=>fs.readFile(path.join(root,p),"utf8"));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
})().catch(e=>{process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;});
