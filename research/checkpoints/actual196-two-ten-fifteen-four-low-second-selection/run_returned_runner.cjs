"use strict";
const fs=require("node:fs"),path=require("node:path");
const {pathToFileURL}=require("node:url");
(async()=>{const names=["AUTHOR_INPUTS.json","API_BINDINGS.json","check_source.js","hash_runtime.js"];const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(__dirname,n),"utf8")]));const {reproduce}=await import(pathToFileURL(path.join(__dirname,"reproduce.mjs")).href);const r=reproduce(files);process.stdout.write(JSON.stringify(r,null,2)+"\n");if(r.failed)process.exitCode=1;})();
