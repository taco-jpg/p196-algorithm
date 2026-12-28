#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkIncoming}=require("./check_source.cjs"),E=JSON.parse(fs.readFileSync(new URL("./INPUT_REFERENCES.json",import.meta.url),"utf8")),T={};
await Promise.all(E.references.map(async r=>{const response=await fetch(r.kind==="git-blob"?r.url:"https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error(r.id+" HTTP"+response.status);if(r.kind==="git-blob"){const body=await response.json();if(body.sha!==r.blob_sha||body.encoding!=="base64")throw Error(r.id+" blob identity");T[r.id]=Buffer.from(body.content,"base64").toString("utf8");}else T[r.id]=await response.text();}));
const result=checkIncoming(T,E,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
