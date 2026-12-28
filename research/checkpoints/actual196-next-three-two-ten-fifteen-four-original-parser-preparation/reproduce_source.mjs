#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkParserSource}=require("./check_source.cjs"),E=JSON.parse(fs.readFileSync(new URL("./AUTHOR_INPUTS.json",import.meta.url),"utf8")),T={};
await Promise.all(E.references.map(async r=>{if(r.local_file)T[r.id]=fs.readFileSync(new URL("./"+r.local_file,import.meta.url),"utf8");else{const x=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!x.ok)throw Error(r.id+" HTTP"+x.status);T[r.id]=await x.text();}}));
const out=checkParserSource(T,E,H);process.stdout.write(JSON.stringify(out,null,2)+"\n");if(out.failed)process.exitCode=1;
