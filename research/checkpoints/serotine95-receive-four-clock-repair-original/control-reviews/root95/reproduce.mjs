#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkFourReceiver}=require("./check_source.cjs"),E=JSON.parse(fs.readFileSync(new URL("./INPUT_REFERENCES.json",import.meta.url),"utf8")),T={};
await Promise.all(E.references.map(async r=>{const response=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error(r.id+" HTTP"+response.status);T[r.id]=await response.text();}));
const result=checkFourReceiver(T,E,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
