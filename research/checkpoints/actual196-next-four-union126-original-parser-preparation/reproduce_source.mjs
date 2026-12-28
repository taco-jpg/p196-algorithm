#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkParserPreparation}=require("./check_source.cjs");
const refs=JSON.parse(fs.readFileSync(new URL("./INPUT_REFERENCES.json",import.meta.url),"utf8")),texts={};
await Promise.all(refs.map(async r=>{const response=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error(r.id+" HTTP"+response.status);const body=await response.text(),pin=H(body);if(pin.bytes!==r.bytes||pin.sha256!==r.sha256||pin.git_blob!==r.git_blob)throw Error(r.id+" complete input pin");texts[r.id]=body;}));
const result=checkParserPreparation(texts,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
