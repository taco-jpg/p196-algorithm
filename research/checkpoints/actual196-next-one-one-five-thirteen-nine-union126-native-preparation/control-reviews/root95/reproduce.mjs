#!/usr/bin/env node
import fs from "node:fs";import{createRequire}from"node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkCurrentTask42Runtime}=require("./check_control.cjs");
const evidence=JSON.parse(fs.readFileSync(new URL("./ACTUAL_GIT_EVIDENCE.json",import.meta.url),"utf8"));
const texts={};await Promise.all(evidence.references.map(async r=>{const response=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!response.ok)throw Error(r.id+" HTTP"+response.status);texts[r.id]=await response.text();}));
const result=checkCurrentTask42Runtime(texts,evidence,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
