"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./hash_runtime.cjs"),{reviewM185}=require("./check_current.cjs");
const input=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUTS.json"),"utf8"));
const result=reviewM185(input,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
