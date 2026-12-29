"use strict";
const fs=require("fs"),path=require("path"),cp=require("child_process");
const {H}=require("./hash_runtime.cjs"),{run}=require("./check_source.cjs");
const root=__dirname,input=JSON.parse(fs.readFileSync(path.join(root,"INPUTS.json"),"utf8"));
for(const r of input.refs){const body=cp.execFileSync("git",["show",r.origin.commit+":"+r.origin.path],{encoding:"utf8",maxBuffer:16*1024*1024});if(body!==r.text||JSON.stringify(H(body))!==JSON.stringify(r.pin))throw Error("origin mismatch "+r.id);}
const result=run(input),expected=JSON.parse(fs.readFileSync(path.join(root,"CHECKS.json"),"utf8"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("review mismatch");
process.stdout.write(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed})+"\n");
if(result.failed)process.exitCode=1;
