#!/usr/bin/env node
const fs=require("node:fs"),path=require("node:path");
const dir=__dirname,I=JSON.parse(fs.readFileSync(path.join(dir,"complete_inputs.json"),"utf8"));
const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)();
const run=new Function("return "+fs.readFileSync(path.join(dir,"author_checker.js"),"utf8"))();
const result=run(I,H,D),body=JSON.stringify(result,null,2)+"\n";
if(body!==fs.readFileSync(path.join(dir,"actual_results.json"),"utf8"))throw Error("Reproduction mismatch");
process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status})+"\n");
process.exitCode=result.failed?1:0;
