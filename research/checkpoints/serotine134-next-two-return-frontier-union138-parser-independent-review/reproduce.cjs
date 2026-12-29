"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=__dirname,artifacts=JSON.parse(fs.readFileSync(path.join(root,"ARTIFACTS.json"),"utf8"));
const F=Object.fromEntries([...artifacts.files.map(x=>x.path),"ARTIFACTS.json"].map(p=>[p,fs.readFileSync(path.join(root,p),"utf8")]));
const result=require("./run_returned_runner.cjs").runReturnedReview(F);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.source_checks_failed||result.report_checks_failed||result.artifact_checks_failed)process.exitCode=1;
