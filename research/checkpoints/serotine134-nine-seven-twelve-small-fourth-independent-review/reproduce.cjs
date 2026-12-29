"use strict";
const fs=require("node:fs"),path=require("node:path"),root=__dirname;
const A=JSON.parse(fs.readFileSync(path.join(root,"ARTIFACTS.json"),"utf8"));
const F=Object.fromEntries([...A.files.map(x=>x.path),"ARTIFACTS.json"].map(n=>[n,fs.readFileSync(path.join(root,n),"utf8")]));
const out=require("./run_returned_runner.cjs").runReturnedReview(F);
process.stdout.write(JSON.stringify(out,null,2)+"\n");
if(out.source_checks_failed||out.report_checks_failed||out.artifact_checks_failed)process.exitCode=1;
