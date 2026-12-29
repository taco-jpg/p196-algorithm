"use strict";
const fs=require("fs"),path=require("path"),{check}=require("./check_source.cjs");
if(!process.argv[2])throw Error("Usage: node reproduce.cjs <complete-ordinary-input-directory>");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUT_REFERENCES.json"),"utf8")),cfg=JSON.parse(fs.readFileSync(path.join(__dirname,"REVIEW_CONFIG.json"),"utf8")),F={},R={};
for(const r of refs)(r.group==="F"?F:R)[r.key]=fs.readFileSync(path.join(process.argv[2],r.slot+".txt"),"utf8");
const result=check({...cfg,F,R});process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
