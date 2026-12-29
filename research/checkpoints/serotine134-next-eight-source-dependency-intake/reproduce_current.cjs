"use strict";
const fs=require("fs"),path=require("path");
const M=JSON.parse(fs.readFileSync(path.join(__dirname,"current-review-binding/INPUT_REFERENCE_MAP.json"),"utf8"));
const B=Object.fromEntries(Object.entries(M).map(([k,p])=>[k,fs.readFileSync(path.join(__dirname,p),"utf8")]));
const {checkBinding}=require("./current-review-binding/check_binding.cjs");
const r=checkBinding(B);process.stdout.write(JSON.stringify(r,null,2)+"\n");if(r.failed)process.exitCode=1;
