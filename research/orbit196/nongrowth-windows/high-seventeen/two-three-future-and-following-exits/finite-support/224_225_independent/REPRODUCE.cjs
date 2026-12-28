#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 367061,
    "sha256": "223b2a51983cfec2ab76a09cb100cc4bef1c6f78c5867be3597a42509e4d86d8",
    "git_blob": "3b1eaa6a2cba3fb660b55842855d676a88871db6",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 58332,
    "sha256": "94737e69de1c89ef1fa5e24b32f434e9c3800b219dd0675241a3d97d662f2f31",
    "git_blob": "fa756da6ed7bb67eb26d955fa51a12a7b12df196",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1382525,
    "sha256": "47925c0e3d00325da9750d4db8135d45ea82342943a9d1e4488dbd5757821d60",
    "git_blob": "62323eac35efcc4f78ffe4daa2ab3d635cd8173d",
    "created": true,
    "whole_readback": true
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function check(id,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(id+" identity mismatch "+k);}
const root=process.argv[2]||".";
const inputRaw=fs.readFileSync(path.join(root,"INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(root,"CHECKER.js"),"utf8");
check("INPUTS",inputRaw,expected.input);check("CHECKER",code,expected.checker);
const output=new Function("I",code+"\nreturn reviewSuppliers224225(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
