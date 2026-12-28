#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 131003,
    "sha256": "aa3d8eb1ecd61fba4e0d31d91b5858521faf75bdf6b458c8ea21d7912f4bd96b",
    "git_blob": "df7b0d35e7265a4bd62ac15bdcf8fd44ae8370a1",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 17492,
    "sha256": "55efd20a50852f5669dcec36b57c3361f57f4d1398a4d385584ef36bb30760b2",
    "git_blob": "bf3c7b16f0521339a295ed03a8f2a8fbd48d9195",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 46490,
    "sha256": "630205ab60bf2ca93263f3800f4e89e7ab42cd664a3ef9287a80466d6d0a54d9",
    "git_blob": "6b6d3216cabe37df020f046c512c505cc7d664f8",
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
const output=new Function("I",code+"\nreturn checkInactiveFourteenHighPortsHandoff(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
