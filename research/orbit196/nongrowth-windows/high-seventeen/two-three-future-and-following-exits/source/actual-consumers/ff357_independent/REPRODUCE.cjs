#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 1298796,
    "sha256": "17c6bc87a20d9c5b94187ec8ef7f183d1dc1eff922525669f4e9950d4afd35cd",
    "git_blob": "38320722b6b0861482d879af984a62adfcf8e727",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 36507,
    "sha256": "f0eec1231dc096665a86990cfd1dbf7669342ae3c4204eb72281f0d6174f6415",
    "git_blob": "39ebb939e5a6cd5ce6fae51a5d8c15b8897bf3e9",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 452433,
    "sha256": "4bb51daf887396763aa322a3b9aa97a4017678cf8d7b9f17993f73ddc4cbbb83",
    "git_blob": "e66073e95ea1af9d9a9354ef0bac39ba0385e337",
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
const output=new Function("I",code+"\nreturn reviewActualFollowingNine(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
