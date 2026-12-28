#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 2143522,
    "sha256": "297ea399d25d2816f0d9cd03ebd7173b09652bf5be2190a9e2e4268db9d2072c",
    "git_blob": "d0262f0c413bb8f64c1fe2c25698e9f4c391ba99",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 54295,
    "sha256": "b8d504f6a81f62a4ccd74b8988dabe404fc892637acc34f2f3908fed563fb2f6",
    "git_blob": "622912b051e9c1d17f490dca60e45ab1f96938cc",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 6438226,
    "sha256": "2d4263d533329e30d819b10b8da6145c9fbd108444d1eb6e146d6e5a52c205fa",
    "git_blob": "d3c1b0b0aec97fb19b0d2c30ee0096ff3433df99",
    "created": true,
    "whole_readback": false,
    "direct_whole_get": "NOT_ATTEMPTED_SIZE_LIMIT",
    "readback_plan": "Exact bounded UTF-8 parts and whole reassembly",
    "whole_readback_via_parts": true,
    "parts_manifest": "8c315f1fb1069a2b7c21819887c697411a79b4af"
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function check(id,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(id+" identity mismatch "+k);}
const root=process.argv[2]||".";
const inputRaw=fs.readFileSync(path.join(root,"INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(root,"CHECKER.js"),"utf8");
check("INPUTS",inputRaw,expected.input);check("CHECKER",code,expected.checker);
const output=new Function("I",code+"\nreturn reviewTwoThreeAttachment(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
