#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 2712807,
    "sha256": "bdc82302eefd612e54bd9bcce339312713de8ff835569440aed243fbbf74ead9",
    "git_blob": "f82a62bdff8a2ed03a58ce30bbb5c9e91c45d56c",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46691,
    "sha256": "65963a9a0546d42f8ecd76aeea4b238f9cd21f6e39abdae85677c3b99eaed6fc",
    "git_blob": "8e5dfc065549dd1bcea4a815a6ecf6a0742ceb1e",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 561047,
    "sha256": "0fa05d0f3d8913b7658c39ad6e5442d2611d1a22afdd5b7efe4354e61ec4ee88",
    "git_blob": "379574a3ed777b0a3dd7ae4520e44f4720252fcf",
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
const output=new Function("I",code+"\nreturn reviewFifteenHighEight(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
