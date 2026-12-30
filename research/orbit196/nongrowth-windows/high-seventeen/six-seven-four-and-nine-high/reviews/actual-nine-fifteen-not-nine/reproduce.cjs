#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 1573159,
    "sha256": "1c04a1a033f2f5ce65f7c38b658d3f7dd5c40726b3609a434ab2a48fe402d429",
    "git_blob": "6b5c44842431ce25633d82fc03c326bd096a87b1",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46240,
    "sha256": "a37cdb3d81931619b554aed7dde7e79bac9ef6c5bd109ac1a8c34732a189e983",
    "git_blob": "c964176824ca21b02d8db44a1960520a0d19729d",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 4155588,
    "sha256": "d3a7c42de5ec14a094d33cca7941d1664a2138e6d3ae17dda2d1b3bfc4bfe364",
    "git_blob": "c26bf96ca5cc78d7d4b665e2bd45ed7d130c7270",
    "created": true,
    "whole_readback": true,
    "whole_readback_method": "exact ordered concatenation of individually whole-read-back parts",
    "direct_whole_get": false
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function check(id,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(id+" identity mismatch "+k);}
const root=process.argv[2]||".";
const inputRaw=fs.readFileSync(path.join(root,"INPUTS.json"),"utf8");
const code=fs.readFileSync(path.join(root,"CHECKER.js"),"utf8");
check("INPUTS",inputRaw,expected.input);check("CHECKER",code,expected.checker);
const output=new Function("I",code+"\nreturn reviewActualFifteenNine(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
