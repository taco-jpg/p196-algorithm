#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 106855,
    "sha256": "3ec1c71b1f84056744b68f209767a3694d1c6c91f836cbf0960b9cc022dbe20b",
    "git_blob": "5ba6f91c2fea58e43dc0e19e55974a096a0f0fd4",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 16676,
    "sha256": "f26428f4b16fc078fa452997f335eee720a48ef5254baf171a1db35fd0c052b2",
    "git_blob": "a79d2fa8684b39f8f1f76849f3e1a23eb101e18d",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 40234,
    "sha256": "fa339a664751a9f51509ea10f1226749ecd7f99bd1ec53be681e50fa659155ff",
    "git_blob": "74755ed7fd030a2e4f8a3df62316fde56a8e80ff",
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
const output=new Function("I",code+"\nreturn checkInactiveSevenFourHandoff(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
