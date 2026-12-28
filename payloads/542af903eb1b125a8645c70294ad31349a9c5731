#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 2551420,
    "sha256": "09fe68dbd6c54cdf0c35413dcfe798218d3cc87dadc0b891ce4e21b76276d4f0",
    "git_blob": "388498c9f7e689d4ad995022990eec214a2e117e",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 50928,
    "sha256": "e9b141fcc7f6bd57e8847a0d828e6fb30b9f889e97e33d9bf1b0db855511befd",
    "git_blob": "5e3b924b4ab98fb2556d6c258f02dc6a6f5e01ee",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1743978,
    "sha256": "b4ad766092b5dfa222ed2c039ef319f72e63f3f04d044feb6bf24ba57efbec6c",
    "git_blob": "8bf20d0a981837a907bb9715053d6f15f9ec5ccd",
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
const output=new Function("I",code+"\nreturn reviewFifteenFourThirteen(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
