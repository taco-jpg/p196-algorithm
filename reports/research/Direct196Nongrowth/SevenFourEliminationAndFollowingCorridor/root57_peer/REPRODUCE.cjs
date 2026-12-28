#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 291460,
    "sha256": "8a18a6684e404d23b1e25709b88625a8737dbd5ffdb03ae57bb96d492d715346",
    "git_blob": "c0e022cd3007d1e56ba8b5bd042f93e4c62cdeac",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 50882,
    "sha256": "3ce3e4659223e4ea2f44aa1dcf51c058b1c6af5c40d110ae2eda9b55f5f076c2",
    "git_blob": "6842a32adf8e432b6021b9af90bc360b5c84c8b9",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 332469,
    "sha256": "5011de7b439f669fdf9cf29e1037ceec8fc0acb6284a2cca418739105b5586e2",
    "git_blob": "1f321e4b4cd83ed11c83c49007bb3914663fcb1b",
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
const output=new Function("I",code+"\nreturn reviewSevenFourInverse(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
