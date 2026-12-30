#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 2689070,
    "sha256": "e22517bb8fa72fc36efe46660206c4329db5af6b8ad1b1481d87799b4945bf78",
    "git_blob": "fe58bc3055f75da7262e054bd67e54ba84554a32",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 59765,
    "sha256": "2a7e38b364eb00e57a809d8b1fd4162c83fe2837e3067d7b41ab09f5a400486e",
    "git_blob": "8569f351af38d403d8724ef7d3ad44a45da7d36d",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1500665,
    "sha256": "ec27fb518cbfe17920c80a9ad001e111a4c86e10012d64b83aa6eea00abf8c3d",
    "git_blob": "d81c51eb1a17994f7babcae2f03778f6cbf59a66",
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
const output=new Function("I",code+"\nreturn reviewFollowingAttachments(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
