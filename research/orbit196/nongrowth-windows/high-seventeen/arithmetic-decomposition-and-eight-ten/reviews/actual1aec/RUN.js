"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 1447445,
    "sha256": "05b1c4330bb4aa09f6dae626ba3c921c23a86ec4889691b23ad86c4e40d6cbcf",
    "git_blob": "b310693bbd029358f8e17546e98a4e3d4851d827",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 49742,
    "sha256": "4ca6c109125498848fc1f79ff9d63b8e4a76c088aac887f82878e53b4b6c8cdc",
    "git_blob": "58a4e01435e44f96379301e49666ee5e54bc331c",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 703891,
    "sha256": "b798d96acc212366587dc2270ea336bfbcfe6e748c95e98466d966c32a99304f",
    "git_blob": "546b3303bdd3f562cb6c9ddab1d41c8fcf663f54",
    "created": true,
    "whole_readback": true
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function match(label,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const input=fs.readFileSync(process.argv[2]||"INPUTS.json","utf8");
const checker=fs.readFileSync(process.argv[3]||"CHECKER.js","utf8");
match("input",input,expected.input);match("checker",checker,expected.checker);
const review=new Function(checker+"\nreturn reviewCutEightSixteenActual24;")();
const report=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
match("report",report,expected.report);
const output=process.argv[4]||"REPORT.reproduced.json";
fs.writeFileSync(output,report,"utf8");
console.log(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",report:pin(report),output}));
