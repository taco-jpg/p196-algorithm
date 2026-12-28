"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 391898,
    "sha256": "fee9ba0e3b4c54b8772961052382c31ed772d7460a96f05299dfb2c55276dcd5",
    "git_blob": "2fd58b142b6e69ad56ccba4d44fe49395e29d226",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 59335,
    "sha256": "b9adff875dad6f866834e1b9e359969d7c26b70ace28c92996e408c793e34a67",
    "git_blob": "8e2766faad4bd114cf717e86609e49cc9f616576",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1056543,
    "sha256": "56b68961bb7838989c36cc63de33306e507d9cd40c5f9888038ec6b6ceb48214",
    "git_blob": "a3d90b3f71825136450912f236c68fcb8253712b",
    "created": true,
    "whole_readback": true
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function match(label,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const input=fs.readFileSync(process.argv[2]||"INPUTS.json","utf8");
const checker=fs.readFileSync(process.argv[3]||"CHECKER.js","utf8");
match("input",input,expected.input);match("checker",checker,expected.checker);
const review=new Function(checker+"\nreturn reviewSmall60Decomposition;")();
const report=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
match("report",report,expected.report);
const output=process.argv[4]||"REPORT.reproduced.json";
fs.writeFileSync(output,report,"utf8");
console.log(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",report:pin(report),output}));
