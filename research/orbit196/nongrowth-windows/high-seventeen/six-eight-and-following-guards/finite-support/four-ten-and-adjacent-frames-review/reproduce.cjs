"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 282168,
    "sha256": "ea6bf942c49be826769c046e602c507fa22d2fc34a1c57c4a093e03a7321c8e9",
    "git_blob": "e6b0c4ede95e1991bf10958f5df90753c3e2fea1",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 55274,
    "sha256": "c2b360be493ac3f36f0059f103b6823597c237d64da3c4adacd20243cb208b6a",
    "git_blob": "8bb7fce30600397ce9cfac372873beb52b0c66c9",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1816275,
    "sha256": "93755f1f258630cca759282526e2f0e6f696406e242486d1f354ee48431ca8cb",
    "git_blob": "722a51e34722121adf30e5ceffd9f588c07da36f",
    "created": true,
    "whole_readback": true
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function match(label,raw,p){const q=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const input=fs.readFileSync(process.argv[2]||"INPUTS.json","utf8");
const checker=fs.readFileSync(process.argv[3]||"CHECKER.js","utf8");
match("input",input,expected.input);match("checker",checker,expected.checker);
const review=new Function(checker+"\nreturn review219Through222;")();
const report=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
match("report",report,expected.report);
const output=process.argv[4]||"REPORT.reproduced.json";
fs.writeFileSync(output,report,"utf8");
console.log(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",report:pin(report),output}));
