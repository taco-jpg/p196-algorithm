#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 281303,
    "sha256": "3080e919d949ab8f1065c579d71bda52dab3ec674cd51c0b9217a62dffd5faf0",
    "git_blob": "a00b5ecf0e826341c4c24e14b6f109a36ba4529a",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 40620,
    "sha256": "228a6aa83a0977f8cbd70bc9bd86bfbf947c12f7e3253b6afb6a9b2cf0e6dd6b",
    "git_blob": "bb832e89e89670cdde4a47d4f3154ce17ce5dfa6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 472377,
    "sha256": "e12863b04365a3b12754f7192ccb5c04f1c0eaebfcc3e4a89e248000dce43d39",
    "git_blob": "0c807fab768c7b36ec0525db1510987d08cf5ada",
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
const output=new Function("I",code+"\nreturn reviewTwoThreeTenSmall(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
