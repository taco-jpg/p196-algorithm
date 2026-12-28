#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 1519537,
    "sha256": "2bf20128ff036f7edc6f636192b5ce63868cd54400d54386de649312610937f3",
    "git_blob": "dd1cbc85a9d618c178ecf98eb528de8b27f45e63",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46924,
    "sha256": "f118f75e8b6cf6a388ee1c8ac8c499ca890f72c5bc6c0cb5c8b994aa361ede8d",
    "git_blob": "286e021a71bae2f29cd19fcf1b6dbef9258a27ae",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 401186,
    "sha256": "10d3c5344256c6e5e5f1faf8a4de7e0ec7fac0e4338a191beb8f575eeec09e44",
    "git_blob": "e04a9326eb4505b3c95d3234969b0610ef6fc3cb",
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
const output=new Function("I",code+"\nreturn reviewActualEightTen(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
