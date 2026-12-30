#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const expected={
  "input": {
    "bytes": 276582,
    "sha256": "b566d26e1dfa9611524906c369ecd5c2bab51e95191035ed3ae95285ae5333b0",
    "git_blob": "5d35d4c9ecf6cc83717bf57fcd522c32dd5b053e",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 35387,
    "sha256": "6412efbe3aed11f4c5a96284c899ba265635bc3aa0d447267a4b4c0eeb4c0647",
    "git_blob": "f92fb597ffdb5fbe17f79f551b55a0b451caf81b",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1269965,
    "sha256": "0e3e5da80356fe5b2913341f013f9d68fa457ced3d4603bc0cebfd570c3b27b4",
    "git_blob": "1928267bc930e4e6f51b382abfb3ad7864be920a",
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
const output=new Function("I",code+"\nreturn reviewFifteenNine38(I);")(JSON.parse(inputRaw));
const raw=JSON.stringify(output,null,2)+"\n";
check("REPORT",raw,expected.report);
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),raw);
process.stdout.write(JSON.stringify({status:output.status,metrics:output.metrics,report:pin(raw)})+"\n");
