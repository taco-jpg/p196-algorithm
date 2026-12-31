"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const check=new Function(read("author_checker.js")+";return checkRemainingCandidate;")();
const actual=check(JSON.parse(read("author_inputs.json")),pin),frozen=JSON.parse(read("author_result.json"));
if(JSON.stringify(actual)!==JSON.stringify(frozen))throw Error("Complete author result differs");
process.stdout.write(JSON.stringify({status:actual.status,passed:actual.passed,failed:actual.failed,native_actions:0})+"\n");
if(actual.failed)process.exitCode=1;
