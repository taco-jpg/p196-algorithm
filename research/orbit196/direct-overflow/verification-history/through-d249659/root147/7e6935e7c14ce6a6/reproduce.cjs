"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const check=new Function(read("review.js")+";return reviewGrowingSixth;")();
const result=check(JSON.parse(read("inputs.json")),pin);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("checks.json"))))throw Error("Complete review result mismatch");
process.stdout.write(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed,native_actions:0})+"\n");
if(result.failed)process.exitCode=1;
