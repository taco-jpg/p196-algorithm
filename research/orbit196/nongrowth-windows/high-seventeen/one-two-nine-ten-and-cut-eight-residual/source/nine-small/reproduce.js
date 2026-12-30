#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};};
const I=JSON.parse(read("AUTHOR_INPUT.json")),code=read("AUTHOR_CHECKER.js");
const report=JSON.stringify(new Function(code+";return check;")()(I),null,2)+"\n";
if(report!==read("AUTHOR_REPORT.json"))throw Error("Whole author report mismatch");
const input=JSON.parse(read("BUILD_INPUT.json"));
const built=new Function(read("BUILD.js")+";return build;")()(input);
for(const[k,v]of Object.entries(built)){
 const expected=I.outputs[k];
 if(!expected||v.raw!==expected.raw||JSON.stringify(v.pin)!==JSON.stringify(expected.pin))throw Error("Built output mismatch "+k);
}
const result={status:"PASS_SOURCE_ONLY_UNCOMPILED",report:pin(report),checks:JSON.parse(report).checks,findings:JSON.parse(report).findings,complete_built_outputs:Object.keys(built),native:0};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
