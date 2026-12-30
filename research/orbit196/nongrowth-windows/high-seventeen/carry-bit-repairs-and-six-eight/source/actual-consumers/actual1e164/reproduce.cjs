#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=process.argv[2]||".",read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};};
const match=(s,p)=>{const q=pin(s);for(const k of["git_blob","bytes","sha256"])if(q[k]!==p[k])throw Error("Pin mismatch "+k);};
const index=JSON.parse(read("INDEX.json"));
for(const f of index.files)match(read(f.path),f);
const m=JSON.parse(read("AUTHOR_INPUT_MANIFEST.json"));
const raw=m.parts.slice().sort((a,b)=>a.index-b.index).map(x=>{const s=read(x.path);match(s,x);return s;}).join("");
match(raw,m.whole);const A=JSON.parse(raw),C=read("AUTHOR_CHECKER.js");
const r=JSON.stringify(new Function(C+";return check;")()(A),null,2)+"\n";
if(r!==read("AUTHOR_REPORT.json"))throw Error("Whole author report mismatch");
const O=new Function(read("BUILD.js")+";return build;")()(JSON.parse(read("BUILD_INPUT.json")));
for(const[k,v]of Object.entries(O)){
 if(v.raw!==A.outputs[k].raw||JSON.stringify(v.pin)!==JSON.stringify(A.outputs[k].pin))throw Error("Generated output mismatch "+k);
 const f=index.outputs[k];if(read(f)!==v.raw)throw Error("Physical output mismatch "+k);
}
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_ONLY_UNCOMPILED",report:pin(r),checks:JSON.parse(r).checks,findings:JSON.parse(r).findings,whole_files:index.files.length,input_parts:m.parts.length,native:0},null,2)+"\n");
