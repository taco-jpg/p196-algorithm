"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=process.argv[2]||__dirname,read=f=>fs.readFileSync(path.join(root,f),"utf8"),m=JSON.parse(read("REPRODUCTION.json"));
function pin(s){const b=Buffer.from(s);return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
for(const f of m.files){const p=pin(read(f.path));for(const k of["git_blob","bytes","sha256"])if(p[k]!==f[k])throw Error(f.path+" "+k);}
const review=new Function(read("CHECKER.js")+";return review;")(),input=read("INPUT.json");
const a=JSON.stringify(review(JSON.parse(input)),null,2)+"\n",b=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
if(a!==b||a!==read("REPORT.json"))throw Error("whole report mismatch");
process.stdout.write(a);
