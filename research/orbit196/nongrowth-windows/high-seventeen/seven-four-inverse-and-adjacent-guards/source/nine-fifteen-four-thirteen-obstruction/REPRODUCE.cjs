"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=process.argv[2]||__dirname,read=f=>fs.readFileSync(path.join(root,f),"utf8"),manifest=JSON.parse(read("REPRODUCTION.json"));
function pin(s){const b=Buffer.from(s);return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
for(const f of manifest.files){const p=pin(read(f.path));for(const k of["bytes","sha256","git_blob"])if(p[k]!==f[k])throw Error(f.path+" "+k);}
const build=new Function(read("BUILDER.js")+";return buildFourThirteen;")(),input=JSON.parse(read("BUILD_INPUT.json"));
const a=build(input),b=build(input);if(JSON.stringify(a)!==JSON.stringify(b))throw Error("build mismatch");
for(const[k,file]of Object.entries(manifest.buildOutputs))if(a[k]!==read(file))throw Error("output mismatch "+k);
const check=new Function(read("CHECKER.js")+";return checkFourThirteen;")(),author=read("AUTHOR_INPUT.json");
const r=JSON.stringify(check(JSON.parse(author)),null,2)+"\n",s=JSON.stringify(check(JSON.parse(author)),null,2)+"\n";
if(r!==s||r!==read("REPORT.json"))throw Error("report mismatch");
process.stdout.write(r);
