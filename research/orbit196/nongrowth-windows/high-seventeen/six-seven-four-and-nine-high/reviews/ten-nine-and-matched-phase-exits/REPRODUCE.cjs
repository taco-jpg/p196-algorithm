"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=process.argv[2]||__dirname;
const expected=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
for(const f of expected.files){const raw=fs.readFileSync(path.join(root,f.path),"utf8"),p=pin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==f[k])throw Error("file identity mismatch: "+f.path+" "+k);}
const code=fs.readFileSync(path.join(root,"CHECKER.js"),"utf8"),input=fs.readFileSync(path.join(root,"INPUTS.json"),"utf8");
const a=JSON.stringify(new Function(code+";return review226227;")()(JSON.parse(input)),null,2)+"\n";
const b=JSON.stringify(new Function(code+";return review226227;")()(JSON.parse(input)),null,2)+"\n";
const old=fs.readFileSync(path.join(root,"REPORT.json"),"utf8");
if(a!==b||a!==old)throw Error("complete report reproduction mismatch");
process.stdout.write(a);
