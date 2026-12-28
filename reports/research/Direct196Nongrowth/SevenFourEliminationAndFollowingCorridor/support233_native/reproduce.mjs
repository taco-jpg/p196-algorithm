import fs from "node:fs";
import crypto from "node:crypto";
const manifest=JSON.parse(fs.readFileSync(new URL("REPRODUCTION.json",import.meta.url),"utf8"));
const pin=t=>({bytes:Buffer.byteLength(t),sha256:crypto.createHash("sha256").update(t).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+Buffer.byteLength(t)+"\0").update(t).digest("hex")});
for(const f of manifest.files){const t=fs.readFileSync(new URL(f.path,import.meta.url),"utf8"),p=pin(t);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==f[k])throw Error("identity "+f.path+" "+k);}
const code=fs.readFileSync(new URL("BUILD.js",import.meta.url),"utf8"),input=fs.readFileSync(new URL("INPUT.json",import.meta.url),"utf8");
const a=new Function(code+"return run;")()(input),b=new Function(code+"return run;")()(input);
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("repeat");
for(const[k,v]of Object.entries(a)){const target=k==="handoff"?"HANDOFF.json":"DATA_REPORT.json";if(v!==fs.readFileSync(new URL(target,import.meta.url),"utf8"))throw Error("whole "+target);}
console.log("PASS inactive233 metadata33; source/audit unchanged; native0");
