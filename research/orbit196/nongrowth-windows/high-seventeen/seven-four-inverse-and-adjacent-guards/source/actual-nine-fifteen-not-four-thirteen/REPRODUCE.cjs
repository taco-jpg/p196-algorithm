"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const root=process.argv[2]||__dirname,read=f=>fs.readFileSync(path.join(root,f),"utf8"),manifest=JSON.parse(read("REPRODUCTION.json"));
function pin(s){const b=Buffer.from(s);return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function verify(raw,expected){const p=pin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==expected[k])throw Error("identity mismatch "+k);}
for(const f of manifest.files)verify(read(f.path),f);
const parts=JSON.parse(read("INPUT_PARTS.json")),raw=parts.parts.map(p=>read(p.path||("input-parts/INPUT."+String(p.index).padStart(2,"0")+".txt"))).join("");verify(raw,parts.whole);
const input=JSON.parse(raw),build=new Function(read("BUILDER.js")+";return build;")(),a=build(input),b=build(JSON.parse(raw));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error("whole build mismatch");
for(const[k,file]of Object.entries(manifest.buildOutputs))if(a[k].raw!==read(file))throw Error("build output "+k);
const ai=JSON.parse(read("AUTHOR_INPUT.json")),A={build_input:input,outputs:Object.fromEntries(Object.entries(ai.outputs).map(([k,p])=>[k,{raw:read(manifest.buildOutputs[k]),pin:p}])),double:ai.double};
verify(JSON.stringify(A),ai.assembledInput);
const check=new Function(read("CHECKER.js")+";return check;")(),r=JSON.stringify(check(A),null,2)+"\n",s=JSON.stringify(check(JSON.parse(JSON.stringify(A))),null,2)+"\n";
if(r!==s||r!==read("REPORT.json"))throw Error("whole report mismatch");
process.stdout.write(r);
