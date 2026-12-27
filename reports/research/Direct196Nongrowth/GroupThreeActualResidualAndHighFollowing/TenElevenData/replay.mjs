import fs from "node:fs";import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8"),M=JSON.parse(read("REPRODUCTION.json"));
for(const f of M.files){const b=Buffer.from(read(f.path));if(b.length!==f.pin.bytes||crypto.createHash("sha256").update(b).digest("hex")!==f.pin.sha256||crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")!==f.pin.git_blob)throw Error("pin "+f.path);}
const fn=new Function(read("extend.js")+";return extend;")();
const result=JSON.stringify(fn(JSON.parse(read("INPUT.json"))))+"\n";
if(result!==read("RESULT.json"))throw Error("whole result");
process.stdout.write("PASS: exact bounded column8 DATA reproduction; no Lean/native claim.\n");
