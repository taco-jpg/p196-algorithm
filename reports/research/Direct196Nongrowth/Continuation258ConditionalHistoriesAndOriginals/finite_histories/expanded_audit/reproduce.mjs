import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){const p=pin(read(f.path));if(p.bytes!==f.bytes||p.sha256!==f.sha256||p.git_blob!==f.git_blob)throw Error("File pin mismatch: "+f.path);}
const raw=read("BUILD_INPUTS.json");
const built=new Function(read("build_packet.js"))()(JSON.parse(raw),raw);
for(const [p,body] of Object.entries(built.files))if(read(p)!==body)throw Error("Whole reproduced file mismatch: "+p);
if(built.report.failed!==0||built.report.passed!==40)throw Error("Unexpected construction result");
process.stdout.write(JSON.stringify({status:"PASS",node:process.version,checks:40,packet:pin(built.packetRaw),files:Object.keys(built.files).length,whole_files_equal:true,native:0},null,2)+"\n");
