import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const original=read("history/OriginalSourcePacket.json"),program=read("build_r1.js"),self=read("reproduce_r1.mjs"),fn=eval("("+program+")");
const out=fn(original,program,self),again=fn(original,program,self);
if(out.packet_raw!==again.packet_raw||out.packet_raw!==read("SOURCE_PACKET.json"))throw Error("whole R1 packet differs");
for(const e of out.packet.files){const raw=read(e.path),p=pin(raw);if(raw!==e.content||p.bytes!==e.bytes||p.sha256!==e.sha256||p.git_blob!==e.git_blob)throw Error(e.path);}
const result={schema:"p196-actualG-scope-r1-reproduction-v1",status:"PASS_EXACT_WHOLE_PACKET",packet:pin(out.packet_raw),original:pin(original),program:pin(program),reproducer:pin(self),author_report:pin(out.files["AUTHOR_DELTA_CHECKS.json"]),checks:out.report.check_count,findings:out.report.finding_count,files:out.packet.files.length,node:process.version,native:0,provider_originals:0,refs:0};
const raw=JSON.stringify(result,null,2)+"\n";fs.writeFileSync(path.join(root,"REPRODUCTION_RESULT.json"),raw);console.log(JSON.stringify({result:pin(raw),packet:pin(out.packet_raw),checks:result.checks,findings:result.findings}));
