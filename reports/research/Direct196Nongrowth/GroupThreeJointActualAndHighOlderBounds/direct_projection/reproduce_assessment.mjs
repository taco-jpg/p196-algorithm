import fs from "node:fs";import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8"),M=JSON.parse(read("ASSESSMENT_REPRODUCTION.json"));
for(const f of M.files){const b=Buffer.from(read(f.path));if(b.length!==f.pin.bytes||crypto.createHash("sha256").update(b).digest("hex")!==f.pin.sha256||crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")!==f.pin.git_blob)throw Error("pin "+f.path);}
const fn=new Function(read("assess_remaining.js")+";return assess;")(),r=JSON.stringify(fn(JSON.parse(read("ASSESSMENT_INPUT.json")),JSON.parse(read("COLUMN8_DATA.json"))),null,2)+"\n";
if(r!==read("ASSESSMENT.json"))throw Error("whole assessment");
process.stdout.write("PASS_FIXED_DATA_PROJECTION_ONLY\n");
