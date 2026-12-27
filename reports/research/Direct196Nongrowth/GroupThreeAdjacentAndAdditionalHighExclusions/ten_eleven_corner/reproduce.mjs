import fs from "node:fs";import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8"),M=JSON.parse(read("REPRODUCTION.json"));
for(const f of M.files){const b=Buffer.from(read(f.path));if(b.length!==f.pin.bytes||crypto.createHash("sha256").update(b).digest("hex")!==f.pin.sha256||crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")!==f.pin.git_blob)throw Error("pin "+f.path);}
const build=new Function(read("build.js")+";return build;")(),built=build(JSON.parse(read("BUILD_INPUT.json")));
for(const[k,p]of Object.entries(M.build_outputs))if(built[k].raw!==read(p))throw Error("whole build "+k);
const review=new Function(read("review.js")+";return review;")(),r=JSON.stringify(review(JSON.parse(read("REVIEW_INPUT.json"))),null,2)+"\n";
if(r!==read("AUTHOR_REPORT.json"))throw Error("whole author report");
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_DATA_ONLY",checks:JSON.parse(r).checks,findings:JSON.parse(r).findings_count,native_stages:0})+"\n");
