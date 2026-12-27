import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){
 const raw=read(f.path),b=Buffer.from(raw,"utf8");
 const sha=crypto.createHash("sha256").update(b).digest("hex");
 const git=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
 if(b.length!==f.pin.bytes||sha!==f.pin.sha256||git!==f.pin.git_blob)throw Error("pin "+f.path);
}
const build=new Function(read("build.js")+";return build;")();
const built=build(JSON.parse(read("BUILD_INPUT.json")));
for(const [key,path] of Object.entries(manifest.build_outputs))if(built[key].raw!==read(path))throw Error("build output "+key);
const review=new Function(read("review.js")+";return review;")();
const report=JSON.stringify(review(JSON.parse(read("REVIEW_INPUT.json"))),null,2)+"\n";
if(report!==read("AUTHOR_REPORT.json"))throw Error("complete author report");
process.stdout.write(JSON.stringify({verdict:"PASS_SOURCE_ONLY",checks:JSON.parse(report).checks,findings:JSON.parse(report).findings_count,whole_outputs_and_report_exact:true,native_stages:0})+"\n");
