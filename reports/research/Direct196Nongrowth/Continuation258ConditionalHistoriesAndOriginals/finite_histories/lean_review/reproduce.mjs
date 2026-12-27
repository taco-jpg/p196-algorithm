import fs from "node:fs";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";
import path from "node:path";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(root,name),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){
 const found=pin(read(f.path));
 if(found.bytes!==f.bytes||found.sha256!==f.sha256||found.git_blob!==f.git_blob)throw Error("Input pin mismatch: "+f.path);
}
const inputRaw=read("INPUTS.json");
const review=new Function(read("independent_review.js"))();
const report=review(JSON.parse(inputRaw),inputRaw);
const reportRaw=JSON.stringify(report,null,2)+"\n";
if(reportRaw!==read("REVIEW.json"))throw Error("Whole report mismatch");
if(report.failed!==0||report.passed!==564||report.findings_count!==22)throw Error("Unexpected review verdict");
process.stdout.write(JSON.stringify({status:"PASS",node:process.version,checks:report.passed,findings:report.findings_count,whole_report_equal:true,report:pin(reportRaw),native:0,provider_original:0,ref:0},null,2)+"\n");
