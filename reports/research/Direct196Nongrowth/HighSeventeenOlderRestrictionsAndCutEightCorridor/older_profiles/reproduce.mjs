import fs from "node:fs";
import crypto from "node:crypto";
const read=p=>fs.readFileSync(p,"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const input=JSON.parse(read("AUTHOR_INPUTS.json"));
const review=new Function(read("author_review.js")+";return review;")();
const first=JSON.stringify(review(input,pin),null,2)+"\n";
const second=JSON.stringify(review(input,pin),null,2)+"\n";
if(first!==second||first!==read("AUTHOR_REPORT.json"))throw Error("whole report mismatch");
const build=new Function(read("build.js")+";return build;")();
const outputs=build(JSON.parse(read("BUILD_INPUTS.json")),pin);
for(const[key,path]of Object.entries({source:"GroupThreeOlderMatchedSeventh.lean.txt",audit:"ImportedAudit.lean.txt",endpoints:"ENDPOINTS.json",ledger:"PROVENANCE.json",note:"NOTE.md"})){
 if(outputs[key].raw!==read(path))throw Error("output mismatch "+key);
}
process.stdout.write(JSON.stringify({status:"PASS_DATA_ONLY",report:pin(first),native_stages:0})+"\n");
