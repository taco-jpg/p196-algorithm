const fs=require("node:fs");
const path=require("node:path");
const crypto=require("node:crypto");
const root=path.resolve(process.argv[2]||__dirname);
const raw=fs.readFileSync(path.join(root,"INDEPENDENT_REVIEW.js"),"utf8");
const inputs=JSON.parse(fs.readFileSync(path.join(root,"REVIEW_INPUTS.json"),"utf8"));
const review=new Function(raw)()(inputs);
const result=JSON.stringify(review,null,2)+"\n";
const expected=fs.readFileSync(path.join(root,"INDEPENDENT_SOURCE_REVIEW.json"),"utf8");
if(result!==expected)throw Error("Whole independent report differs");
function pin(s){const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
const out={schema:"p196-prefix-room-review-node-reproduction-v1",status:"PASS",node_version:process.version,checker:pin(raw),inputs:pin(fs.readFileSync(path.join(root,"REVIEW_INPUTS.json"),"utf8")),report:pin(result),passed:review.passed,findings:review.findings_count,whole_report_exact:true,native:0,provider_original_acquisitions:0,ref_mutations:0};
fs.writeFileSync(path.join(root,"NODE_REPRODUCTION.json"),JSON.stringify(out,null,2)+"\n");
process.stdout.write(JSON.stringify(out)+"\n");
