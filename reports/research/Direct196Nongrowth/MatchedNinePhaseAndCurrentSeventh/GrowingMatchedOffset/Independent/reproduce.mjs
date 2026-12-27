import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]||".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const recipe=JSON.parse(read("REPRODUCTION.json"));
for(const x of recipe.files){const p=pin(read(x.name));for(const k of ["bytes","sha256","git_blob"])if(p[k]!==x[k])throw Error(x.name+" "+k);}
const raw=JSON.stringify(new Function("input",read("independent_review.js"))(JSON.parse(read("INDEPENDENT_INPUTS.json"))),null,2)+"\n";
if(raw!==read("INDEPENDENT_REVIEW.json"))throw Error("Whole report mismatch");
const r=JSON.parse(raw);console.log(JSON.stringify({status:r.status,checks:r.passed,findings:r.findings.length,report:pin(raw),whole_report_exact:true,native:0}));
