import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import vm from "node:vm";
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function verify(label,s,p){const q=pin(s);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const code=read("review.js"),raw=read("INPUTS.json");
verify("complete checker",code,{"bytes":32067,"sha256":"87b9f0d8d99a862c15061b590fba68b893d120f97e3da38b8aa061f9c6c0d5fb","git_blob":"3615015d6f9598e92bbece607bf2dfa90e7e5f70"});
verify("complete input",raw,{"bytes":423556,"sha256":"2adcb31c139fceffee263bd306fe6c09b917fd2ab6b412cfc7f16364cd4273b5","git_blob":"0024f6c6e71493a149ac36699420910d67feee62"});
const run=()=>vm.runInNewContext(code+"\nreviewExactCenter(JSON.parse(INPUT_RAW));",{INPUT_RAW:raw},{timeout:60000});
const a=run(),b=run();
if(a.report!==b.report)throw Error("Whole reports differ");
verify("complete report",a.report,{"bytes":95503,"sha256":"918565d008030d5e3c5d7da682922d0d5bfc17908020653c461f9a4a0d4b533c","git_blob":"20fe1dd98dcd8c82042a323a239909fd1d9d1dfb"});
const r=JSON.parse(a.report);if(r.passed!==191||r.findings.length!==18)throw Error("Review counts");
fs.writeFileSync(path.join(root,"INDEPENDENT_REVIEW.json"),a.report);
process.stdout.write(JSON.stringify({status:r.status,passed:r.passed,findings:r.findings.length,report:pin(a.report),native_runs:0})+"\n");
