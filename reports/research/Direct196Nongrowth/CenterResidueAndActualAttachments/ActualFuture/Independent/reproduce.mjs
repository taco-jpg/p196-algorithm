import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import vm from "node:vm";
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function verify(label,s,p){const q=pin(s);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const code=read("review.js"),raw=read("INPUTS.json");
verify("complete checker",code,{"bytes":27953,"sha256":"1cafc2adbfaa6aebb1b71660a3c27ddbc52485c0e5d191be66456b8493eb4aa4","git_blob":"ba087611f086b590e31614786a411017769ed47c"});
verify("complete input",raw,{"bytes":1022347,"sha256":"b6a61867955c54ee2f586d02175be5c972bd0ac5130fe1073aca169e5026786a","git_blob":"18c11a81f59053b3b11cb2383dfec54cd032cec4"});
const run=()=>vm.runInNewContext(code+"\nreviewActualSix(JSON.parse(INPUT_RAW));",{INPUT_RAW:raw},{timeout:60000});
const a=run(),b=run();if(a.report!==b.report)throw Error("Whole reports differ");
verify("complete report",a.report,{"bytes":70302,"sha256":"dba5977ce7176aaf80e2330671dc24155df002b4ffba0f1bf1e44505cb1fe61b","git_blob":"fa8f63e234864baccd0327c308259394abaaf598"});
const r=JSON.parse(a.report);if(r.passed!==230||r.findings.length!==16)throw Error("Review counts");
fs.writeFileSync(path.join(root,"INDEPENDENT_REVIEW.json"),a.report);
process.stdout.write(JSON.stringify({status:r.status,passed:r.passed,findings:r.findings.length,report:pin(a.report),native_runs:0})+"\n");
