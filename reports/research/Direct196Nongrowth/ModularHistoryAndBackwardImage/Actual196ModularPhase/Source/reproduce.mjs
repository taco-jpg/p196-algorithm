import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import vm from "node:vm";
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function check(n,s,p){const a=pin(s);for(const k of ["bytes","sha256","git_blob"])if(a[k]!==p[k])throw Error(n+" "+k);}
const code=read("build_and_check.js"),raw=read("INPUTS.json");
check("program",code,{"bytes":18887,"sha256":"397eb7c946f24db72acdd1b3dddd321ea1abe24379536cf86cc880f480de492a","git_blob":"62eed5ceab9bd97f901736e58f3f35f1c572f349"});
check("input",raw,{"bytes":275569,"sha256":"b7ec12d9b87928bea9df7a2e49177de87a5d644da21ca7f5aef223738e03769a","git_blob":"dfd33b8a60ace1ae20a1541bd608f972dc085c48"});
const run=()=>vm.runInNewContext(code+"\nbuildModularPhase(JSON.parse(INPUT_RAW));",{INPUT_RAW:raw},{timeout:60000});
const a=run(),b=run(),expected={"source":{"bytes":6762,"sha256":"dd8763aebeb5dd2f2f814c1b14309660b642794e4b820db7ed7d41e27f9e52b5","git_blob":"de1bae29c81fced45bc1463b696117d272c589f4"},"audit":{"bytes":4066,"sha256":"add562187c098949531d981a3399422cc3ab1bf545d3b06cb8e40c2259558e60","git_blob":"4b94dfdbb2a7f312f852623a80df4806fe3d42ac"},"endpoints":{"bytes":4668,"sha256":"116f8b66c2f58603a4fe3a35adb56c5133598e4624e273e1151efa1921996291","git_blob":"a0a3cf7eb2aebc537e9b98e6176352c3ea20d9c1"},"data":{"bytes":5670,"sha256":"682a4618cb1167def2052db90d10cab211fb37d37c8810fe7d8b4753aa2e40ac","git_blob":"7baf6ac53292ac121212000a81f7c70363c0b546"},"report":{"bytes":37257,"sha256":"2f913ea36dd2483b10819ea84a29538440de17b880e0727edc8268fdf96537db","git_blob":"1e178fc26fcdceda0df4eb7811b5440368f16c00"}},names={"source":"Actual196ModularPhase.lean.txt","audit":"ImportedAudit.lean.txt","endpoints":"ENDPOINTS.json","data":"FIXED_MODULAR_DATA.json","report":"AUTHOR_REPORT.json"};
for(const key of Object.keys(expected)){if(a[key]!==b[key])throw Error("Whole output differs "+key);check(key,a[key],expected[key]);fs.writeFileSync(path.join(root,names[key]),a[key]);}
const r=JSON.parse(a.report);if(r.passed!==181||r.findings.length!==12)throw Error("Author check count");
process.stdout.write(JSON.stringify({status:r.status,author_checks:r.passed,findings:r.findings.length,outputs:expected,native_runs:0})+"\n");
