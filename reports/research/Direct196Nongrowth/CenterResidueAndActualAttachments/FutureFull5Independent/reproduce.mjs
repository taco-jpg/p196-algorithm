import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import vm from "node:vm";
const root=process.argv[2]||".";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function verify(label,s,p){const a=pin(s);for(const k of ["bytes","sha256","git_blob"])if(a[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const manifest=JSON.parse(read("INPUT_COMPONENTS.json"));
const code=read("review.js");
verify("checker",code,{bytes:28257,sha256:"0446a664b2915f724615a1b04b5fbd342797713642f66f8f2007876394c6beab",git_blob:"f5c0c1928d23ddf44f0663164d086d2142769641"});
const input={schema:manifest.input_schema};
for(const item of manifest.components){const s=read(item.path);verify(item.field,s,item.pin);input[item.field]=s;}
verify("joined input",JSON.stringify(input,null,2)+"\n",manifest.joined_input);
const run=()=>vm.runInNewContext(code+"\nreviewFuturePrefix;",Object.create(null),{timeout:60000})(JSON.parse(JSON.stringify(input)));
const a=run(),b=run();
if(a.report!==b.report)throw Error("Whole report changed between isolated executions");
verify("complete report",a.report,{bytes:116928,sha256:"f614c3299985c17f2e6bc6801b9392b48cb034d8be22061a0e788fa2822f3350",git_blob:"23069fd8da005b40f951ce3a995d3fabc49acd4f"});
const r=JSON.parse(a.report);
if(r.passed!==417||r.findings.length!==17)throw Error("Review counts");
fs.writeFileSync(path.join(root,"INDEPENDENT_REVIEW.json"),a.report);
process.stdout.write(JSON.stringify({status:"PASS",passed:r.passed,findings:r.findings.length,report:pin(a.report),native_runs:0})+"\n");
