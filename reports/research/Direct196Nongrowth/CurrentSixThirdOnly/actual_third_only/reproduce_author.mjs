import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const manifest=JSON.parse(fs.readFileSync(process.argv[2]??"REPRODUCTION.json","utf8"));
const root=process.argv[3]??".";
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function read(p){const s=fs.readFileSync(path.join(root,p.path),"utf8"),a=pin(s);for(const k of ["bytes","sha256","git_blob"])if(a[k]!==p[k])throw Error("identity "+p.path+" "+k);return s;}
const input=manifest.input_parts.map(read).join("");
const whole=pin(input);
for(const k of ["bytes","sha256","git_blob"])if(whole[k]!==manifest.complete_inputs[k])throw Error("joined input "+k);
const checker=read(manifest.checker);
const outputs=new Function(checker+";return runFirstExclusion;")()(JSON.parse(input));
for(const p of manifest.expected_outputs){if(outputs[p.output_key]!==read(p))throw Error("output "+p.path);}
const report=JSON.parse(outputs.report);
if(report.failed!==0)throw Error("author checks failed");
process.stdout.write(JSON.stringify({status:"PASS_DATA_ONLY",passed:report.passed,findings:report.findings_count,all_outputs_exact:true,native:false})+"\n");
