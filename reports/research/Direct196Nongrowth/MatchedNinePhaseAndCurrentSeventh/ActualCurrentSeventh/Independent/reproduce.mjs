import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=path.resolve(process.argv[2]||".");
const manifest=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
function pin(buf){return{bytes:buf.length,sha256:crypto.createHash("sha256").update(buf).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+buf.length+"\0"),buf])).digest("hex")};}
const data={};
for(const a of manifest.artifacts){const b=fs.readFileSync(path.join(dir,a.name)),p=pin(b);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==a[k])throw Error(a.name+" "+k+" mismatch");data[a.name]=b;}
const input=Buffer.concat(manifest.input_parts.map(n=>data[n])),ip=pin(input);
for(const k of ["bytes","sha256","git_blob"])if(ip[k]!==manifest.whole_input[k])throw Error("Complete input "+k+" mismatch");
const report=new Function(data[manifest.checker_name].toString("utf8"))()(JSON.parse(input.toString("utf8")));
const result=Buffer.from(JSON.stringify(report,null,2)+"\n");
if(!result.equals(data[manifest.expected_report_name]))throw Error("Whole independent report differs");
fs.writeFileSync(path.join(dir,"REPLAY_REPORT.json"),result);
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",checks:report.passed,findings:report.findings.length,report:pin(result),native:0,provider_original:0,ref:0}));
