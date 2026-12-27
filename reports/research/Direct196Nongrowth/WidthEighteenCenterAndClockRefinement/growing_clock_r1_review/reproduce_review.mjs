import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const manifestPath=path.resolve(process.argv[2]||"REPRODUCTION.json");
const directory=path.resolve(process.argv[3]||path.dirname(manifestPath));
const manifest=JSON.parse(fs.readFileSync(manifestPath,"utf8"));
function pin(b){return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function samePin(a,b){for(const k of ["bytes","sha256","git_blob"])if(a[k]!==b[k])throw Error("Pin mismatch "+k);}
function read(item){const b=fs.readFileSync(path.join(directory,item.name));samePin(pin(b),item);return b;}
const layout=JSON.parse(read(manifest.inputs).toString("utf8"));
const input={};for(const item of layout.members)input[item.key]=read(item).toString("utf8");
samePin(pin(Buffer.from(JSON.stringify(input,null,2)+"\n")),layout.complete_input_serialization);
const checker=read(manifest.checker).toString("utf8");
const original=read(manifest.report);
const report=new Function(checker)()(input);
const reproduced=Buffer.from(JSON.stringify(report,null,2)+"\n");
samePin(pin(reproduced),manifest.report);
if(!reproduced.equals(original))throw Error("Whole report differs");
if(report.passed!==manifest.expected.passed||report.failed!==0||report.findings_count!==manifest.expected.findings)throw Error("Verdict counters differ");
fs.writeFileSync(path.join(directory,"REPLAYED_REPORT.json"),reproduced);
process.stdout.write(JSON.stringify({status:"PASS_WHOLE_REPORT_BYTE_EXACT",passed:report.passed,findings:report.findings_count,report:pin(reproduced),native:0,provider_original:0,refs:0},null,2)+"\n");
