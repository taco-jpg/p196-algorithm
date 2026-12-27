import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||".";
const manifest=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
function assertPin(raw,p,label){const a=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(a[k]!==p[k])throw Error("Identity mismatch "+label+" "+k);return raw;}
function read(d){return assertPin(fs.readFileSync(path.join(root,d.name),"utf8"),d,d.name);}
const checker=read(manifest.checker);
const joined=manifest.input.parts.sort((a,b)=>a.index-b.index).map(read).join("");
assertPin(joined,manifest.input,"whole input");
const report=JSON.stringify(new Function(checker)()(JSON.parse(joined)),null,2)+"\n";
assertPin(report,manifest.report,"independent report");
if(report!==read(manifest.report))throw Error("Whole report bytes differ");
fs.writeFileSync(path.join(root,"REPLAY_REPORT.json"),report,"utf8");
process.stdout.write(JSON.stringify({status:"PASS_BYTE_EXACT_INDEPENDENT_REPLAY",report:pin(report),checks:JSON.parse(report).passed,findings:JSON.parse(report).findings.length,host_data_only:true,native:0,provider_original:0,ref:0})+"\n");
