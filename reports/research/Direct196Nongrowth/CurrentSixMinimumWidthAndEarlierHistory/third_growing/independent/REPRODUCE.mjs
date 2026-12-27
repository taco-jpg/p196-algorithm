import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const root=path.resolve(process.argv[2]||path.dirname(fileURLToPath(import.meta.url)));
const manifest=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
function pin(b){return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function verify(name,b,want){const got=pin(b);for(const k of ["bytes","sha256","git_blob"])if(got[k]!==want[k])throw Error(name+" "+k+" mismatch");return got;}
const bodies={};
for(const a of manifest.artifacts){const b=fs.readFileSync(path.join(root,a.name));verify(a.name,b,a);bodies[a.name]=b;}
const input=Buffer.concat(manifest.inputs.parts.map(p=>bodies[p.name]));
verify("assembled INPUTS.json",input,manifest.inputs.whole);
const check=new Function(bodies["review_third_growing.js"].toString("utf8"))();
const result=check(JSON.parse(input.toString("utf8")));
const raw=Buffer.from(JSON.stringify(result,null,2)+"\n","utf8");
verify("complete reproduced report",raw,manifest.report);
if(!raw.equals(bodies["INDEPENDENT_REVIEW.json"]))throw Error("Whole report differs");
fs.writeFileSync(path.join(root,"REPRODUCED_REVIEW.json"),raw);
process.stdout.write(JSON.stringify({status:"PASS",checks:result.independent_checks,findings:result.findings_count,report:pin(raw),host_data_only:true,native:0,provider_originals:0,refs:0})+"\n");
