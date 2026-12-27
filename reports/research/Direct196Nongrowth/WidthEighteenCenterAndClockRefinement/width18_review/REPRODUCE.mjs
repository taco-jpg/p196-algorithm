import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(here,"REPRODUCTION.json"),"utf8"));
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function readChecked(name,p){const s=fs.readFileSync(path.join(here,name),"utf8"),a=pin(s);for(const k of["bytes","sha256","git_blob"])if(p[k]!==a[k])throw Error(name+": "+k);return s;}
const raw=manifest.inputs.parts.map(p=>readChecked(p.path,p)).join("");
const p=pin(raw);for(const k of["bytes","sha256","git_blob"])if(p[k]!==manifest.inputs.whole[k])throw Error("joined input "+k);
const program=readChecked(manifest.checker.path,manifest.checker);
const result=new Function(program)()(JSON.parse(raw));
const out=JSON.stringify(result,null,2)+"\n";
const expected=readChecked(manifest.report.path,manifest.report);
if(out!==expected)throw Error("complete report mismatch");
fs.writeFileSync(path.join(here,"INDEPENDENT_REVIEW.generated.json"),out);
console.log(JSON.stringify({passed:result.passed,findings:result.findings_count,whole_report_exact:true,native:0}));
