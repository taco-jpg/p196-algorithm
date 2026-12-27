import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(dir,"REPRODUCTION.json"),"utf8"));
function pin(raw){const b=Buffer.from(raw,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function verify(raw,expected){const actual=pin(raw);for(const k of["bytes","sha256","git_blob"])if(actual[k]!==expected[k])throw Error("Pin differs: "+k);return raw;}
function read(rec){return verify(fs.readFileSync(path.join(dir,rec.path),"utf8"),rec);}
const input=manifest.inputs.parts.map(read).join("");verify(input,manifest.inputs.whole);
const checker=read(manifest.checker),expected=read(manifest.report);
const result=new Function(checker)()(JSON.parse(input));
const actual=JSON.stringify(result,null,2)+"\n";
if(actual!==expected)throw Error("Whole independent report differs");
fs.writeFileSync(path.join(dir,"INDEPENDENT_REVIEW.reproduced.json"),actual);
console.log(JSON.stringify({status:result.status,checks:result.check_count,findings:result.findings_count,whole_report_exact:true,native:0}));
