import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(here,"REPRODUCTION.json"),"utf8"));
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function readChecked(rec){const s=fs.readFileSync(path.join(here,rec.path),"utf8"),p=pin(s);for(const k of["bytes","sha256","git_blob"])if(p[k]!==rec[k])throw Error(rec.path+": "+k);return s;}
const inputs=manifest.inputs.parts.map(readChecked).join("");
for(const k of["bytes","sha256","git_blob"])if(pin(inputs)[k]!==manifest.inputs.whole[k])throw Error("whole input "+k);
const code=readChecked(manifest.checker),result=new Function(code)()(JSON.parse(inputs));
const raw=JSON.stringify(result,null,2)+"\n";
if(raw!==readChecked(manifest.report))throw Error("whole report differs");
for(const[pathname,body]of Object.entries(result.generated_files)){
 const rec=manifest.outputs.find(x=>x.path===pathname);
 if(!rec||readChecked(rec)!==body)throw Error("whole generated output differs: "+pathname);
}
fs.writeFileSync(path.join(here,"AUTHOR_REVIEW.generated.json"),raw);
console.log(JSON.stringify({passed:result.passed,findings:result.findings_count,whole_report_exact:true,all_generated_files_exact:true,native:0}));
