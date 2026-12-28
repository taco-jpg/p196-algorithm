import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
function joined(name){const m=JSON.parse(read(name));const raw=m.parts.slice().sort((a,b)=>a.index-b.index).map(p=>read(p.path)).join("");if(Buffer.byteLength(raw)!==m.whole.bytes||createHash("sha256").update(raw).digest("hex")!==m.whole.sha256)throw Error("ordered input mismatch");return JSON.parse(raw);}
const b=new Function("input",read("Build.js"))(joined("BuildInputParts.json"));
const m=JSON.parse(read("Metadata.json"));
if(b.source!==read(m.module.split(".").join("/")+".lean"))throw Error("source mismatch");
if(b.audit!==read("ImportedAuditFull24.lean"))throw Error("audit mismatch");
const r=new Function("input",read("AuthorChecker.js"))(joined("AuthorInputParts.json"));
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("AuthorReport.json"))))throw Error("report mismatch");
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,native:0})+"\n");
