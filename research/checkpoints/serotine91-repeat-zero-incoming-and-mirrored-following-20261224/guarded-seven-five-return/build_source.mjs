import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
const c=JSON.parse(readFileSync(process.argv[2],"utf8")),m=JSON.parse(readFileSync(process.argv[3],"utf8")),out=process.argv[4];
let source=c.header+Object.values(c.copied_helpers).join("")+c.small_helpers+c.e_helper+c.a_helper;for(let i=0;i<c.names.length;i++)source+="theorem "+c.names[i]+"\n"+c.arguments[i]+" :\n"+c.goals[i]+" := by\n"+c.proofs[i]+"\n";source+=c.prints+"\nend "+c.module+"\n";const audit=m.audit_header+m.type_examples.join("\n")+"\n"+c.prints;
for(const [raw,p]of[[source,c.source],[audit,c.audit]])if(Buffer.byteLength(raw)!==p.bytes||createHash("sha256").update(raw).digest("hex")!==p.sha256)throw new Error("pin mismatch");
mkdirSync(out,{recursive:true});writeFileSync(out+"/"+m.source.path,source);writeFileSync(out+"/"+m.audit.path,audit);
