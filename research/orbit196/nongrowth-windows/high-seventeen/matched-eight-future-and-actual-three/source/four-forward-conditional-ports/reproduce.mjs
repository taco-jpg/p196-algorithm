import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
const base = dirname(fileURLToPath(import.meta.url));
const read = p => readFileSync(resolve(base,p),"utf8");
const pin = s => {
  const b=Buffer.from(s,"utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};
};
const same=(a,b,label)=>{if(a!==b)throw Error(label);};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){
  const actual=pin(read(f.path));
  same(actual.bytes,f.bytes,f.path+" byte count");
  same(actual.sha256,f.sha256,f.path+" SHA256");
  same(actual.git_blob,f.git_blob,f.path+" Git blob");
}
const build=new Function("input",read("BUILD.js"));
const built1=build(read("BUILD_INPUT.json")),built2=build(read("BUILD_INPUT.json"));
same(built1,built2,"complete construction replay differs");
same(built1,read("BUILD_OUTPUT.json"),"complete frozen construction differs");
const built=JSON.parse(built1);
same(built.source,read("SevenFourForwardContinuation.lean.txt"),"source bytes differ");
same(built.audit,read("ImportedAudit.lean.txt"),"audit bytes differ");
same(built.metadata,read("ENDPOINTS.json"),"metadata bytes differ");
same(JSON.stringify(built.construction,null,2)+"\n",read("CONSTRUCTION.json"),"construction provenance differs");
const check=new Function("input",read("AUTHOR_CHECKER.js"));
const first=check(read("AUTHOR_INPUT.json")),second=check(read("AUTHOR_INPUT.json"));
same(first,second,"whole selected author reports differ");
same(first,read("AUTHOR_REPORT.json"),"frozen author report differs");
const report=JSON.parse(first);
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks,findings:report.findings,source:report.source,audit:report.audit,whole_source_audit_and_reports_exact:true,old_proof_suites_replayed:false,native_calls:0},null,2)+"\n");
