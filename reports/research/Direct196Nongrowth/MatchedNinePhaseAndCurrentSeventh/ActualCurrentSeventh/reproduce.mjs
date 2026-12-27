import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]||".");
const read=name=>fs.readFileSync(path.join(root,name),"utf8");
const pin=text=>{const b=Buffer.from(text,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const manifest=JSON.parse(read("REPRODUCTION.json"));
for(const f of manifest.files){const got=pin(read(f.name));for(const k of ["bytes","sha256","git_blob"])if(got[k]!==f[k])throw Error("Exact member "+f.name+" "+k);}
const input=JSON.parse(read("AUTHOR_INPUTS.json"));
const report=new Function("input",read("author_check.js"))(input);
const raw=JSON.stringify(report,null,2)+"\n";
if(raw!==read("AUTHOR_REVIEW.json"))throw Error("Whole author report differs");
const late=JSON.parse(read("LATER_DEPENDENCY_PEER_BINDING.json"));
const prior=JSON.parse(read("context/new35_66_independent_69_15.json"));
if(prior.passed!==69||prior.findings.length!==15)throw Error("Peer counts");
for(const [file,key]of [["context/new35.lean.txt","source"],["context/new35.ImportedAudit.lean.txt","audit"],["context/new66.lean.txt","consumer"],["context/new66.ImportedAudit.lean.txt","consumer_audit"]])if(pin(read(file)).git_blob!==prior[key].git_blob)throw Error("Peer source binding "+file);
if(pin(read("context/new35_66_independent_69_15.json")).git_blob!==late.independent_report.git_blob)throw Error("Late peer report pin");
if(prior.independent_states.length!==352||prior.independent_distinct_ports.length!==176)throw Error("Peer complete state/port lists");
console.log(JSON.stringify({status:"PASS_SOURCE_DATA_ONLY",checks:report.passed,findings:report.findings.length,whole_report_exact:true,report:pin(raw),later_peer_bound:true,native:0}));
