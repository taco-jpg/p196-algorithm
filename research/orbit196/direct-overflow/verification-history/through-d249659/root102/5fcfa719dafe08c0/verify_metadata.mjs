// Newly written metadata verifier. This is NOT the lost 402-check review program.
// Not executed by its author; running it does not reproduce or replace that review.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2];
if(!root)throw Error("usage: node verify_metadata.mjs REVIEW_DIRECTORY");
const read=n=>fs.readFileSync(path.join(root,n));
const digest=(algorithm,b)=>crypto.createHash(algorithm).update(b).digest("hex");
const pin=b=>({bytes:b.length,sha256:digest("sha256",b),blob:digest("sha1",Buffer.concat([Buffer.from("blob "+b.length+"\0"),b]))});
const meta=JSON.parse(read("input_metadata.json")),report=JSON.parse(read("review.json"));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [n,p]of Object.entries(meta.expected)){if(!same(pin(read(n)),p))throw Error("input mismatch: "+n);}
if(Object.keys(meta.expected).length!==162)throw Error("input count");
if(report.passed!==402||report.failed!==0||report.source_findings.length)throw Error("reported result");
if(!report.observed_static_execution.raw_check_array_status.startsWith("LOST_UNSEALED"))throw Error("lost-array qualification missing");
const s=read("inputs/author/BThirteenZeroElevenReturn.lean").toString("utf8");
const a=read("inputs/author/BThirteenZeroElevenReturn.full2.audit.lean").toString("utf8");
for(const n of ["SixTenFiveEarlierAt","ThirteenZeroElevenEarlierAt"]){
 const start=s.indexOf("def "+n+" "),end=s.indexOf("\ntheorem ",start),d=s.slice(start,end),body=d.slice(d.indexOf(": Prop :=\n")+10).trim();
 if(!a.includes(n+" t n d =\n  ("+body+") := rfl"))throw Error("predicate audit mismatch: "+n);
}
process.stdout.write(JSON.stringify({status:"METADATA_AND_LITERAL_AUDIT_VERIFIED",inputs:162,native_actions:0,original_review_reexecuted:false,original_raw_arrays_reconstructed:false})+"\n");
