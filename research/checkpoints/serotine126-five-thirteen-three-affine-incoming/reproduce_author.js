function reproduceFiveThirteenAuthor(read){
"use strict";
const U=new Function("return "+read("evidence_utils.js"))(),I=JSON.parse(read("AUTHOR_INPUTS.json"));
const run=new Function("return "+read("check_source.js"))(),R=run(I,U);
if(JSON.stringify(R,null,2)+"\n"!==read("AUTHOR_CHECKS.json"))throw Error("Author checks differ");
if(R.checks_failed!==0)throw Error("Author checks failed");
if(read("sources/FiveThirteenThreeAffineIncomingProfile.lean.txt")!==I.source||read("sources/ImportedAudit.lean.txt")!==I.audit)throw Error("Published source differs");
const A=JSON.parse(read("API_BINDINGS.json")),fqn=I.module+"."+I.endpoint,T=A.theorem_bindings[fqn];
if(T.source_type_raw!==I.raw_type||T.audit_type_raw!==I.raw_type||T.expanded_type!==I.raw_type.trim()||T.caller_count!==13)throw Error("API binding differs");
const O=JSON.parse(read("OCCUPANCY_REVIEW.json")),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let joined="";for(const part of O.snapshot.parts){const txt=read(part.path);if(!same(U.pin(txt),{bytes:part.bytes,sha256:part.sha256,git_blob_sha1:part.git_blob_sha1}))throw Error("Occupancy part "+part.path);joined+=txt;}
if(!same(U.pin(joined),O.snapshot.whole)||JSON.parse(joined).length!==196)throw Error("Occupancy snapshot");
return{schema:"p196-r126-five-thirteen-three-returned-text-reproduction-v1",status:"EXACT_AUTHOR_STATIC_REPRODUCTION_PASS",checks_passed:R.checks_passed,checks_failed:0,full_statements:1,callers:13,raw_type_bytes:U.pin(I.raw_type).bytes,trimmed_type_bytes:U.pin(I.raw_type.trim()).bytes,source:U.pin(I.source),audit:U.pin(I.audit),new_scalar_diagnostics_reexecuted:false,accepted_proofs_executed:false,native_acceptance:false,original_endpoint_actions:0,binary_reads:0,ref_mutations:0};
}
