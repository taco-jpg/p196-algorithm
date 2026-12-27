function reproduceWidthFiveClosure(read){
"use strict";const U=new Function("return "+read("evidence_utils.js"))(),I=JSON.parse(read("AUTHOR_INPUTS.json")),run=new Function("return "+read("check_source.js"))(),R=run(I,U);
if(JSON.stringify(R,null,2)+"\n"!==read("AUTHOR_CHECKS.json")||R.checks_failed)throw Error("Author static reproduction differs");
if(read("sources/FiveThirteenWidthFiveClosure.lean.txt")!==I.source||read("sources/ImportedAudit.lean.txt")!==I.audit)throw Error("Source pair differs");
const A=JSON.parse(read("API_BINDINGS.json"));
for(let i=0;i<I.endpoints.length;i++){const f=I.module+"."+I.endpoints[i];if(A.full_type_raw_map[f]!==I.raw_types[i]||A.audit_full_type_raw_map[f]!==I.raw_types[i]||A.full_type_map[f]!==I.raw_types[i].trim()||A.caller_counts[i]!==I.caller_names[i].length)throw Error("Complete API differs");}
const O=JSON.parse(read("OCCUPANCY_REVIEW.json"));let whole="";
for(const p of O.snapshot.parts){const t=read(p.path);if(JSON.stringify(U.pin(t))!==JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1}))throw Error("Occupancy part differs");whole+=t;}
if(JSON.stringify(U.pin(whole))!==JSON.stringify(O.snapshot.whole)||JSON.parse(whole).length!==197)throw Error("Occupancy snapshot differs");
return{schema:"p196-r126-width-five-returned-text-reproduction-v1",status:"EXACT_AUTHOR_STATIC_REPRODUCTION_PASS",checks_passed:R.checks_passed,checks_failed:0,full_statements:2,callers:[9,13],raw_type_bytes:[207,266],trimmed_type_bytes:[201,260],source:U.pin(I.source),audit:U.pin(I.audit),new_scalar_diagnostics_executed:0,accepted_proofs_executed:false,native_acceptance:false,original_endpoint_actions:0,binary_reads:0,ref_mutations:0};
}