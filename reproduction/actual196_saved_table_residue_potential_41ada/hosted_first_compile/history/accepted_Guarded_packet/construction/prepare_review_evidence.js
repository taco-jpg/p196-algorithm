return function prepareGuardedReviewEvidence(s,I,H) {
"use strict";const c=I.config,D=I.donor,pin=H.pinText,J=x=>JSON.stringify(x,null,2)+"\n";
const put=(p,r)=>{s.raw[p]=r;s.files[p]={path:p,mode:"100644",...pin(r)};};
const coordinator=s.raw["run_first_compile.py"],start=coordinator.indexOf("    bindings = {"),end=coordinator.indexOf("\n    for key, value in bindings.items():",start);
if(start<0||end<0)throw Error("Exact named dispatch block missing");
const span=coordinator.slice(start,end),fields=[...span.matchAll(/^        '([^']+)': (.*),$/gm)].map(m=>({field:m[1],expression:m[2]}));
if(fields.length!==27)throw Error("Actual dispatch field count");
const old=JSON.parse(D["activation_dispatch_contract.json"]),lookup=Object.fromEntries(old.bindings.map(x=>[x.field,x.path]));
const bindings=fields.map(f=>{const path=lookup[f.field];if(!path)throw Error("Unknown dispatch selector "+f.field);const row=s.files[path];return {...f,path,identity:path==="source_manifest.json"?null:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},binding:path==="source_manifest.json"?"RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED":"EXACT_CURRENT_SOURCE_BYTES"};});
s.dispatch_contract={schema:"p196-guarded-horn-separation-0001-actual-dispatch-contract-v1",status:"INERT_TEMPLATE_ACTUAL_CANDIDATE_BINDING_PENDING",expected_dispatch_schema:s.plan.dispatch_schema,expected_dispatch_mode:s.plan.dispatch_mode,package:c.new_prefix,branch:c.branch,workflow_path:c.workflow_path,expected_parent:null,independent_review_sha256:null,bindings,actual_source_commit:null,actual_run_id:null,actual_job_id:null,only_first_push_attempt:1,root_owns_activation:true,execution_authorized:false};
put("metadata/named_dispatch_fields.json",J({schema:"p196.guarded_horn.current_named_dispatch_fields.v1",source_path:"run_first_compile.py",source_sha256:s.files["run_first_compile.py"].sha256,source_bytes:s.files["run_first_compile.py"].bytes,span_start:start,span_end:end,span:pin(span),fields,field_count:27,source_evaluations:0}));
for(const d of s.program_derivations)put("derivations/"+d.path.replaceAll("/","__")+".json",J(d));
put("derivations/summary.json",J({schema:"p196.guarded_horn.exact_program_derivations.v1",template:c.template,accepted_lineage:c.accepted_lineage,program_count:s.program_derivations.length,operation_count:s.program_derivations.reduce((n,r)=>n+r.operation_count,0),substitution_count:s.program_derivations.reduce((n,r)=>n+r.substitution_count,0),programs:s.program_derivations.map(d=>({path:d.path,before:d.before,after:d.after,operation_count:d.operation_count,substitution_count:d.substitution_count,forward_exact:d.forward_exact,inverse_exact:d.inverse_exact})),subject_evaluations:0,old_validators_replayed:0,source_proofs_replayed:0}));
return s;
}