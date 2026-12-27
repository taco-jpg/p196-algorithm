"use strict";
function verifyOwnerAdmissionConjunction(F,H) {
 const A=JSON.parse(F["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]),B=JSON.parse(F["CASE59_ADMISSION_BINDING.json"]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const checks=[
 ["135 previous manifest whole bytes",F["case_admission/ACCEPTED_PREVIOUS59_IMPORTS.json"]===F["original59/accepted_imports.json"]],
 ["136-137 exact admission SHA256",H.fingerprint(F["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f"],
 ["138 schema",A.schema===1],["139 status",A.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"],["140 native acceptance",A.native_acceptance===true],
 ["141 admission owner exact object",eq(A.admission_owner,{agent:64,owner:"bowen"})],
 ["142-143 scope exact object",eq(A.scope,{accepted_inputs_before:59,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:60,native_stages:3})],
 ["144 supplier limits",eq(A.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864})],
 ["145 source authority",eq(A.source_authority,B.source_control_authorities)],["146 actual original",eq(A.actual,B.original_run)],
 ["147 prior source compilations",A.prior_accepted_source_compilations===0],["147 prior replays",A.prior_accepted_replays===0],["148 canonical key updates",A.canonical_key_updates===0],["149 main/canonical ref change",A.main_or_canonical_ref_changed===false]
 ].map(([predicate,pass])=>({predicate,pass}));
 return {schema:1,status:checks.every(x=>x.pass)?"ALL_MATCH":"EXACT_FALSE_CONJUNCT_IDENTIFIED",checks,failed:checks.filter(x=>!x.pass),actual_owner:A.admission_owner,actual_scope:A.scope,execution:{controller:0,native:0,decoder:0,verifier:0,original_requests:0}};
}
