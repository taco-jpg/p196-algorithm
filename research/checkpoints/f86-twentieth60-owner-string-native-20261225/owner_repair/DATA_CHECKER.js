"use strict";
function verifyOwnerSelectorRepair(F,H){
 const checks=[],failed=[],ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)failed.push(name);},J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const old=F["reference/run_gate.py"],now=F["run_gate.py"],A=J("reference/ROOT_NATIVE_ACCEPTANCE.json"),B=J("reference/CASE59_ADMISSION_BINDING.json"),D=J("CONTROLLER_SELECTOR_DELTA.json"),G=J("PREDICATE_DIAGNOSIS.json"),S=J("REPAIR_SCOPE.json"),op=D.operations[0];
 const pin=(s,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(s)[k]===p[k]);
 ck("exact frozen before controller",pin(old,D.baseline));
 ck("exact repaired controller",pin(now,D.current));
 ck("one unique strict literal replacement",D.operations.length===1&&old.split(op.before).length===2&&now.split(op.after).length===2);
 ck("complete one-operation forward",old.replace(op.before,op.after)===now);
 ck("complete one-operation inverse",now.replace(op.after,op.before)===old);
 ck("old owner atom factually false",!eq(A.admission_owner,{agent:64,owner:"bowen"})&&G.old_conjunction.failing===1);
 const tests=[
 ["previous59 byte equality",F["reference/ACCEPTED_PREVIOUS59_IMPORTS.json"]===F["reference/original59_accepted_imports.json"]],
 ["whole admission SHA",fp(F["reference/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f"],
 ["schema",A.schema===1],
 ["status",A.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"],
 ["native_acceptance",A.native_acceptance===true],
 ["corrected owner strict string",typeof A.admission_owner==="string"&&A.admission_owner==="Root64 / bowen"],
 ["scope",eq(A.scope,{accepted_inputs_before:59,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:60,native_stages:3})],
 ["supplier300 limits",eq(A.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864})],
 ["source authority",eq(A.source_authority,B.source_control_authorities)],
 ["actual original run",eq(A.actual,B.original_run)],
 ["prior accepted compilations",A.prior_accepted_source_compilations===0],
 ["prior accepted replays",A.prior_accepted_replays===0],
 ["canonical updates",A.canonical_key_updates===0],
 ["main or canonical ref changed",A.main_or_canonical_ref_changed===false]
 ];
 for(const [name,ok]of tests)ck("current conjunction "+name,ok);
 ck("prior diagnosis has exactly14 records",G.old_conjunction.records.length===14&&G.old_conjunction.records.filter(x=>x.pass).length===13);
 ck("sole old failing atom is owner representation",G.old_conjunction.records.filter(x=>!x.pass).length===1&&G.old_conjunction.records.find(x=>!x.pass).name==="admission_owner");
 ck("old failing expected owner object retained",eq(G.old_conjunction.records.find(x=>!x.pass).expected,{agent:64,owner:"bowen"}));
 ck("exact observed owner string retained",G.old_conjunction.records.find(x=>!x.pass).actual==="Root64 / bowen");
 const N=D.native_unit,unit=s=>s.slice(s.indexOf(N.start_marker),s.indexOf(N.following_marker));
 ck("complete native unit unchanged",unit(old)===unit(now)&&["bytes","sha256","git_blob_sha1"].every(k=>fp(unit(now))[k]===N[k])&&N.bytes===3921);
 ck("unchanged60 one module one endpoint three stages",eq(S.scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("consumer1200 budget unchanged",eq(S.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("supplier300 independent budget",S.supplier_limits.cpu_seconds===300&&S.supplier_limits.wall_seconds===300);
 ck("full target source audit unchanged",S.source.source_sha256==="834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b"&&S.source.audit_sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
 ck("repair grants no retry authority",S.enabled===false&&S.fresh_native_claim===null&&S.actual_retry_head===null&&S.actual_retry_run===null&&S.new_object===null);
 ck("no controller original decoder verifier native execution",G.controller_execution===0&&G.original_provider_requests===0&&G.decoder_invocations===0&&G.verifier_invocations===0&&G.native_execution===0);
 const mirrorOld=F["reference/CASE60_PROVIDER_CURRENT.py.txt"],mirrorNow=F["CASE60_PROVIDER_CURRENT.py.txt"];
 ck("complete before provider mirror",pin(mirrorOld,D.provider_mirror.before));
 ck("complete current provider mirror",pin(mirrorNow,D.provider_mirror.after));
 ck("same unique factual mirror literal",mirrorOld.split(op.before).length===2&&mirrorNow.split(op.after).length===2);
 ck("complete provider mirror forward",mirrorOld.replace(op.before,op.after)===mirrorNow);
 ck("complete provider mirror inverse",mirrorNow.replace(op.after,op.before)===mirrorOld);
 return{schema:1,status:failed.length?"FAIL_OWNER_SELECTOR_REPAIR_DATA":"PASS_STRICT_OWNER_SELECTOR_REPAIR_DATA_UNEXECUTED",check_count:checks.length,failed_count:failed.length,failed,checks,original_observed_group:{atoms:14,pass:13,fail:1},corrected_factual_group:{atoms:14,pass:tests.filter(x=>x[1]).length},controller_execution:0,native_execution:0};
}
