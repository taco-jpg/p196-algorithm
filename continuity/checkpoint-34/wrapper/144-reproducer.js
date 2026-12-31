return function reproduceContinuation144(H,T,hierarchy,SOURCEraw,externalByExactRole,mode){
"use strict";if(mode===undefined)mode="check";
const S=JSON.parse(SOURCEraw),checks=[],F={},need=(v,k)=>{if(v!==true)throw Error(k);checks.push(k);};
const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
need(S.schema==="p196.continuation144.fixture-SOURCE.v1"&&S.status==="DETACHED_REVIEWABLE_CURRENT144_UNRUN","exact-current-source");
need(S.profiles.join(",")==="batch,suffix,normalized,archive"&&S.expected_cases===144&&S.cases_per_profile===36,"exact-four-profile-domain");
const externalRoles=[];let total=0;
for(const r of S.records){
 need(typeof r.role==="string"&&!Object.hasOwn(F,r.role),"unique-role:"+r.role);
 const raw=r.delivery==="inline-UTF8"?r.complete_utf8:externalByExactRole[r.role];
 if(r.delivery!=="inline-UTF8"){need(r.delivery==="whole-immutable-Git-blob"&&r.complete_utf8===undefined,"external-delivery:"+r.role);externalRoles.push(r.role);}
 need(typeof raw==="string"&&same(H.pin(raw),r.identity),"complete-whole-role:"+r.role);F[r.role]=raw;total+=r.identity.bytes;
}
need(S.record_count===S.records.length&&S.complete_record_bytes===total,"complete-record-accounting");
need(JSON.stringify(Object.keys(externalByExactRole).sort())===JSON.stringify(externalRoles.sort()),"exact-external-domain");
need(S.current_Python===null&&S.actual_owned_cases===null&&S.production_DATA===null&&S.production_INPUT===null&&S.production_authority===null&&S.current_ownership===null,"no-unobserved-runtime-credit");
need(S.native_acceptance===false&&S.original_endpoint_requests===0&&S.ref_updates===0,"fixture-only-scope");
need(same(H.pin(F.checker),S.checker)&&same(H.pin(F["expected-result"]),S.expected_result)&&same(H.pin(F.reproducer),S.reproducer),"exact-reproduction-controls");
if(mode.startsWith("record:")){const r=mode.slice(7);need(Object.hasOwn(F,r),"requested-role");return F[r];}
const result=new Function(F.checker)()(H,T,hierarchy,F),raw=JSON.stringify(result,null,2)+"\n";
need(raw===F["expected-result"]&&same(H.pin(raw),S.expected_result),"exact-complete-current-result");
need(result.conditions===1557&&result.qualified_JS_models.length===44&&result.current_Python===null,"exact-source-result-scope");
need(JSON.stringify(result.candidate)===JSON.stringify(S.candidate),"exact-detached-candidate");
if(mode==="source")return result;need(mode==="check","exact-mode");
return {schema:"p196.continuation144.reproduction.v1",status:"PASS_COMPLETE_CURRENT_SOURCE_AND_ACTUAL_ONLY",SOURCE:H.pin(SOURCEraw),package_conditions:checks.length,package_checks:checks,source_conditions:result.conditions,qualified_JS_models:result.qualified_JS_models.length,complete_records:S.records.length,complete_record_bytes:total,complete_external_records:externalRoles.length,candidate:S.candidate,result_identity:H.pin(raw),profiles:S.profiles,cases_each:36,total_required_current_cases:144,current_Python:null,actual_owned_cases:null,fixture_body_changes:0,production_body_changes:0,production_DATA:null,production_authority:null,current_ownership:null,native_acceptance:false,original_endpoint_requests:0,ref_updates:0,qualification:"Source/actual-tree replay only. Root retains independent review and activation; only future actual reports can establish current144 execution."};
};