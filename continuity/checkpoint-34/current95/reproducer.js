return function reproduce(H,SOURCEraw,externalRawByExactRole,mode){
"use strict";
if(externalRawByExactRole===undefined)externalRawByExactRole={};if(mode===undefined)mode="check";
const P=JSON.parse(SOURCEraw),checks=[];function need(v,k){if(v!==true)throw Error(k);checks.push(k);}
const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
const eq=(a,b)=>canonical(a)===canonical(b);
need(P.schema==="p196.current95-artifact-custody.SOURCE.v1"&&P.status==="REVIEWABLE_INERT_DATA_ONLY_SOURCE","EXACT_SOURCE_DOMAIN");
need(Array.isArray(P.records)&&P.records.length===23&&P.inline_records===20&&P.external_records===3,"EXACT_COMPLETE_RECORD_COUNTS");
const F={};let total=0,inline=0,external=0;const externalRoles=[];
for(const r of P.records){
 need(typeof r.role==="string"&&!Object.hasOwn(F,r.role),"UNIQUE_ROLE:"+r.role);
 let raw;if(r.delivery==="inline"){raw=r.complete_utf8;inline++;}
 else {need(r.delivery==="whole-immutable-Git-blob"&&r.complete_utf8===undefined,"EXACT_EXTERNAL_DELIVERY:"+r.role);raw=externalRawByExactRole[r.role];external++;externalRoles.push(r.role);}
 need(typeof raw==="string"&&eq(H.pin(raw),r.identity),"COMPLETE_WHOLE_ROLE:"+r.role);F[r.role]=raw;total+=r.identity.bytes;
}
need(eq(Object.keys(externalRawByExactRole).sort(),externalRoles.sort()),"EXACT_THREE_EXTERNAL_ROLES");
need(inline===20&&external===3&&total===P.complete_record_bytes&&eq(P.required_roles,P.records.map(r=>r.role)),"COMPLETE_DOMAIN_AND_BYTE_ACCOUNTING");
need(eq(H.pin(F["source-checker.js"]),P.checker)&&eq(H.pin(F["source-result.json"]),P.expected_source_result)&&eq(H.pin(F["reproducer.js"]),P.reproducer),"EXACT_CHECKER_RESULT_REPRODUCER");
for(const r of P.runtime_files)need(eq(H.pin(F[r.path]),r.identity),"EXACT_SELECTED_RUNTIME_FILE:"+r.path);
for(const key of["Root_INPUT","actual_ci_commit","actual_ci_tree","actual_ci_parent","actual_ref_update","actual_custody_commit","current_owner","native_input_authority","production_INPUT","production_DATA","current_Python"])need(P[key]===null,"NO_UNOBSERVED_CREDIT:"+key);
need(P.original_endpoint_requests===0&&P.ref_updates===0&&P.native_acceptance===false&&P.private_restore===false,"INERT_SOURCE_ONLY");
need(P.original.artifact_id===18321537133&&P.original.bytes===39730247&&P.unchanged_manifest_cap===100663296,"EXACT_ORIGINAL_AND_UNCHANGED_CAP");
if(mode.startsWith("record:")){const role=mode.slice(7);need(Object.hasOwn(F,role),"REQUESTED_EXACT_ROLE");return F[role];}
if(mode==="generate")return new Function(F["renderer.js"])()(H,F["file-map.json"],F["bootstrap.py"],F["configuration.json"],null);
const source=new Function(F["source-checker.js"])()(H,F),resultRaw=JSON.stringify(source,null,2)+"\n";
need(resultRaw===F["source-result.json"]&&eq(H.pin(resultRaw),P.expected_source_result),"BYTE_IDENTICAL_COMPLETE_SOURCE_RESULT");
need(source.conditions===315&&source.qualified_JavaScript_models.length===36&&source.owned_Python_actual===null,"EXACT_STATIC_AND_MODEL_SCOPE");
if(mode==="source")return source;need(mode==="check","EXACT_REPRODUCTION_MODE");
return {schema:"p196.current95-artifact-custody.reproduction.v1",status:"PASS_COMPLETE_SOURCE_STATIC_AND_RENDER_MODELS_ONLY",SOURCE:H.pin(SOURCEraw),package_conditions:checks.length,package_checks:checks,
 complete_records:23,inline_records:20,external_records:3,complete_record_bytes:total,source_conditions:source.conditions,source_result:H.pin(resultRaw),
 changed_current_functions:38,literal_prior_function_credit:0,bootstrap_inverse_spans:15,qualified_JavaScript_models:36,owned_Python_cases:32,current_Python:null,
 original:source.original,archive_parts:10,max_part_bytes:4194304,complete_zip_bytes:39730247,all_original_members_preservation_required:true,
 exact_current_Root_INPUT:null,actual_current_ci:null,actual_current_custody:null,actual_composed_ledger:null,normalized_standalone_blob_hosted:false,
 original_endpoint_requests:0,ref_updates:0,current_owner:null,native_input_authority:null,production_INPUT:null,production_DATA:null,native_acceptance:false,
 qualification:"Whole SOURCE replay only. Prior actual20 and52 records retain their original identities. The new32 Python cases must pass in the exact current job before the original ZIP is requested, and complete custody must then be inspected separately."};
};