return function(H, sourceRaw, candidateInputRaw) {
"use strict";
function need(ok, label){if(!ok)throw Error(label);}
function same(a,b){if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));}
function sha(x){return typeof x==="string"&&/^[0-9a-f]{40}$/.test(x)&&x!=="0".repeat(40);}
function pin(x){return x&&same(Object.keys(x).sort(),["bytes","git_blob","sha256"])&&Number.isSafeInteger(x.bytes)&&x.bytes>0&&sha(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256);}
function json(x){return JSON.stringify(x,null,2)+"\n";}
need(typeof sourceRaw==="string"&&typeof candidateInputRaw==="string","COMPLETE_INPUTS");
const source=JSON.parse(sourceRaw), rows={};
for(const r of source.records){need(!rows[r.role]&&typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity),"COMPLETE_RECORD "+r.role);rows[r.role]=r;}
need(source.schema==="p196.hosted-generation.N.source"&&source.status==="INERT_N_TREE_PENDING_REACHABLE_VERIFICATION_COMMIT","INERT_SOURCE_REQUIRED");
const constants=JSON.parse(rows["controller/constants.json"].complete_utf8), root=JSON.parse(rows["controller/root-execution.template.json"].complete_utf8);
const basis=JSON.parse(rows["evidence/current-candidate.json"].complete_utf8);
need(constants.candidate.commit===null&&constants.candidate.tree==="59bcad4272161dda842d21b1e0b1a3e2f0969d54"&&constants.candidate.expected_tracked_files===56437&&constants.candidate_actual===null,"INERT_N_TUPLE");
need(basis.head.commit==="332c6b3bf03e7abc263ce035c833d826a9c28042"&&basis.head.tree===constants.candidate.tree&&basis.derived_regular_files===56437,"ADOPTED_N_BASIS");
need(root.enabled===false&&root.source===null&&root.source_review===null&&root.main_before===null&&root.ownership_at_issue===null&&root.issued_at===null&&root.expires_at===null&&same(root.candidate,constants.candidate),"AUTHORITY_MUST_REMAIN_NULL");
const input=JSON.parse(candidateInputRaw);
need(input.schema==="p196.hosted-generation.N.candidate-publication-input.v1"&&input.status==="COMPLETE_SAME_TREE_VERIFICATION_ENVELOPE_PUBLICATION"&&same(input.adopted_N_root_receipt,rows["evidence/current-candidate.json"].identity)&&pin(input.root_publication_receipt),"ROOT_PUBLICATION_INPUT");
need(input.expected_tracked_files===56437&&input.native_acceptance===null&&input.generation_execution===null,"NO_ACCEPTANCE_TRANSFER");
need(typeof input.complete_commit_provider_utf8==="string"&&typeof input.complete_before_main_ref_provider_utf8==="string"&&typeof input.complete_published_ref_provider_utf8==="string","WHOLE_PROVIDER_INPUTS");
const commit=JSON.parse(input.complete_commit_provider_utf8), before=JSON.parse(input.complete_before_main_ref_provider_utf8), published=JSON.parse(input.complete_published_ref_provider_utf8);
need(sha(commit.sha)&&commit.tree&&commit.tree.sha===constants.candidate.tree&&Array.isArray(commit.parents)&&commit.parents.length===1&&sha(commit.parents[0].sha),"EXACT_N_TREE_SOLE_PARENT");
need(before.ref==="refs/heads/main"&&before.object&&before.object.type==="commit"&&before.object.sha===commit.parents[0].sha,"OBSERVED_PUBLISHED_MAIN_PARENT");
need(typeof published.ref==="string"&&/^refs\/heads\/[A-Za-z0-9._\/-]+$/.test(published.ref)&&published.object&&published.object.type==="commit"&&published.object.sha===commit.sha,"OBSERVED_SUCCESSFUL_REF_PUBLICATION");
need(commit.sha!==commit.parents[0].sha&&commit.sha!==basis.head.commit,"DISTINCT_VERIFICATION_ENVELOPE");
const pairs=[];
function replace(role,value){const prior=rows[role], afterRaw=json(value), after={role,identity:H.pin(afterRaw),complete_utf8:afterRaw};pairs.push({role,before:prior,after});rows[role]=after;source.records[source.records.findIndex(r=>r.role===role)]=after;}
constants.candidate={commit:commit.sha,tree:constants.candidate.tree,expected_tracked_files:56437};
constants.candidate_actual=H.pin(candidateInputRaw);root.candidate=constants.candidate;
replace("controller/constants.json",constants);replace("controller/root-execution.template.json",root);
const proof={role:"evidence/current-verification-candidate.json",identity:H.pin(candidateInputRaw),complete_utf8:candidateInputRaw};
source.records.push(proof);source.status="BOUND_N_VERIFICATION_CANDIDATE_PENDING_ROOT_SOURCE_AND_EXECUTION_APPROVAL";
source.candidate_binding={input:proof.identity,observed_ref:published.ref,candidate:constants.candidate,original_N:basis.head,root_publication_receipt:input.root_publication_receipt,raw_commit_object_authenticated:false,provider_metadata_only:true};
source.execution=null;source.activation=null;source.native_acceptance=null;
const output=json(source), indexRaw=json({schema:"p196.hosted-generation.N.index",source:H.pin(output),records:source.records.map(r=>({role:r.role,identity:r.identity,storage:"complete_utf8 in SOURCE"})),candidate:constants.candidate,execution:null,activation:null,native_acceptance:null});
const pairRaw=json({schema:"p196.hosted-generation.N.candidate-binding-correspondence",status:"SOURCE_ONLY_NO_EXECUTION_AUTHORITY",predecessor:H.pin(sourceRaw),successor:H.pin(output),pairs,added_record:proof,authority_fields_unchanged_and_null:true,complete_source_before:sourceRaw,complete_source_after:output});
return {source:{raw:output,identity:H.pin(output)},index:{raw:indexRaw,identity:H.pin(indexRaw)},correspondence:{raw:pairRaw,identity:H.pin(pairRaw)},candidate:constants.candidate,root_execution:null,activation:null,native_acceptance:null};
};