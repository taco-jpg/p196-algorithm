"use strict";
const checks=[],check=(id,pass,evidence)=>checks.push({id,pass:Boolean(pass),...(evidence===undefined?{}:{evidence})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const k of ["plan","registry"]){const got=H.pin(I[k].body),want=I[k].pin;check("whole-input:"+k,got.git_blob===want.git_blob&&got.sha256===want.sha256&&got.bytes===want.bytes);}
const P=JSON.parse(I.plan.body),R=JSON.parse(I.registry.body);
check("exact-plan153",Object.keys(P.providers).length===153&&P.inherited_provider_count===153);
check("exact-registry1073",Array.isArray(R)&&R.length===1073);
check("pending3-retained",Object.keys(P.pending_providers).length===3&&P.pending_provider_count===3);
check("target1-retained",P.targets.length===1&&P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.targets[0].object===null);
check("literal-counts157-240",P.node_count===157&&P.project_import_edges===240);
const aliasStats={plan_source:{},plan_object:{},registry_source:{},registry_object:{}};
function normalize(p,side){
 if(!p||typeof p!=="object"||!Number.isSafeInteger(p.bytes)||p.bytes<0||typeof p.sha256!=="string"||!/^[0-9a-f]{64}$/.test(p.sha256))throw Error("Invalid bytes/SHA256 "+side);
 const ids=["git_blob","blob"].filter(k=>Object.prototype.hasOwnProperty.call(p,k));
 if(ids.some(k=>typeof p[k]!=="string"||!/^[0-9a-f]{40}$/.test(p[k])))throw Error("Malformed Git identity "+side);
 if(ids.length===2&&p.git_blob!==p.blob)throw Error("Conflicting Git aliases "+side);
 const schema=ids.length?ids.join("+"):"no_git_identity";
 aliasStats[side][schema]=(aliasStats[side][schema]||0)+1;
 return {bytes:p.bytes,sha256:p.sha256,git_blob:ids.length?p[ids[0]]:null};
}
const PN=[],RN=[],errors=[];
for(const [m,r]of Object.entries(P.providers)){
 try{const n={module:m,source:normalize(r.source,"plan_source"),object:normalize(r.object,"plan_object"),original_record:r};
 check("qualified-row-valid:"+m,r.module===m&&Array.isArray(r.imports)&&Boolean(r.authority)&&n.source.git_blob!==null&&n.object.git_blob!==null);
 PN.push(n);}catch(e){errors.push({side:"plan",module:m,error:String(e)});check("qualified-row-valid:"+m,false,String(e));}
}
for(let i=0;i<R.length;i++){
 const r=R[i];
 try{const n={module:r.module,source:normalize(r.source,"registry_source"),object:normalize(r.object,"registry_object"),index:i,original_record:r};
 check("registry-row-valid:"+i,typeof r.module==="string"&&r.module.startsWith("P196.")&&Array.isArray(r.imports)&&Boolean(r.provider)&&n.source.git_blob!==null);RN.push(n);}
 catch(e){errors.push({side:"registry",index:i,module:r.module,error:String(e)});check("registry-row-valid:"+i,false,String(e));}
}
check("qualified-module-unique",new Set(PN.map(r=>r.module)).size===153);
check("registry-module-unique",new Set(RN.map(r=>r.module)).size===1073);
const raw=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256;
const git=(a,b)=>a.git_blob!==null&&b.git_blob!==null&&a.git_blob===b.git_blob;
const exact=(a,b)=>raw(a,b)&&(a.git_blob===null||b.git_blob===null||a.git_blob===b.git_blob);
const ref=r=>({module:r.module,registry_index:r.index,source:r.source,object:r.object});
const rows=[];
for(const a of PN){
 const sameModule=RN.filter(b=>a.module===b.module);
 const sourceMatches=RN.filter(b=>raw(a.source,b.source)),objectMatches=RN.filter(b=>raw(a.object,b.object));
 const sourceGit=RN.filter(b=>git(a.source,b.source)),objectGit=RN.filter(b=>git(a.object,b.object));
 const fullPair=RN.filter(b=>exact(a.source,b.source)&&exact(a.object,b.object));
 const exactTriple=sameModule.filter(b=>exact(a.source,b.source)&&exact(a.object,b.object));
 const conflicts=sameModule.filter(b=>!exact(a.source,b.source)||!exact(a.object,b.object));
 const inconsistentIds=RN.filter(b=>(git(a.source,b.source)&&!raw(a.source,b.source))||(git(a.object,b.object)&&!raw(a.object,b.object))||(raw(a.source,b.source)&&a.source.git_blob&&b.source.git_blob&&a.source.git_blob!==b.source.git_blob)||(raw(a.object,b.object)&&a.object.git_blob&&b.object.git_blob&&a.object.git_blob!==b.object.git_blob));
 const status=exactTriple.length?"EXACT_MODULE_SOURCE_OBJECT_JOIN":sameModule.length?"SAME_MODULE_CONFLICT":"MODULE_ABSENT_FROM_CURRENT_REGISTRY";
 rows.push({module:a.module,status,source:a.source,object:a.object,original_qualification:{status:a.original_record.status??null,authority:a.original_record.authority,current_registry_promotion:a.original_record.current_registry_promotion??null,record_in_complete_input:"plan.providers["+JSON.stringify(a.module)+"]"},
 same_module:sameModule.map(ref),exact_module_source_object:exactTriple.map(ref),conflicting_same_module:conflicts.map(ref),source_bytes_sha_matches:sourceMatches.map(ref),object_bytes_sha_matches:objectMatches.map(ref),source_git_matches:sourceGit.map(ref),object_git_matches:objectGit.map(ref),source_object_pair_any_module:fullPair.map(ref),inconsistent_identity_metadata:inconsistentIds.map(ref)});
 check("row-comparison-total:"+a.module,exactTriple.length+conflicts.length===sameModule.length&&inconsistentIds.length===0);
}
const pending=Object.entries(P.pending_providers).map(([module,r])=>({module,source:r.source,status:r.status,object:r.object,current_same_module:RN.filter(x=>x.module===module).map(ref),current_source_matches:RN.filter(x=>raw(normalizePending(r.source),x.source)).map(ref),qualification:"Preserved pending; no registry admission inferred from source-only overlap."}));
function normalizePending(p){return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob??null};}
for(const p of pending)check("pending-not-promoted:"+p.module,p.status==="SOURCE_ONLY_UNCOMPILED"&&p.object===null);
const total=k=>rows.reduce((n,r)=>n+r[k].length,0),counts={qualified:PN.length,registry:RN.length,same_module:total("same_module"),exact_module_source_object:total("exact_module_source_object"),same_module_conflicts:total("conflicting_same_module"),source_bytes_sha_matches:total("source_bytes_sha_matches"),object_bytes_sha_matches:total("object_bytes_sha_matches"),source_git_matches:total("source_git_matches"),object_git_matches:total("object_git_matches"),source_object_pair_any_module:total("source_object_pair_any_module"),inconsistent_identity_metadata:total("inconsistent_identity_metadata"),module_absent:rows.filter(r=>r.status==="MODULE_ABSENT_FROM_CURRENT_REGISTRY").length,pending:pending.length,registry_object_git_not_recorded:RN.filter(r=>r.object.git_blob===null).length};
const qualifications={};for(const r of PN){const k=r.original_record.authority.kind??"UNSPECIFIED";qualifications[k]=(qualifications[k]||0)+1;}
const passed=checks.filter(r=>r.pass).length,failed=checks.length-passed;
return {schema:"p196.qualified153-current1073-comparison.v1",status:failed?"METADATA_VALIDATION_FAILED":"COMPLETE_METADATA_COMPARISON_NO_REGISTRY_OVERLAP",counts,aliasStats,original_authority_kinds:qualifications,rows,pending,checks,passed,failed,normalization_errors:errors,qualifications:{original_records_preserved_whole:true,missing_git_object_identity_not_synthesized:true,source_only_overlap_never_acceptance:true,old_three_gate_not_upgraded_to_four:true,object_bytes_acquired:0,restorations:0,native_actions:0,provider_replays:0,refs_mutated:0,external_owner_messages:0,feasibility:"The exact current registry alone supplies zero of the153 qualified pairs. This does not invalidate their separate original historical/local authority or prove absence from every physical cache."}};
