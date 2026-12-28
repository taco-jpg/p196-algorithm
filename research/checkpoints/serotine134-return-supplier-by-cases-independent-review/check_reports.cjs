"use strict";
module.exports=function checkReports(input,reports,helpers,sourceResult){
 const checks=[],refs=new Map(input.references.map(r=>[r.id,r])),targets=[];
 function T(id){if(!refs.has(id))throw new Error("Missing "+id);return refs.get(id).text;}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function check(module,id,pass){checks.push({module,id,pass:pass===true});}
 for(const summary of sourceResult.summaries){
  const short=summary.short,r=reports[short],body=T("core/sources/"+short+".lean.txt"),audit=T("before/"+short+"/audit"),s=refs.get("core/sources/"+short+".lean.txt"),a=refs.get("before/"+short+"/audit"),api=JSON.parse(T("binding/binding/"+short+"/API_BINDINGS.json"));
  const decls=helpers.declarations(body).filter(d=>!d.private&&d.kind==="theorem"),endpoints=decls.map(d=>summary.module+"."+d.name),examples=helpers.auditExamples(audit);
  const target={module:summary.module,endpoints,source_review_schema:"p196-independent-source-api-review-v1",source_review_representation:"standard-endpoint-maps-trimmed",review_snapshot_commit:s.commit,source_origin_commit:s.commit,source_origin_path:s.path,source_bytes:s.pin.bytes,source_sha256:s.pin.sha256,source_git_blob:s.pin.git_blob,audit_origin_commit:a.commit,audit_origin_path:a.path,audit_bytes:a.pin.bytes,audit_sha256:a.pin.sha256,audit_git_blob:a.pin.git_blob,explicit_argument_counts:api.explicit_argument_counts,argument_order:api.argument_order};
  targets.push(target);
  check(short,"standard_schema",r.schema===target.source_review_schema);
  check(short,"source_only_status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
  check(short,"exact_module_endpoints",r.module===target.module&&eq(r.endpoints,endpoints));
  check(short,"actual_reviewed_snapshot",r.reviewed_commit===target.review_snapshot_commit);
  check(short,"current_checks",r.checks_failed===0&&r.checks_passed===sourceResult.groups[short].checks_passed&&sourceResult.groups[short].checks_failed===0);
  check(short,"blockers_empty",Array.isArray(r.blockers)&&r.blockers.length===0);
  check(short,"reviewer_distinct",r.reviewer==="/root/verification_access"&&r.source_author==="/root/native117_retry"&&r.independence.current_repair_authorship===false);
  for(const role of ["source","audit"]){
   const origin=role==="source"?s:a,aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   for(const field of aliases)check(short,role+"_alias:"+field,typeof r[field]==="string"&&r[field]===origin.commit);
   check(short,role+"_entry_commit",r[role].commit===origin.commit);
   check(short,role+"_full_path",r[role].path===origin.path);
   for(const field of ["bytes","sha256","git_blob"])check(short,role+"_pin:"+field,r[role][field]===origin.pin[field]);
  }
  check(short,"declared_byte_equality",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check(short,"trimmed_endpoint_maps",r.type_representation==="standard-endpoint-maps-trimmed"&&!Array.isArray(r.full_public_types)&&!Array.isArray(r.full_expanded_types));
  for(const field of ["full_type_count","full_endpoint_count","explicit_imported_types"])check(short,field,Number.isInteger(r[field])&&r[field]===endpoints.length);
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check(short,"exact_keys:"+field,eq(Object.keys(r[field]).sort(),[...endpoints].sort()));
  for(let i=0;i<endpoints.length;i++){
   const ep=endpoints[i],raw=decls[i].raw_type,expanded=examples[i].raw;
   check(short,"raw_public:"+ep,r.raw_public_types[ep]===raw);
   check(short,"raw_imported:"+ep,r.raw_expanded_types[ep]===expanded);
   check(short,"trimmed_public:"+ep,r.full_public_types[ep]===raw.trim());
   check(short,"trimmed_imported:"+ep,r.full_expanded_types[ep]===expanded.trim());
   check(short,"same_complete_types:"+ep,raw===expanded);
   check(short,"caller_count:"+ep,r.explicit_argument_counts[ep]===target.explicit_argument_counts[ep]);
   check(short,"caller_order:"+ep,eq(r.argument_order[ep],target.argument_order[ep]));
  }
  check(short,"author_current_final",r.author_final==="e5a725d8fbe9632729a78bf8335f685d234fbc43"&&r.author_binding==="f7d1384c69a16dc2e49cebdb87dbab0b39aefd6c");
  check(short,"historical_review_not_rerun",r.review_basis.historical_whole_genuine_reused===true&&r.review_basis.historical_genuine_reexecuted===false);
  check(short,"all_action_counters_zero",Object.values(r.action_counts).every(n=>n===0));
 }
 return{schema:"p196-standard-source-review-report-contract-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,targets,qualification:"Independent JavaScript checks of the STANDARD endpoint-map branch of the pinned source_review_contract.py; the candidate Python adapter is not executed."};
};
