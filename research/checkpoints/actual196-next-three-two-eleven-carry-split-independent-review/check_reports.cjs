"use strict";
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function run(reports,input,apis,H){
 const checks=[];function ck(n,v){checks.push({name:n,ok:!!v});}function eq(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
 ck("three standard per-module reports",Object.keys(reports).length===3);
 for(const u of input.modules){
  const short=u.module.split(".").pop(),R=reports[short+"/COMBINED_REVIEW.json"],A=apis[u.module],eps=A.public_names;
  ck(short+" standard schema",R.schema==="p196-independent-source-api-review-v1");
  ck(short+" pending-native status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false);
  ck(short+" exact module/endpoints",R.module===u.module&&eq(R.endpoints,eps));
  ck(short+" exact reviewed current source",R.reviewed_commit===input.current_source_commit);
  ck(short+" no blockers/failed checks",eq(R.blockers,[])&&R.checks_failed===0&&Number.isInteger(R.checks_passed)&&R.checks_passed>0);
  ck(short+" explicit provenance disclosure",R.repair_author==="Root95"&&R.prior_participation_disclosure.includes("reviewer authored")&&R.review_scope.includes("prior whole-module mathematical review reused"));
  for(const [role,rec] of [["source",u.after],["audit",u.audit]]){
   const keys=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   const vals=keys.filter(k=>k in R).map(k=>R[k]);if("commit"in R[role])vals.push(R[role].commit);
   ck(short+" "+role+" exact SHA-string origin aliases",vals.length>0&&vals.every(v=>typeof v==="string"&&v===rec.ref));
   ck(short+" "+role+" exact path",R[role].path===rec.path);
   ck(short+" "+role+" full byte/SHA pins",R[role].bytes===rec.hash.bytes&&R[role].sha256===rec.hash.sha256);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>k in R[role]).map(k=>R[role][k]);
   ck(short+" "+role+" all Git aliases",blobs.length>0&&blobs.every(x=>x===rec.hash.git_blob));
  }
  ck(short+" explicit full-audit equality",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
   ck(short+" complete map "+k,R[k]&&typeof R[k]==="object"&&!Array.isArray(R[k])&&eq(Object.keys(R[k]).sort(),eps.slice().sort()));
   ck(short+" exact map values "+k,eq(R[k],A[k]));
  }
  ck(short+" numeric imported count",Number.isInteger(R.explicit_imported_types)&&R.explicit_imported_types===eps.length);
  ck(short+" numeric full type count",Number.isInteger(R.full_type_count)&&R.full_type_count===eps.length);
  ck(short+" numeric full endpoint count",Number.isInteger(R.full_endpoint_count)&&R.full_endpoint_count===eps.length);
  ck(short+" all exact caller counts",eq(R.explicit_argument_counts,A.explicit_argument_counts));
  ck(short+" all exact caller vectors",eq(R.argument_order,A.argument_order)&&eq(R.calls,A.calls));
  ck(short+" exact historical genuine",R.prior_whole_module_review.commit===u.prior_genuine.ref&&R.prior_whole_module_review.path===u.prior_genuine.path&&R.prior_whole_module_review.git_blob===u.prior_genuine.hash.git_blob&&R.prior_whole_module_review.reused_without_replay===true);
  ck(short+" separate author108",R.separate_author_evidence.checks_passed===108&&R.separate_author_evidence.not_added_to_independent_count===true&&R.separate_author_evidence.reproduced_by_this_reviewer===false);
  ck(short+" all findings passed",R.findings.length===12&&R.findings.every(x=>x.status==="PASS"));
  ck(short+" zero forbidden operations",Object.values(R.prohibited_operations).every(x=>x===0));
  for(const n of eps)ck(short+" complete source/audit type "+n,R.raw_public_types[n].trim()===R.full_public_types[n]&&R.raw_expanded_types[n].trim()===R.full_expanded_types[n]&&R.full_public_types[n]===R.full_expanded_types[n]);
 }
 const failed=checks.filter(c=>!c.ok);return {passed:checks.length-failed.length,failed:failed.length,checks};
}
module.exports={run};
