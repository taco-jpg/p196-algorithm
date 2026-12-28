
function checkReports(I,Reports,Checks,H,Bindings,selected=I.module_keys){
 const groups={},stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b);
 for(const g of selected){
  const list=[],C=(name,pass)=>list.push({name,pass:pass===true}),E=(n,a,b)=>C(n,eq(a,b)),R=Reports[g],M=I.modules[g],commit=I.source_commits[g];
  E("standard schema",R.schema,"p196-independent-source-api-review-v1");
  E("source pass native pending",R.status,"SOURCE_API_PASS_NATIVE_PENDING");
  E("whole exact module",R.module,M.module);E("whole endpoint order",R.endpoints,M.endpoints);
  E("actual reviewed snapshot",R.reviewed_commit,commit);
  C("snapshot actual SHA string",typeof R.reviewed_commit==="string"&&/^[0-9a-f]{40}$/.test(R.reviewed_commit));
  E("actual author final",R.author_final,I.author_finals[g]);C("author actual SHA string",typeof R.author_final==="string"&&/^[0-9a-f]{40}$/.test(R.author_final));
  E("independent reviewer",R.reviewer_agent,"/root/verification_access");C("reviewer is not source author",R.source_author!==R.reviewer_agent);
  E("actual core tree",R.source_core_tree,JSON.parse(I.bodies[g==="parent"?"parent-core-meta":"core-meta"]).tree.sha);
  for(const role of ["source","audit"]){
   const p=H(I.bodies[g+"-"+role]);
   for(const alias of role==="source"?["source_origin_commit","source_origin"]:["audit_origin_commit","audit_origin"])E("strict string alias "+alias,R[alias],commit);
   E(role+" nested commit",R[role].commit,commit);E(role+" path",R[role].path,M[role].path);
   E(role+" complete pin",{bytes:R[role].bytes,sha256:R[role].sha256,git_blob:R[role].git_blob},p);
   E(role+" external path alias",R[role+"_path"],M[role].path);E(role+" origin path alias",R[role+"_origin_path"],M[role].path);
   E(role+" SHA alias",R[role+"_sha256"],p.sha256);E(role+" Git alias",R[role+"_git_blob"],p.git_blob);
  }
  E("trimmed standard endpoint maps",R.source_review_representation,"standard-endpoint-maps-trimmed");
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])E("complete "+k,R[k],M[k]);
  C("numeric imported count",Number.isInteger(R.explicit_imported_types)&&R.explicit_imported_types===M.endpoints.length);
  E("full endpoint count",R.full_endpoint_count,M.endpoints.length);E("full type count",R.full_type_count,M.endpoints.length);
  E("whole expanded type equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte,true);
  for(const e of M.endpoints){
   E("literal full caller "+e,R.audit_callers[e],e+" "+M.argument_order[e].join(" "));
   E("declared raw type bytes "+e,R.complete_raw_type_bytes[e],H(M.raw_public_types[e]).bytes);
  }
  E("imports retained",R.lean_imports,M.imports||M.lean_imports);
  E("resolved source print endpoints",R.source_axiom_resolved_endpoints,M.endpoints);
  E("resolved source print namespace",R.source_axiom_namespace,M.module);
  E("current own check count",R.checks_passed,Checks.results[g].checks_passed);
  E("zero check failures",R.checks_failed,0);E("shared input count once",R.shared_input_and_provenance_checks,Checks.results.common.checks_passed);
  E("whole packet count",R.whole_review_packet_checks,Checks.checks_passed);
  E("no blocker",R.blockers,[]);E("no source correction",R.candidate_corrections,[]);
  E("native acceptance false",R.native_acceptance,false);E("compiler not invoked",R.lean_compiler_invoked,false);
  E("axioms not observed natively",R.observed_axioms,null);
  E("whole complete input count",R.whole_input_reference_count,I.whole_reference_count);
  E("whole input bytes",R.whole_input_reference_bytes,I.whole_reference_bytes);
  E("complete input bundle pin",R.reproduction.input_pin,H(JSON.stringify(I,null,2)+"\n"));
  E("module result group",R.reproduction.module_group,g);
  E("substantive mathematical findings",R.findings.length,{parent:14,bound:9,selector:7}[g]);
  E("author checks separate",R.author_checks_separately_attributed,g==="parent"?138:142);
  E("observer correction source unchanged",R.reviewer_corrections[0].source_changed,false);
  C("all operation counters zero",Object.values(R.operations).every(x=>x===0));
  if(g==="selector"){
    E("exact two prerequisite genuine reports",R.dependency_reviews.length,2);
    for(const k of ["parent","bound"]){
     const d=R.dependency_reviews.find(x=>x.module===I.modules[k].module),b=Bindings.prerequisite_reports[k];
     E("actual prerequisite report commit "+k,d.report.commit,Bindings.prerequisite_report_commit);
     E("actual prerequisite report path "+k,d.report.path,b.path);
     E("complete prerequisite report pin "+k,{bytes:d.report.bytes,sha256:d.report.sha256,git_blob:d.report.git_blob},H(JSON.stringify(Reports[k],null,2)+"\n"));
     E("same prerequisite source "+k,d.source_commit,I.source_commits[k]);
     E("prerequisite native pending "+k,d.status,"SOURCE_API_PASS_NATIVE_PENDING");
    }
  }else E("accepted foundational imports only",R.dependency_reviews.map(x=>x.module),M.imports||M.lean_imports);
  const failed=list.filter(x=>!x.pass);groups[g]={checks_passed:list.length-failed.length,checks_failed:failed.length,checks:list,failures:failed.map(x=>x.name)};
 }
 const all=Object.values(groups).flatMap(x=>x.checks),failed=all.filter(x=>!x.pass);return {schema:"p196-three-module-standard-report-contract-checks-v1",groups,checks_passed:all.length-failed.length,checks_failed:failed.length,failures:failed.map(x=>x.name)};
}
