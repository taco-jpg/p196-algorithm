function checkReports(I,R,Checks,H,Bindings,groups=I.module_keys){
 const out={},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const g of groups){
  const xs=[],C=(n,v)=>xs.push({name:n,pass:v===true}),E=(n,a,b)=>C(n,eq(a,b)),m=I.modules[g],r=R[g];
  E("standard schema",r.schema,"p196-independent-source-api-review-v1");E("source pass native pending",r.status,"SOURCE_API_PASS_NATIVE_PENDING");E("module",r.module,m.module);E("endpoint order",r.endpoints,m.endpoints);
  E("actual reviewed source",r.reviewed_commit,I.source_commit);C("source SHA string",typeof r.reviewed_commit==="string"&&/^[0-9a-f]{40}$/.test(r.reviewed_commit));
  E("whole current tree",r.source_core_tree,JSON.parse(I.bodies["current-core-meta"]).tree.sha);
  E("independent current reviewer",r.reviewer_agent,"/root/verification_access");E("Root source author",r.source_author,"/root");C("distinct current authorship",r.reviewer_agent!==r.source_author);
  for(const role of ["source","audit"]){
   const commit=role==="source"?I.source_commit:I.audit_commit,p=H(I.bodies[g+"-"+role]);
   for(const alias of [role+"_origin_commit",role+"_origin"])E("strict "+alias,r[alias],commit);
   E(role+" nested exact commit",r[role].commit,commit);E(role+" exact path",r[role].path,m[role].path);
   E(role+" full pin",{bytes:r[role].bytes,sha256:r[role].sha256,git_blob:r[role].git_blob},p);
   E(role+" external path",r[role+"_path"],m[role].path);E(role+" origin path",r[role+"_origin_path"],m[role].path);
   E(role+" SHA alias",r[role+"_sha256"],p.sha256);E(role+" Git alias",r[role+"_git_blob"],p.git_blob);
  }
  E("trimmed endpoint-map representation",r.source_review_representation,"standard-endpoint-maps-trimmed");
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])E("complete "+k,r[k],m[k]);
  C("numeric imported count",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===m.endpoints.length);
  E("numeric full type count",r.full_type_count,m.endpoints.length);E("numeric full endpoint count",r.full_endpoint_count,m.endpoints.length);
  E("complete raw audit equality",r.full_expanded_audit_matches_public_type_byte_for_byte,true);
  for(const e of m.endpoints){E("full exact caller "+e,r.audit_callers[e],e+" "+m.argument_order[e].join(" "));E("raw type byte count "+e,r.complete_raw_type_bytes[e],H(m.raw_public_types[e]).bytes);}
  E("source import closure",r.lean_imports,m.imports);E("all compile-stage axiom prints",r.source_axiom_commands,m.endpoints);E("all imported axiom prints",r.audit_axiom_commands,m.endpoints);
  E("current independent group count",r.checks_passed,Checks.results[g].checks_passed);E("zero independent group failures",r.checks_failed,0);E("shared source checks counted once",r.shared_input_and_provenance_checks,Checks.results.common.checks_passed);E("complete packet checks",r.whole_review_packet_checks,Checks.checks_passed);
  E("no current blockers",r.blockers,[]);E("native acceptance false",r.native_acceptance,false);E("compiler unexecuted",r.lean_compiler_invoked,false);E("axiom observation absent",r.observed_axioms,null);
  E("whole reference count",r.whole_input_reference_count,I.whole_reference_count);E("whole reference bytes",r.whole_input_reference_bytes,I.whole_reference_bytes);
  E("exact serialized inputs pin",r.reproduction.input_pin,H(JSON.stringify(I,null,2)+"\n"));E("exact module group",r.reproduction.module_group,g);
  E("complete findings",r.findings.length,g==="obstruction"?12:7);
  C("no forbidden operations",Object.values(r.operations).every(x=>x===0));
  E("both resolved source findings disclosed",r.source_review_corrections.length,3);
  E("original unapproved source disclosed",r.superseded_source_commit,I.audit_commit);
  E("parent authorship disclosed",r.reviewer_participation.parent_authorship,true);
  E("limited preflight repair consultation disclosed",r.reviewer_participation.current_preflight_repair_suggestions,true);
  if(I.author_final){E("actual author final",r.author_final,I.author_final);E("separate shared author count",r.author_checks_separately_attributed,I.author_checks);E("author count not replayed",r.author_checker_executions,0);}
  if(g==="obstruction"){
   E("accepted only imported dependency",r.dependency_reviews.map(x=>x.module),["P196.Foundations.LychrelDigitSums"]);
  }else{
   E("exact two dependencies",r.dependency_reviews.length,2);
   const p=r.dependency_reviews.find(x=>x.module==="P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming"),o=r.dependency_reviews.find(x=>x.module===I.modules.obstruction.module);
   E("parent external independent report",p.report.commit,I.parent.genuine_commit);E("parent exact report path",p.report.path,I.parent.genuine_path);
   E("parent complete report pin",{bytes:p.report.bytes,sha256:p.report.sha256,git_blob:p.report.git_blob},H(I.bodies["parent-genuine"]));E("parent actual reviewed source",p.source_commit,I.parent.source_commit);
   E("parent original proof not self-reviewed",p.reviewer,I.parent.whole_genuine_author);
   E("new obstruction actual review commit",o.report.commit,Bindings.obstruction_report_commit);E("new obstruction actual report path",o.report.path,Bindings.obstruction_report_path);
   E("new obstruction full report pin",{bytes:o.report.bytes,sha256:o.report.sha256,git_blob:o.report.git_blob},H(JSON.stringify(R.obstruction,null,2)+"\n"));E("new obstruction actual source",o.source_commit,I.source_commit);
   E("both imported dependency statuses",r.dependency_reviews.map(x=>x.status),["SOURCE_API_PASS_NATIVE_PENDING","SOURCE_API_PASS_NATIVE_PENDING"]);
  }
  const bad=xs.filter(x=>!x.pass);out[g]={checks_passed:xs.length-bad.length,checks_failed:bad.length,checks:xs,failures:bad.map(x=>x.name)};
 }
 const all=Object.values(out).flatMap(x=>x.checks),bad=all.filter(x=>!x.pass);return {schema:"p196-two-module-standard-report-contract-checks-v1",groups:out,checks_passed:all.length-bad.length,checks_failed:bad.length,failures:bad.map(x=>x.name)};
}
