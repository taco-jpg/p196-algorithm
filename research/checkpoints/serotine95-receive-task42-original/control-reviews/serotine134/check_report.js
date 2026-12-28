function checkReport(I,R,S,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:pass===true}),norm=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x),eq=(n,a,b)=>ok(n,norm(a)===norm(b));
 const map=Object.fromEntries(I.references.map(x=>[x.alias,x])),j=k=>JSON.parse(map[k].text),B=j("current/binding/ACTUAL_SOURCE_BINDING.json"),K=j("current/binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),C=j("current/cases/run-52305013482/CASE.json");
 for(const key of K.required_report_fields)ok("required current report field "+key,Object.prototype.hasOwnProperty.call(R,key));
 eq("exact current report schema",R.schema,K.report_schema);eq("current control PASS",R.status,"PASS");
 eq("exact actual source",R.source_commit,B.source_commit);eq("actual binding",R.binding_commit,I.binding_commit);eq("actual author final",R.author_final,I.author_final);
 eq("actual source tree",R.source_tree,B.source_tree);eq("actual source subtree",R.source_subtree,B.source_subtree);eq("exact control prefix",R.source_prefix,I.source_prefix);
 eq("independent reviewer",R.reviewer,"Serotine134 /root/verification_access");ok("current source author excluded",R.reviewer!==K.author);eq("source author disclosure",R.source_author,K.author);
 eq("current fresh check counts",[R.checks_passed,R.checks_failed],[S.checks_passed,S.checks_failed]);ok("fresh current zero failures",R.checks_passed>0&&R.checks_failed===0);
 for(const [key,path] of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]]){
  eq("required current "+key+" SHA",R[key+"_sha256"],H(map["current/"+path].text).sha256);eq("complete current "+key+" pin",R.current_pins[key],B[key+"_pin"]);
 }
 eq("bound control metadata pin",R.current_pins.bound_contract,map["current/binding/CONTROL_REVIEW_CONTRACT_BOUND.json"].pin);
 eq("actual binding metadata pin",R.current_pins.actual_source_binding,map["current/binding/ACTUAL_SOURCE_BINDING.json"].pin);
 eq("current exact original",R.original,C.original);eq("archive latch",R.archive_latch,C.archive_latch);eq("original/parser closed",[R.original_terminal_latch,R.saved_parser_latch],["CLOSED_SPENT1","CLOSED_SPENT1"]);
 eq("wrapper and generic qualification",R.original_parser_entry_accounting,C.original_parser_entry_accounting);
 eq("exact complete accepted types",R.full_type_inventory,C.providers[0].full_type);
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])eq("eight complete "+k,Object.keys(R.full_type_inventory[k]).length,8);
 eq("source original authority",R.source_authority,C.providers[0].source_authority);eq("audit original authority",R.audit_authority,C.providers[0].audit_authority);
 eq("current genuine report authority",R.genuine_source_review,j("external/result").accepted_authority[0].source_review);
 eq("complete limits",R.limits,C.limits);eq("derived exact nonshared cap",R.derived_selected_exact_nonshared_bytes,S.selected_exact_member_bytes);
 eq("reconstructed three receipt pins",R.stage_record_pins,S.stage_record_pins);
 eq("six freeze fields",R.activation_fields,B.activation_fields);eq("two required non-author controls",R.required_current_reports,2);
 eq("complete input counts",[R.reference_count,R.reference_bytes],[I.reference_count,I.reference_bytes]);
 eq("findings count",R.findings_count,R.findings.length);ok("all required finding scopes covered",R.findings.length>=K.required_findings.length);
 for(const f of R.findings)ok("bound finding "+f.id,typeof f.finding==="string"&&f.finding.length>80&&f.evidence.length>0&&f.evidence.every(x=>map[x]));
 eq("author evidence not rerun",R.author_checks_attribution.reexecuted,false);eq("author evidence count",[R.author_checks_attribution.current_source_checks,R.author_checks_attribution.returned_checks],[407,448]);
 eq("prior controls not rerun",R.prior_control.reexecuted,false);eq("prior exact receiver",R.prior_control.source_commit,j("metadata/baseline-control").source_commit);
 ok("participation disclosure",R.reviewer_participation.includes("Native117")&&R.reviewer_participation.includes("Task42")&&R.reviewer_participation.includes("historical"));
 eq("reviewer observer correction disclosed",[R.reviewer_corrections.initial_checks_passed,R.reviewer_corrections.initial_checks_failed,R.reviewer_corrections.candidate_changes],[762,63,0]);
 for(const key of ["author_suite_executions","prior_control_suite_executions","source_proof_replays","scalar_census_runs","original_requests","original_log_reads","parser_invocations","archive_requests","opaque_body_reads","receiver_invocations","validator_invocations","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])eq("no "+key,R.operations[key],0);
 for(const key of ["retention_performed","ready_to_activate"])eq("not asserted "+key,R[key],false);
 ok("future custody qualification",R.qualification.includes("one future archive acquisition")&&R.qualification.includes("8c44"));
 eq("checker filename",R.reproduction.checker_file,"check_control.js");eq("entrypoint",R.reproduction.entrypoint,"reproduce.mjs");eq("complete input boundary",R.reproduction.input_boundary,I.input_boundary);
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-task42-receiver-report-contract-checks-v1",source_commit:I.source_commit,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks};
}
