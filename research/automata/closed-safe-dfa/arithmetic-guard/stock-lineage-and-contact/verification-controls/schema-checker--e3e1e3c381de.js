function checkObserver30Schema(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const S=d.schema,P=d.plan,R=d.results;
 eq("schema expected plan",S.expected_plan,d.planPin);eq("current entry point",S.entry_point,"observeOriginalGuard30(planRaw, input, readMember)");
 eq("current input schema",S.input.schema,"P196_GUARD30_ORIGINAL_RESULT_INPUT_V1");eq("current output schema",S.output.schema,"P196_GUARD30_RESULT_OBSERVER_REPORT_V1");
 eq("live custody modes",S.input.custody_mode,["COMPLETE_ORIGINAL_BYTES","ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED"]);
 eq("JSON bound inherited",S.input.json_member_limit,8388608);eq("unchanged47 scope",S.unchanged_scope.composite_provider_count,47);
 eq("unchanged38 omission count",S.unchanged_scope.old38_omission_payloads,38);eq("unchanged38 payload bytes",S.unchanged_scope.old38_payload_bytes,20377817);
 eq("later full object count",S.inherited_saved_scope.fully_emitted_saved_objects,9);eq("later full object bytes",S.inherited_saved_scope.fully_emitted_saved_object_bytes,4574784);
 eq("current14/82/65 schema",[S.inherited_saved_scope.new_source_targets,S.inherited_saved_scope.full_public_types,S.inherited_saved_scope.ordered_audits],[14,82,65]);
 eq("schema exact941 context",S.added_scope.current_consumption_context,P.current_consumption_context);eq("schema941 count",S.added_scope.excluded_source_count,941);
 eq("schema current source0",S.added_scope.current_source0,P.targets[0].source);eq("schema thirteen literal targets",S.added_scope.unchanged_remaining_sources,13);
 eq("no invented prior29 output",S.added_scope.prior29_original_authority_bytes_emitted,false);eq("no prior29 credit",S.added_scope.prior29_new_object_credit,0);eq("no prior29 reobservation",S.added_scope.prior29_reobservation,0);
 eq("exact five current evidence locations",S.added_scope.current_snapshot_paths,["MANIFEST.json","AUTHORITY.json","INPUTS_VERIFIED.json","BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json"]);
 for(const status of S.output.current_input_failure)ck("actual fail-closed branch "+status,d.source.raw.includes('done("'+status+'",false)'));
 eq("no author actual result execution",S.execution.actual_result_observer_calls_by_author,0);
 eq("test source is unchanged current source",R.source,d.source.pin);eq("test plan is unchanged current plan",R.plan,d.planPin);eq("exact saved fixture adapter",R.fixture,d.fixture.pin);
 eq("retained parent fixture",R.parent_fixture,d.parentApi.synthetic.fixture);
 eq("four cases only",R.cases.length,4);eq("four passed",R.passed,4);eq("zero failed",R.failed,0);
 eq("no actual result fixture",R.actual_evidence_used,false);eq("no source/provider/type/endpoint action",R.source_provider_type_or_endpoint_execution,0);eq("prior seven cases not replayed",R.prior_seven_scenarios_reexecuted,false);
 eq("exact case list",R.cases.map(c=>c.name),["current_all_pass","wrong941_context","missing_batch_latest29","rejected266a_source0"]);
 for(const c of R.cases){eq("author case result "+c.name,c.pass,true);eq("actual input bytes read "+c.name,c.current_input_record_read,true);eq("fixture-only expected plan substitution "+c.name,c.fixture_only_expected_plan_rebind,true);eq("no actual data "+c.name,c.actual_evidence_used,false);eq("no subject execution "+c.name,c.source_provider_type_or_endpoint_execution,0);
  if(c.name==="current_all_pass"){eq("complete synthetic candidates",c.adoptable_count,14);eq("positive fixture zero findings",c.findings,0);}else{eq("negative fixture no candidates "+c.name,c.adoptable_count,0);ck("negative fixture concrete finding "+c.name,c.findings>0);}
 }
 ck("fixture source-plan change limited to one literal",d.fixture.raw.includes('if(source.split(old).length!==2)throw Error("Unique fixture-only expected plan binding")'));
 ck("fixture checks actual emitted controller dictionary",d.fixture.raw.includes('currentController.slice(start,end)')&&d.fixture.raw.includes('F.put("INPUTS_VERIFIED.json",JSON.parse(literal))'));
 return {schema:"P196_GUARD30_OBSERVER_SCHEMA_AND_AUTHOR_SYNTHETIC_BINDING_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),synthetic_cases_read:4,synthetic_cases_executed_by_peer:0,actual_observer_executions:0};
}
