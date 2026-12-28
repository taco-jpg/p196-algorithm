function checkA0IndependentPreparationSource(input,U){
 const checks=[],req=(v,n)=>{if(!v)throw Error(n);checks.push(n);},hash=w=>{req(w&&typeof w.body==="string","Complete source wrapper");const r=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(r,w.record,"Whole preparation source");return r;};
 req(input.schema==="p196-a0-consumer25-independent-preparation-source-input-v1","Exact source-input schema");
 const roles=["part1","part2","checker","input_template","contract","recipe","history","utility"];
 req(Object.keys(input.files).sort().join("|")===roles.sort().join("|"),"Complete eight-role source input");
 for(const w of Object.values(input.files))hash(w);
 const s=input.files.checker.body,t=JSON.parse(input.files.input_template.body),c=JSON.parse(input.files.contract.body),r=JSON.parse(input.files.recipe.body),h=JSON.parse(input.files.history.body);
 req(s===input.files.part1.body+"\n"+input.files.part2.body+"\nfunction reviewA0Consumer25IndependentActual(input,U){return inspectA0IndependentOriginals(prepareA0IndependentReview(input,U));}\n","Complete source is exact two functions plus entry");
 const fn=Function(s+";return reviewA0Consumer25IndependentActual;")();req(typeof fn==="function","Source syntax constructs without invoking actual checker");
 req(!/\b(?:fetch|eval|XMLHttpRequest)\s*\(|tools\.|exec_command|subprocess|spawn_agent/.test(s),"Pure source has no provider/native/executor delegation");
 req(!/verifyA0Consumer25Actual\s*\(|verifyA0Consumer25Runtime408Outer\s*\(|decodeA0Consumer25BindingValidationOriginals\s*\(/.test(s),"No original Root reader or decoder invocation");
 req(t.schema==="p196-a0-consumer25-independent-actual-input-v1"&&t.status==="SOURCE_PREPARED_CURRENT_ORIGINALS_UNBOUND_ACTUAL_UNINVOKED","Explicit uninvoked preparation template");
 req(t.expected_execution===null,"Current execution NULL");
 req(Object.keys(t.actual).length===5&&Object.values(t.actual).every(v=>v===null),"All five current whole wrappers NULL");
 req(Object.keys(t.expected_records).length===14&&Object.values(t.expected_records).every(v=>v===null),"All fourteen current record slots NULL");
 U.assertIdentity(t.source_checker,input.files.checker.record,"Template selects exact checker");req(t.source_entry==="reviewA0Consumer25IndependentActual","Exact actual entry name");
 for(const [name,w]of Object.entries(t.fixed_sources)){hash(w);req(s.includes(w.record.computed_git_blob),"Fixed source identity is literal in checker "+name);}
 const nt=JSON.parse(t.fixed_sources.native_template.body),ot=JSON.parse(t.fixed_sources.outer_template.body),scope=JSON.parse(nt.fixed_scope.body),row=scope.targets[0];
 req(Object.keys(nt.external_expected).length===22&&Object.values(nt.external_expected).every(v=>v===null)&&Object.keys(nt.raw_files).length===0,"Unchanged native22 NULL fields and empty originals");
 for(const f of row.full_statements){req(nt.fixed_target_source.body.split(f.public_header+" := by").length===2,"Complete source type retained "+f.endpoint);req(nt.fixed_target_audit.body.split(f.full_block).length===2,"Complete imported caller retained "+f.endpoint);}
 req(row.full_statements.map(x=>x.explicit_arguments).join(",")==="13,12"&&row.primary_explicit_arguments===25,"Exact two full endpoints and25 arguments");
 req(c.raw_members.length===24&&new Set(c.raw_members).size===24&&c.separate_members.length===2,"Contract exact24 plus2 member set");
 req(scope.stage_order.map(x=>x.kind).join(",")==="compile,audit,replay","Official original compile-audit-replay order");
 req(scope.counts.accepted_context_objects===39&&scope.counts.accepted_context_files===78&&scope.counts.initial_context_objects===39&&scope.counts.initial_context_files===80&&scope.counts.final_context_objects===40&&scope.counts.final_context_files===81,"Exact strict39/78 to39/80 to40/81");
 req(scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&scope.limits.active_stop_headroom_seconds===0.2&&scope.limits.sampled_rss_bytes===3221225472&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.cleanup_wall_seconds===5,"Literal finite process envelope");
 req(scope.prior_native_costs.attempts===0&&scope.prior_native_costs.active_seconds===0,"Consumer prior0");
 req(scope.direct_input_count===117&&Object.keys(scope.accepted_sidecar_custody).length===38,"Protected117th original and38 separate sidecars");
 req(c.materialization_fields.join(",")==="input_root,runtime_root,custody_files","Exact A0 materialization shape");
 req(Object.values(c.actions).every(v=>v===0)&&r.actual_invocations===0,"No current/old actual, native or source-gate invocation claim");
 for(const marker of [
  "Independent full-success input","Only genuine complete SUCCESS enters this independent admission gate",
  "Exact22 external native bridge","Native binding protects whole117th original","Root-announced sole LOG and existing generic extraction unchanged",
  "Whole original native bytes ","Same genuine bytes as saved decoder ","Whole separate bytes ",
  "Exact39 pairs plus38 separate sidecars plus117th validation","Original start/result ","Exact current-only command ",
  "Only current consumer stage ","Same exact compiled object ","Original binary64 remaining subtraction ","Original binary64 cumulative update ",
  "Complete source and imported-audit axiom maps agree","No accepted dependency native work, sidecar installation or canonical ledger",
  "All accepted39 epochs unchanged through official replay ","Exact complete types and full imported callers",
  "Measured cumulative child CPU within180","runtime_original_record","object_payload_locally_acquired:false",
  "lossless_original_number_tokens:numericTokens","source_and_audit_bodies_authenticated:true"
 ])req(s.includes(marker),"Meaningful independent interface predicate: "+marker);
 req(c.output.status==="INDEPENDENT_ADMITTED_A0_CONSUMER25_TWO_FULL_ENDPOINTS"&&c.output.object_payload_locally_acquired===false&&c.output.new_global_resolution===false,"Scoped future result and unheld binary qualification");
 req(r.required_root_handoff.includes("Whole saved native input/result")&&r.steps.some(x=>x.includes("sole authorized actual invocation")),"Recipe requires genuine complete saved wrappers and one later authorized invocation");
 req(h.runtime_reset.source_candidate_saved===false&&h.runtime_reset.source_candidate_hash_available===false&&h.runtime_reset.current_actual_invocations===0,"Lost unsealed construction remains honestly qualified");
 return {schema:"p196-a0-consumer25-independent-preparation-source-checks-v1",status:"PASS_SOURCE_PREPARATION_ONLY",checks,check_count:checks.length,current_actual_checker_invocations:0,root_reader_reinvocations:0,decoder_invocations:0,native_calls:0,old_source_gate_reruns:0,qualification:"This new source-level check authenticates the complete preparation and interface predicates. It does not evaluate any actual input, fixture, original decoder, historical gate or native process."};
}
