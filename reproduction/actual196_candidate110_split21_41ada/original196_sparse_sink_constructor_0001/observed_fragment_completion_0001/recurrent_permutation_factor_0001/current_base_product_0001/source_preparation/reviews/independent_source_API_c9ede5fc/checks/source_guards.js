function reviewSourceGuards(n,H,K){
 const {raw,eq,yes,get}=K,a=raw("source/current_base_recurrent_permutation_trial.js"),ip=raw("source/admit_current_product_inputs.js"),ic=raw("launch/run_input_admission.js"),tc=raw("launch/run_product_trial.js"),factor=raw("reference/factor_source.lean");
 function has(id,s,t){yes(id,s.includes(t));}
 function before(id,s,l,r){const p=s.indexOf(l),q=s.indexOf(r);yes(id,p>=0&&q>=0&&p<q);}
 function count(id,s,t,c){eq(id,s.split(t).length-1,c);}
 const adapterFragments={
  exact_capability_keys:'ownRecord(capabilities, ["admission","outerControl"], "product capabilities")',
  admission_whole_guard:'a.whole_identity_verified !== true',
  admission_mutation_guard:'a.no_input_mutation !== true',
  admission_parse_count:'a.input_parse_counts[expected.path] !== 1',
  actual_input_identity:'if(supplied.identity[key] !== expected[key])',
  armed_outer:'ctl.outer_termination_armed !== true || ctl.unknown_outcome_closes_scope !== true',
  authentic_real_clock:'const dateNow = Date.now.bind(Date);',
  actual_outer_deadline:'if (value >= control.absolute_deadline_epoch_ms)',
  scalar_root_admission:'raw.input_admission_commit===admission.Root_admission_commit',
  exact_source_authority:'raw.reservation_commit===control.reservation_commit',
  no_extra_queries:'raw.semantic_acceptance===false && raw.automatic_refinement_queries===false',
  exact_dimensions:'Array.isArray(states) && states.length===2916',
  delta_range:'nat(table[i],2915,"current delta");',
  cell_observed_boolean:'need(typeof observed[i]==="boolean","current observed-cell provenance");',
  ordered_states:'need(s.finiteState===i,"current finite-state order");',
  old_base_range:'nat(s.baseFiniteState,2882,"original base projection");',
  filter_range:'nat(s.filterState,35,"historical filter projection");',
  unique_saved_coordinates:'need(!pairKeys.has(key),"unique current saved coordinate pair");',
  start_and_seed:'states[0].baseFiniteState===0 && states[0].filterState===0 &&',
  physical_size:'Array.isArray(physical.states) && physical.states.length===46',
  physical_edge_bound:'Array.isArray(physical.edges) && physical.edges.length<=4096',
  physical_terminal_bound:'Array.isArray(physical.terminalRows) && physical.terminalRows.length<=4096',
  alphabet_edge_range:'nat(e.input,18,"physical input");nat(e.output,18,"physical output");',
  terminal_extra_once:'if(t.extra!==null)nat(t.extra,18,"terminal extra");',
  full_allocation_loop:'for(let q=0;q<2916;q++)for(let g=0;g<6;g++)',
  exact_ordered_code:'const s=base.states[q],id=6*q+g;',
  ordered_id_guard:'need(id===states.length,"exact full product coding");',
  all_coordinate_projections:'currentBaseStateByFinite.push(q);originalBaseStateByFinite.push(s.baseFiniteState);',
  all_filter_phase_projections:'filterStateByFinite.push(s.filterState);phaseStateByFinite.push(g);',
  all_completion_coordinates:'if(s.originalStateKey===null)completionStates.push(id);',
  transition_lift:'const q=base.table[cell],g=phaseStep(s.phaseState,symbolCursor),to=6*q+g;',
  observed_projection:'table.push(to);observedCells.push(base.observed[cell]);symbolCursor++;',
  ordered_legal_cells:'table.length===stateCursor*19+symbolCursor && to>=0 && to<fullN',
  total_closure_guard:'states.length===fullN && table.length===fullN*19 &&',
  complete_cursor_guard:'stateCursor===fullN && symbolCursor===0',
  no_BFS_claim:'allAllocatedStatesClaimedSeedReachable:false',
  completion_not_monitor:'completionStatesAreNewDFACoordinates:true,completionStatesAreBadMonitorM3:false',
  partial_before_saturation:'if(!build.complete)return preserveBuildPartial(build,authority,policy,started);',
  complete_seed_coordinate:'states[table[7]].currentBaseFiniteState===base.table[7]',
  build_state_cap:'if(states.length>=policy.maxFiniteStates)return finish(false,"maxFiniteStates");',
  build_transition_cap:'if(table.length>=policy.maxBuildTransitions)return finish(false,"maxBuildTransitions");',
  fresh_partial_queues:'candidate:null,freshSaturationEntered:false,productRows:[],safetyRows:[],',
  full_partial_output:'need(Buffer.byteLength(JSON.stringify(output),"utf8")<=policy.maxOutputBytes,',
  adapter_single_entry:'if(entered)throw new Error("This distinct product trial is permanently closed");',
  one_output_serialization:'if(outputSerializationCalls!==1 || typeof capturedRaw!=="string"',
  no_output_hash_shim:'result_identity:null,independent_whole_output_hash_required:true',
  raw_before_semantics:'immutable_output_custody_required_before_semantic_parse:true',
  one_exact_raw_output:'status:result.status,canonical_raw:capturedRaw,bytes:capturedBytes',
  no_math_acceptance:'trial_instance_closed:true,proofAcceptance:false,original196Resolved:false'
 };
 for(const [id,t]of Object.entries(adapterFragments))has("source/adapter/"+id,a,t);
 count("adapter_has_no_JSON_parse_call",a,"JSON.parse(",0);
 count("adapter_has_no_source_eval",a,"eval(",0);
 count("adapter_has_no_provider_tools",a,"tools.",0);
 before("adapter_close_before_run",a,'entered=true;','const result=runCurrentProduct(rawBinding,rawPolicy);');
 const admissionFragments={
  exact_plan_hash:'caps.describeText(JSON.stringify(plan,null,2)+"\\n"),PLAN_PIN',
  attempt_guard:'if(entered)throw new Error("This input admission instance is permanently closed");',
  ordered_guard:'counts.immutable_reads_attempted===i',
  whole_aggregate:'aggregate===plan.limits.aggregate_bytes && counts.whole_identities_verified===4',
  whole_before_parse_receipt:'status:"PASS_FOUR_WHOLE_BYTE_IDENTITIES_BEFORE_ANY_PARSE"',
  parse_guard:'parseCounts[wanted.path]=0;counts.payload_parse_attempts++;remember();',
  completed_parse_early:'parseCounts[wanted.path]=1;counts.payload_parses_completed++;remember();',
  canonical_graph_arrays:'need(JSON.stringify(value)+"\\n"===byPath[wanted.path],',
  physical_raw_exception:'if(wanted.path!=="physical.json")',
  four_parse_completion:'counts.payload_parse_attempts===4 && counts.payload_parses_completed===4',
  publication_path_exact:'need(e && samePin(r,e),"Exact readback body identity");',
  object_capability:'value:parsed[x.path]}))',
  received_identity:'Root_admission_commit:finalPublication.commit,Root_admission_record:receiptPin',
  closed_success:'phase="CLOSED_PASS";save("accepted_admission",admission);remember();',
  closed_failure:'phase="CLOSED_FAILURE";',
  retain_failure:'retained_texts_preserved:true,retained_parsed_values_preserved:true',
  no_retry:'automatic_retry:false,old_scope_reentry:false'
 };
 for(const [id,t]of Object.entries(admissionFragments))has("source/admission/"+id,ip,t);
 count("admission_one_payload_parse_site",ip,"JSON.parse(",1);
 before("admission_close_before_validation",ip,"entered=true;","const started=caps.now();");
 before("admission_whole_publication_before_parse",ip,'wholePublication=await publish("whole_input_custody"','const value=JSON.parse(byPath[wanted.path]);');
 before("admission_parse_guard_before_entry",ip,'save("parse_intent_"+i','const value=JSON.parse(byPath[wanted.path]);');
 before("admission_return_count_before_canonical",ip,'parseCounts[wanted.path]=1;counts.payload_parses_completed++;remember();','if(wanted.path!=="physical.json")');
 before("admission_objects_before_final_publication",ip,'save("parsed_value_"+i,value);','finalPublication=await publish("parsed_input_admission"');
 before("admission_whole_text_before_next_await",ip,'save("raw_text_"+i,got.raw);','wholePublication=await publish(');
 const callerFragments={
  input_four_read_guard:'if(calls.data_reads>=4 || wanted.ordinal!==calls.data_reads+1 ||',
  input_read_intent:'saveCalls();store(KEY+"DataReadIntent:"+index,wanted);',
  input_raw_envelope:'store(KEY+"DataReadEnvelope:"+index,tool);',
  input_fixed_repository:'plan.repository_full_name!=="taco-jpg/p196-algorithm"',
  exact_two_phases:'const phases=["whole_input_custody","parsed_input_admission"];',
  input_alias_rows:'additional:aliases',
  metadata_raw_read_limit:'if(calls.metadata_body_reads>=2)',
  exact_small_raw_read:'body.content!==files[row.path]',
  output_parent_guard:'prepared.output_parent!==prepared.binding.preentry_commit',
  source_authentication:'This eval requires Root',
  external_actual_controller:'top-level exec with wait <= 1000 ms',
  retained_failure:'retained_values_are_not_cleared:true,automatic_retry:false'
 };
 for(const [id,t]of Object.entries(callerFragments))has("source/input_caller/"+id,ic,t);
 before("input_caller_closes_before_prepared",ic,'store(KEY+"Entered",true);','const prepared=load(KEY+"Prepared");');
 before("input_caller_read_count_before_await",ic,'const index=calls.data_reads++;','const tool=await tools.mcp__codex_apps__github_fetch_blob({');
 before("input_caller_run_guard_before_entry",ic,'store(KEY+"RunClosedBeforeEntry",true);','const result=await recovery.runOnce(prepared.binding);');
 count("input_caller_one_run_site",ic,"recovery.runOnce(",1);count("input_caller_no_direct_payload_parse",ic,"JSON.parse(",0);
 const trialFragments={
  exact_current_adapter:'exact(load(KEY+"AdapterSourceRaw"),FROZEN.adapter',
  actual_controller_pin:'exact(load(KEY+"LaunchSourceRaw"),p.outerControl.controller_source',
  exact_policy:'JSON.stringify(p.policy)!==JSON.stringify(FROZEN.policy)',
  usable_deadline:'p.outerControl.absolute_deadline_epoch_ms-now>FROZEN.outer_deadline_cap_ms',
  complete_admission:'progress.phase!=="CLOSED_PASS"',
  four_whole_inputs:'progress.counts?.whole_identities_verified!==4',
  four_completed_parses:'progress.counts?.payload_parses_completed!==4',
  two_publications:'progress.counts?.metadata_publications_completed!==2',
  exact_admission_commit:'admission.Root_admission_commit!==p.binding.input_admission_commit',
  exact_admission_record:'!same(admission.Root_admission_record,p.binding.input_admission_record)',
  no_digest_shim:'out.independent_whole_output_hash_required!==true',
  raw_output_retained:'store(KEY+"OutputRaw",out.canonical_raw);',
  full_return_retained:'store(KEY+"ReturnedEnvelope",out);',
  no_hash_or_parse_in_caller:'output_parse_count:0,whole_output_hash_count:0',
  permanent_failure:'old_scope_entries:0,automatic_retry:false,retained_values_are_not_cleared:true'
 };
 for(const [id,t]of Object.entries(trialFragments))has("source/trial_caller/"+id,tc,t);
 before("trial_caller_closes_before_prepared",tc,'store(KEY+"Entered",true);','const p=load(KEY+"Prepared")');
 before("trial_factory_count_before_call",tc,'factoryCalls=1;','const trial=factory({admission,outerControl:p.outerControl});');
 before("trial_run_count_before_call",tc,'runCalls=1;','const out=trial.runOnce(p.binding,p.policy);');
 before("trial_raw_before_summary",tc,'store(KEY+"OutputRaw",out.canonical_raw);','text({scope:KEY,status:"RETURNED_COMPLETE_BYTES_PENDING_WHOLE_CUSTODY"');
 count("trial_one_entry_site",tc,"trial.runOnce(",1);count("trial_zero_payload_parse",tc,"JSON.parse(",0);count("trial_zero_provider_tool_executable_prefix",tc,"tools.mcp__",0);
 has("factor_exact_A_Lean",factor,"| 0 => 1\n  | 1 => 0\n  | 2 => 3\n  | 3 => 2\n  | 4 => 5\n  | _ => 4");
 has("factor_exact_B_Lean",factor,"| 0 => 2\n  | 1 => 4\n  | 2 => 0\n  | 3 => 5\n  | 4 => 1\n  | _ => 3");
 has("factor_A_adapter",a,"const ACTION_A = Object.freeze([1,0,3,2,5,4]);");
 has("factor_B_adapter",a,"const ACTION_B = Object.freeze([2,4,0,5,1,3]);");
 has("factor_symbol_Lean",factor,"if symbol = 1 ∨ symbol = 10 then actionA g\n  else if symbol = 4 ∨ symbol = 6 ∨ symbol = 12 ∨ symbol = 13 then actionB g\n  else g");
 has("factor_symbol_adapter",a,"return symbol === 1 || symbol === 10 ? ACTION_A[g] :\n    symbol === 4 || symbol === 6 || symbol === 12 || symbol === 13 ?\n      ACTION_B[g] : g;");
 const future=get("minimal_future_Lean_route.json"),boundary=get("existing_action_boundary.json");
 eq("future_emitter_incompatible",future.existing_exporter_compatible,false);eq("future_new_emitter_needed",future.separately_reviewed_product_emitter_required_if_closed,true);
 eq("future_Sink_endpoint",future.existing_soundness_endpoint,"Agent104.DFASafety.SparseSafetySink0001.certificate196WithSink_sound");
 eq("future_current_certificate_compiled",future.current_certificate_compiled,false);eq("future_P196_claim",future.original196Resolved,false);
 eq("prior_art_no_component_exclusion",boundary.no_exclusion_of_this_six_state_product_claimed,true);
 eq("prior_art_no_generic_replay",boundary.no_global_action_theorem_replayed,true);
}
