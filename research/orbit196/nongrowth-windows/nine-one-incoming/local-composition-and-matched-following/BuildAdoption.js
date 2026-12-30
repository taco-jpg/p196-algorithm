function buildExistingAdoptionPacket(load,U) {
  const identity=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
  const wrapKey=k=>({record:identity(load(k)),body:load(k)});
  const peers={full61:JSON.parse(load("full61_peer")),local:JSON.parse(load("local_peer"))};
  const peerKey={full61:"full61_peer",local:"local_peer"};
  const member=(which,path)=>{const f=peers[which].files.find(x=>x.path===path);if(!f||typeof f.content!=="string")throw Error("Missing complete member "+path);return {peer_record:identity(load(peerKey[which])),member_path:path,record:{bytes:f.bytes,computed_git_blob:f.git_blob,sha256:f.sha256},body:f.content};};
  const value=w=>U.parseLosslessJSON(w.body).value;
  const lex=x=>typeof x==="number"?String(x):x&&typeof x.source==="string"?x.source:null;
  const scopePrefix="P196.Direct196Nongrowth.";
  const full61Source=member("full61","originals/2fb40a23f1812868accfac2f7af4dd9a6e1742ce.lean");
  const localSource=member("local","originals/2bb59ac74118c060395eb4e7880bd217fe2c2bca.lean");
  const header=(w,name,arity)=>{const start=w.body.indexOf("theorem "+name);const end=w.body.indexOf(":= by",start);if(start<0||end<start)throw Error("Missing complete statement");const body=w.body.slice(start,end);let depth=0,begin=-1,groups=[],topColon=-1;for(let i=("theorem "+name).length;i<body.length;i++){const c=body[i];if(c==="("){if(depth===0)begin=i;depth++;}else if(c===")"){depth--;if(depth===0)groups.push(body.slice(begin,i+1));}else if(c===":"&&depth===0){topColon=i;break;}}if(topColon<0)throw Error("Missing type colon");const args=groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));if(args.length!==arity)throw Error("Declared arity differs");return {name,full_arity:arity,argument_names:args,complete_binder_groups:groups,source_record:w.record,start_utf16:start,end_utf16:end,full_statement_body:body,full_statement_record:identity(body),full_proposition_body:body.slice(topColon+1).trim()};};
  const h30=header(full61Source,"high_seventeen_double_zero_matched_two_column",30);
  const h31=header(full61Source,"high_seventeen_double_zero_matched_third_column",31);
  const h0=header(localSource,"complete_two_incoming_ninth_one_witness",0);
  h30.qualified_name=scopePrefix+"HighSeventeenDoubleZeroMatchedFollowing."+h30.name;
  h31.qualified_name=scopePrefix+"HighSeventeenDoubleZeroMatchedFollowing."+h31.name;
  h0.qualified_name=scopePrefix+"RelaxedNinePrefixOneTwoIncoming."+h0.name;
  const actual61=wrapKey("full61_actual"),actualLocal=wrapKey("local_actual"),a61=value(actual61),aLocal=value(actualLocal);
  const plan61=member("full61","originals/a6e2404ae482a8d1e9eb54f4de7e1b6f92618a80.json");
  const planLocal=member("local","originals/9235e8b62c580e76836ec87bcf9061d7357110b2.json");
  const p61=value(plan61),pLocal=value(planLocal);
  const originalAttempt=member("full61","history/ORIGINAL_ATTEMPT.json");
  const originalStage=member("full61","history/ORIGINAL_STAGE.json");
  const originalProcess=member("full61","history/ORIGINAL_PROCESS.json");
  const oa=value(originalAttempt),os=value(originalStage),op=value(originalProcess);
  const stageSummary=a=>a.results.map(s=>({id:s.id,kind:s.kind,status:s.status,exit_code:s.exit_code,limit_reason:s.limit_reason,exception:s.exception,active_seconds_lexeme:lex(s.active_seconds),cleanup_seconds_lexeme:lex(s.cleanup_seconds),cpu_seconds_lexeme:lex(s.cpu_seconds),stdout_record:s.stdout_identity,stderr_record:s.stderr_identity,input_record:s.input_identity,context_after_record:s.context_after,output_product_records:s.output_products,expected_endpoints:s.expected_endpoints,axiom_reports:s.axiom_reports,observed_axioms:s.observed_axioms,group_vacancy_checked:s.group_vacancy_checked,remaining_live_group_members:s.remaining_live_group_members}));
  const peerEvidence=(which,receiptKey)=>({packet_record:identity(load(peerKey[which])),publication_receipt:wrapKey(receiptKey),decision:member(which,"independent/DECISION.json"),review:member(which,"independent/REVIEW.md"),text_custody_manifest:member(which,"custody/ORIGINAL_TEXT_MANIFEST.json"),binary_custody_manifest:member(which,"custody/BINARY_MANIFEST.json"),recipient_text_authentication_receipt:identity(load("recipient_receipt")),raw_binary_qualification:"Complete encoded-text members were authenticated by the recipient; raw binary decompression and raw binary hashing were not repeated. The upstream independent packet and its readback receipt carry the raw-output custody verdict."});
  return {
    schema:"p196-root179-existing-full61-and-local19-source-data-adoption-v1",
    status:"ROOT_ROUTED_EXISTING_THREE_ENDPOINTS_CONSUMED_WITHOUT_REPROOF",
    repository:"taco-jpg/p196-algorithm",
    scope:{modules:2,endpoints:3,arities:[30,31,0],full_input_arguments:61,local_composition_literal_conjuncts:19,new_native_calls:0,new_mathematical_credit:0,actual196_membership_claimed:false,global_branch_closure_claimed:false},
    adoption_basis:"Root explicitly routed these already admitted endpoints. This packet consumes their complete published source, actual and independent evidence; it does not substitute a new independent proof verdict or update a canonical admission ledger.",
    full61:{
      module:scopePrefix+"HighSeventeenDoubleZeroMatchedFollowing",source:full61Source,audit:member("full61","originals/aa36c6d1a93c65f3f84f19eaa4a8fda9b88ff1a2.lean"),endpoints:[h30,h31],
      assumptions:{
        same_words:["m","k","j","c","b","f"],
        widths:"m has width N; k,j,c,b have width N+1. All exact maps and carry ports occur in the literal full statements.",
        admissibility:"Admissible N m and Admissible (N+1) k,j,c,b; no independent replacement words are introduced.",
        history:"m -> k grows; k -> j -> c -> b -> f does not grow at each of the four stated steps.",
        position:"0<i; i+1<N for full30 and i+2<N for full31.",
        preceding_digit:"m(i-1)=6 or 15.",
        low_ports:[0,1,0,1],reflected_ports:[1,0,1,1],
        final_word:"f i=0 and f(i+1)=9 or18; full31 additionally assumes f(i+2)=0 or1 or9.",
        additional_actual196_premise:false,
        qualification:"These summaries are subordinate to the complete literal binder groups and propositions above."
      },
      significance:"The exact SAME-history hypotheses force f(i+1)=9 and correlated two-column branches. The full31 endpoint excludes f(i+2)=0 under its extra premise and preserves the correlated third-column alternatives. It does not establish that an actual196 orbit or an original24 branch supplies those hypotheses.",
      actual_result:actual61,native_plan:plan61,recorded_stages:stageSummary(a61),retained_products:a61.retained_products,
      current_scope_costs:{active_seconds_lexeme:lex(a61.active_seconds),cleanup_seconds_lexeme:lex(a61.cleanup_seconds),charged_active_before_lexeme:lex(a61.charged_active_before),charged_cleanup_before_lexeme:lex(a61.charged_cleanup_before),bounds:p61.bounds,separate_changed_proof_scope:true},
      independent:peerEvidence("full61","full61_receipt"),
      historical_failure:{
        original_source_git:"a15b98453f9303d33bbea5c3b0eab16cf9592e22",attempt:originalAttempt,stage:originalStage,process:originalProcess,
        target_compile_active_seconds_lexeme:lex(op.elapsed_seconds),process_aggregate_wall_seconds_lexeme:lex(op.aggregate_wall_seconds),
        whole_attempt_wall_seconds_lexeme:lex(oa.native_costs.current_wall_seconds),whole_attempt_child_cpu_seconds_lexeme:lex(oa.native_costs.current_measured_child_cpu_seconds),
        original_group_caps:oa.native_group_caps,return_code:op.returncode,timed_out:op.timed_out,
        raw_streams_complete:op.raw_streams_complete,raw_stream_bodies_acquired_by_this_recipient:false,
        context_after:os.context_after,observed_axioms:os.observed_axioms,partial_object_is_acceptance:false,
        prior_history_from_selected_plan:p61.prior_native_history,
        qualification:"The failed original1200 group remains exhausted and charged. The successful changed-proof plan has its own explicit allowance; its selected-source prior0 is not a reset of the old logical-module failure. Empty stream descriptors do not create missing original stream bodies. No sum across distinct authorized scopes is asserted."
      }
    },
    local_composition:{
      module:scopePrefix+"RelaxedNinePrefixOneTwoIncoming",source:localSource,audit:member("local","originals/700b9373a6a3f8fbf0bb45d5b2e7d6f6094048ce.lean"),endpoint:h0,
      external_assumptions:[],literal_conjuncts:19,
      reused_theorems:["admissible18_incoming_to_ninth_one_predecessor","admissible18_ninth_one_image","numeric_incoming_to_ninth_one_predecessor","numeric_ninth_one_image"],
      exact_parent_sources:[member("local","originals/0432472794dde11f3fff61182f8777806be25481.lean"),member("local","originals/fe4d806fad2299f4486dd56a380b9249c967dca4.lean")],
      parent_admissions:[member("local","references/INCOMING18_ADMISSION.json"),member("local","references/PRIOR_EDGE_ADMISSION.json")],
      numeric_chain_decimal_strings:["120312860999999791","318312860068212812","536525720136426625"],
      selected_target_word:[10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10],
      significance:"The local relaxed ninth-one witness has two incoming nongrowing edges. Its following step grows. Thus two incoming edges alone do not justify a universal ninth-one exclusion. The composition does not provide actual196 orbit membership or the stronger SAME high-history assumptions.",
      actual_result:actualLocal,native_plan:planLocal,recorded_stages:stageSummary(aLocal),retained_products:aLocal.retained_products,
      current_scope_costs:{active_seconds_lexeme:lex(aLocal.active_seconds),cleanup_seconds_lexeme:lex(aLocal.cleanup_seconds),prior_native_attempts:0,bounds:pLocal.bounds},
      axiom_observation:"Compile and full imported audit explicitly query this endpoint and report no axioms. Empty replay stdout alone is not used as an axiom observation.",
      independent:peerEvidence("local","local_receipt")
    },
    recorded_runtime_boundary:{full61_runtime:p61.runtime,local_runtime:pLocal.runtime,full61_support:p61.support,local_support:pLocal.support,qualification:"Adoption is in the exact recorded runtime/Foundation contexts. No new R95 equivalence, executable transfer, runtime payload read or accepted-dependency replay is inferred."},
    frozen222_comparison:{comparison:wrapKey("technique_comparison"),frozen_source:wrapKey("frozen222_source"),repair_written:false,failure_stage_or_cause_known:false,condition:"Wait for Root's genuine current failure evidence before any repair. Structural helper equality does not determine the failing tactic or guarantee a speedup."},
    recipient_custody_receipt:identity(load("recipient_receipt")),
    recovery:{runtime_replacement:true,earlier_compact_save_outcome:"UNCONFIRMED_NO_LOCATOR",previous_byte_receipt_and_comparison_preserved:true,previous_member_authentication_not_reexecuted:true,ordinary_git_recovery_only:true,new_packet_is_explicit_recovery_derivative:true},
    authorship_disclosure:"CurrentGaps authored the original relaxed witness and the frozen Foundation222 native component and reviewed the incoming witness. This source/data adoption is not presented as an independent reproof of those authored sources. The existing independently authored published native reviews are retained verbatim.",
    operation_counts:{accepted_Lean_reexecutions:0,old_source_checker_invocations:0,actual_reader_invocations:0,peer_gate_invocations:0,provider_original_retrievals:0,archive_requests:0,raw_binary_decompressions:0,raw_binary_hash_computations:0,ref_mutations:0,new_admission_ledger_writes:0},
    qualification:"Historical SOURCE_ONLY_UNCOMPILED comments in exact source bodies remain literal; later genuine PASS status is supplied by separate original execution evidence. No source, theorem premise, full audit or accepted object was edited."
  };
}
