function verifyFrozen398Sources(input, H, emit) {
  const out=[];
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(id,observed,expected)=>{const row={id,status:JSON.stringify(canon(observed))===JSON.stringify(canon(expected))?"PASS":"FAIL",observed,expected};out.push(row);if(emit)emit(row);};
  const has=(id,raw,literal)=>eq(id,raw.includes(literal),true);
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const i=input.files,parse=name=>JSON.parse(i[name].raw);
  for(const [name,x] of Object.entries(i))if(x.git_supplied)eq("input/git/"+name,x.pin.git_blob,x.git_supplied);
  const cq=parse("constructor_request"),sq=parse("search_request"),ic=parse("constructor_input_contract"),oc=parse("constructor_output_contract"),cb=parse("component_bounds"),aug=parse("accepted_negative_augmentation"),im=parse("search_input_manifest"),dm=parse("donor_input_manifest"),full=parse("acceptedCollision"),prev=parse("previous_construction"),diag=parse("diagnosis"),numeric=parse("numeric_SOURCE_API"),structural=parse("register_SOURCE_API");
  eq("constructor/request_source",cq.source,i.constructor_source.pin);
  eq("constructor/request_numeric_Lean",cq.numeric_Lean,i.numeric_Lean.pin);
  eq("constructor/request_register_Lean",cq.register_Lean,i.register_Lean.pin);
  eq("constructor/numeric_API_pin",pin(cq.numeric_SOURCE_API),i.numeric_SOURCE_API.pin);
  eq("constructor/register_API_pin",pin(cq.register_SOURCE_API),i.register_SOURCE_API.pin);
  eq("constructor/numeric_API_status",numeric.status,"PASS_NINE_ALIAS_TUPLE_CANDIDATE0001_NUMERIC_PROJECTION_SOURCE_API");
  eq("constructor/numeric_API_source",numeric.source,i.numeric_Lean.pin);
  eq("constructor/register_API_source",structural.source,i.register_Lean.pin);
  eq("constructor/register_API_status",structural.status,"PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_SOURCE_API");
  eq("constructor/input_previous_pin",pin(ic.inputs.find(x=>x.argument==="previous")),i.previous_construction.pin);
  eq("constructor/input_diagnosis_pin",pin(ic.inputs.find(x=>x.argument==="diagnosis")),i.diagnosis.pin);
  eq("constructor/input_collision_pin",pin(ic.inputs.find(x=>x.argument==="acceptedCollision")),i.acceptedCollision.pin);
  eq("constructor/input_tuple_pin",ic.inputs.find(x=>x.argument==="tupleSlots").source,i.tuple_codec.pin);
  eq("constructor/whole_input_identity_first",ic.exact_raw_identity_must_precede_JSON_parse_and_constructor,true);
  eq("constructor/old_candidate_closed",ic.old_candidate_is_closed,true);
  eq("constructor/no_old_replay",ic.old_word_runs_or_product_replay_permitted,false);
  eq("constructor/previous_schema",prev.schema,"p196.rolling_pair32_focused_candidate.v1");
  eq("constructor/previous_capacity",prev.states,1158929494060800);
  eq("constructor/previous_trie_capacity",prev.inheritedTrieCapacity,31356317480);
  eq("constructor/retained_counts",[prev.accepted.positives.length,prev.accepted.negatives.length,prev.observedAliasFamily.length],[11,257,9]);
  eq("constructor/diagnosis_schema",diag.schema,"P196_ROLLING32_RETIRED_NINE_ALIAS_DIAGNOSIS_V1");
  eq("constructor/diagnosis_alias_count",diag.aliases.length,9);
  eq("constructor/focusedState_absence_saved_observation",input.savedShape.focusedStatePresent,0);
  eq("constructor/registerState_presence_saved_observation",input.savedShape.registerStatePresent,268);
  eq("constructor/negative_supplier_FULL",full.status,"FULL");
  eq("constructor/negative_supplier_accepted",full.full_kernel_acceptance,true);
  eq("constructor/negative_supplier_module",full.module,"P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueCollision0001");
  eq("constructor/negative_supplier_source",full.source.git_blob,"b4c8af1a4eaa390d170acc90c23cd7e198113375");
  eq("constructor/negative_supplier_object",full.object.git_blob,"8054f4c36b3d6c36cb08492f75c40e13945e82d8");
  eq("constructor/negative_supplier_exact_head",full.mathematical_scope.negative_word,{pairs:[13,0,13,8,8],center:8});
  eq("constructor/augmentation_head",aug.head,full.mathematical_scope.negative_word);
  eq("constructor/augmentation_prior_coordinate",aug.existing_coordinate,prev.observedAliasFamily[prev.observedAliasFamily.length-1]);
  eq("constructor/augmentation_saved_input_state",aug.existing_coordinate.inputState,298480037068576);
  eq("constructor/augmentation_supplier_pin",aug.source,i.acceptedCollision.pin);
  eq("constructor/augmentation_existing_rows",aug.existing_negative_rows,257);
  eq("constructor/augmentation_one",aug.new_head_rows,1);
  eq("constructor/old_negative_exact_head_absent",prev.accepted.negatives.filter(r=>JSON.stringify(r.word)===JSON.stringify(aug.head)).length,0);
  const b=31356317480n,R=398n*b,F=3n*R,N=32n*F;
  eq("bounds/register",R.toString(),cb.register_states);
  eq("bounds/focused",F.toString(),cb.focused_length_states);
  eq("bounds/states",N.toString(),cb.states);
  eq("bounds/state_max",(N-1n).toString(),cb.state_max);
  eq("bounds/slot_decimal",(11n*N).toString(),cb.terminal_slot_count);
  eq("bounds/safe_state",N<9007199254740992n,true);
  eq("bounds/unsafe_packed_slot",11n*N>9007199254740992n,true);
  eq("bounds/declared_no_Number_slot_packing",cb.terminal_Number_packing_forbidden,true);
  eq("bounds/current_Lean_source",cb.Lean_source,i.numeric_Lean.pin);
  const C=i.constructor_source.raw;
  for(const [id,lit] of [
    ["saved_state_unpack","const suffixTag=oldState%32, inner=Math.floor(oldState/32);"],
    ["saved_length_unpack","const lengthResidue=inner%3, oldRegisterState=Math.floor(inner/3);"],
    ["saved_prefix_unpack","const oldPrefixTag=oldRegisterState%385, trieState=Math.floor(oldRegisterState/385);"],
    ["new_register_pack","const prefixTag=tagOf(xs,oldPrefixTag), registerState=398*trieState+prefixTag;"],
    ["new_focused_pack","const focusedState=3*registerState+lengthResidue;"],
    ["new_state_pack","const state=32*focusedState+suffixTag;"],
    ["old_projection","const projected=32*(3*(385*trieState+projectTag(prefixTag))+lengthResidue)+suffixTag;"],
    ["projection_guard","projected!==oldState"],
    ["component_safe_guard","[trieState,registerState,focusedState,state,projected].every(Number.isSafeInteger)"],
    ["word_classifier_bounded","xs.slice(0,4).some(a=>!Number.isInteger(a)||a<0||a>=19)"],
    ["pending_at_two_labels","if (xs.length>=3)"],
    ["completed_383_classifier","if (oldTag===383 && third===13) newTag=385;"],
    ["completed_381_classifier","else if (oldTag===381 && third===14) newTag=386;"],
    ["pending_391_classifier","newTag=third!==4?392 : xs.length===3?391 : xs[3]===9?393:392;"],
    ["current_row_overwrites","return {...r,state:n.state,prefixTag:n.prefixTag,registerState:n.registerState,slot,"],
    ["current_slot_key","slotKey:tupleSlots.make(slot.state,slot.centerSlot)"],
    ["old_268_map","const positives=previous.accepted.positives.map(extend);\n  const negatives=previous.accepted.negatives.map(extend);"],
    ["new_head_duplicate_rejected","if (negatives.some(r=>JSON.stringify(r.word)===JSON.stringify(suppliedWord)))"],
    ["saved_coordinate_only","const supplied=extendState(supplierAlias.inputState,suppliedWord.pairs);"],
    ["new_head_center","const suppliedSlot={state:supplied.state,centerSlot:5};"],
    ["old_distinction_guard","if(left.state===right.state)throw Error(\"A prior whole-state distinction was lost\");"],
    ["new_nine_colors_guard","JSON.stringify([left.prefixTag,right.prefixTag])!==JSON.stringify(a.proposedColors)"],
    ["honest_conflicts","positiveNegativeConflicts:conflicts"],
    ["inherited_history","historical_rolling32:{state:r.state,slot:r.slot,slotKey:r.slotKey,"],
    ["inactive_pending_supplier","terminal_chain_source:\"a8f89597f5ee73573bb711d85fcf3eb200f9ac97\""],
    ["gap_explicit","numeric_base_to_typed_DFA_correspondence:\"PENDING_INHERITED_GAP\""]
  ])has("constructor/source/"+id,C,lit);
  eq("constructor/single_push",C.split("negatives.push(").length-1,1);
  eq("constructor/no_old_word_or_physical_call",/\b(?:checkBadChain|checkForwardChain|runWord|sparseRolling|fetch|exec_command)\s*\(/.test(C),false);
  eq("constructor/no_subject_evaluation",/\b(?:eval|Function)\s*\(/.test(C),false);
  eq("constructor/output_current_counts",[oc.expected.retained_rows,oc.expected.positive_rows,oc.expected.negative_rows,oc.expected.added_accepted_negative_heads],[268,11,258,1]);
  eq("constructor/output_pending",oc.actual_output,null);
  eq("constructor/output_conflicts_pending",oc.actual_conflicts,null);
  eq("constructor/output_invocations",oc.constructor_invocations,0);
  eq("constructor/output_full_kernel",oc.full_kernel_acceptance,false);
  const cd=parse("constructor_derivation"),old=i.donor_constructor.raw,cur=C,e=cd.edit;
  eq("constructor/derivation_donor_pin",cd.donor.git_blob,i.donor_constructor.pin.git_blob);
  eq("constructor/derivation_current_pin",cd.current,i.constructor_source.pin);
  eq("constructor/derivation_removed_exact",old.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed,true);
  const forward=old.slice(0,e.offset_utf16)+e.inserted+old.slice(e.offset_utf16+e.removed.length);
  eq("constructor/derivation_forward_exact",forward===cur,true);
  const inverse=cur.slice(0,e.offset_utf16)+e.removed+cur.slice(e.offset_utf16+e.inserted.length);
  eq("constructor/derivation_inverse_exact",inverse===old,true);
  eq("constructor/derivation_edit_count",cd.source_edit_count,1);
  const sd=parse("search_derivations"),programNames={"sparse_horn_step.js":"search_source","checkpoint_transport.js":"transport","restore_delta.js":"restore","run_one_batch.js":"run_one_batch","save_one_batch.js":"save_one_batch"};
  let operationCount=0,subCount=0;
  for(let f=0;f<sd.files.length;f++){
    const d=sd.files[f],current=i[programNames[d.path]],donor=i["donor_"+f];
    eq("derivative/"+d.path+"/donor_pin",d.donor,donor.pin);
    eq("derivative/"+d.path+"/current_pin",d.current,current.pin);
    let value=donor.raw;
    for(let k=0;k<d.operations.length;k++){
      const op=d.operations[k],id="derivative/"+d.path+"/"+k+"/"+op.label;
      eq(id+"/input_pin",H.pinText(value),op.input);
      eq(id+"/literal_count",value.split(op.before).length-1,op.count);
      value=value.split(op.before).join(op.after);
      eq(id+"/output_pin",H.pinText(value),op.output);
      operationCount++;subCount+=op.count;
    }
    eq("derivative/"+d.path+"/forward_exact",value===current.raw,true);
    let back=current.raw;
    for(let k=d.operations.length-1;k>=0;k--){
      const op=d.operations[k],id="inverse/"+d.path+"/"+k+"/"+op.label;
      if(op.after_positions){
        let restored=back;
        for(const at of [...op.after_positions].reverse()){
          eq(id+"/literal_at_"+at,restored.slice(at,at+op.after.length)===op.after,true);
          restored=restored.slice(0,at)+op.before+restored.slice(at+op.after.length);
        }
        back=restored;
      }else{
        eq(id+"/literal_count",back.split(op.after).length-1,op.count);
        back=back.split(op.after).join(op.before);
      }
      eq(id+"/restored_pin",H.pinText(back),op.input);
    }
    eq("derivative/"+d.path+"/inverse_exact",back===donor.raw,true);
    eq("derivative/"+d.path+"/unevaluated",d.evaluated,false);
  }
  eq("search/derivative_files",sd.files.length,5);
  eq("search/derivative_operations",operationCount,38);
  eq("search/derivative_substitutions",subCount,84);
  eq("search/request_derivatives",sq.derivatives,{files:5,operations:38,literal_substitutions:84,exact_forward_inverse:true,programs_evaluated:false});
  const S=i.search_source.raw,T=i.transport.raw,D=i.restore.raw,U=i.run_one_batch.raw,V=i.save_one_batch.raw;
  eq("search/current_constructor_pin",sq.current_constructor.pin,i.constructor_source.pin);
  eq("search/current_constructor_commit",sq.current_constructor.commit,"e507b62b7d871af3938b5fc60b540f2a5191dda3");
  for(const [role,name] of [["search","search_source"],["transport","transport"],["restore","restore"],["run_one_batch","run_one_batch"],["save_one_batch","save_one_batch"],["tuple_codec","tuple_codec"]])eq("search/program_binding/"+role,sq.programs[role],i[name].pin);
  const rules=[
    ["tag === 184 && symbol === 14 ? 386","if tag.val = 184 ∧ a.val = 14 then ⟨386"],
    ["tag === 347 && symbol === 13 ? 385","else if tag.val = 347 ∧ a.val = 13 then ⟨385"],
    ["tag === 180 ? (symbol === 4 ? 387 : 388)","if a.val = 4 then ⟨387, by decide⟩ else ⟨388"],
    ["tag === 144 ? (symbol === 3 ? 389 : 390)","if a.val = 3 then ⟨389, by decide⟩ else ⟨390"],
    ["tag === 340 ? (symbol === 4 ? 391 : 392)","if a.val = 4 then ⟨391, by decide⟩ else ⟨392"],
    ["tag === 267 ? (symbol === 11 ? 394 : 395)","if a.val = 11 then ⟨394, by decide⟩ else ⟨395"],
    ["tag === 100 ? (symbol === 7 ? 396 : 397)","if a.val = 7 then ⟨396, by decide⟩ else ⟨397"],
    ["tag === 391 ? (symbol === 9 ? 393 : 392)","if a.val = 9 then ⟨393, by decide⟩ else ⟨392"]
  ];
  let prior=-1;
  for(let k=0;k<rules.length;k++){has("search/rule_JS/"+k,S,rules[k][0]);has("search/rule_Lean/"+k,i.register_Lean.raw,rules[k][1]);const at=S.indexOf(rules[k][0]);eq("search/rule_priority/"+k,at>prior,true);prior=at;}
  has("search/completed_old_tags_absorb",S,"tag === 347 ? (symbol === 10 ? 384 : 383) : tag;");
  eq("search/no_381_or_383_transition_guard",/tag\s*===\s*(?:381|383)\b/.test(S),false);
  for(const [id,lit] of [
    ["label_domain","!Number.isInteger(symbol) || symbol < 0 || symbol >= 19"],
    ["prefix_divisor","const trieOf = q => Math.floor(registerOf(q) / 398);"],
    ["prefix_modulus","const prefixTag = q => registerOf(q) % 398;"],
    ["new_pack","3 * (398 * nextTrie + nextTag) + (lengthClock(q) + 1) % 3"],
    ["suffix32","8 * (suffixOf(q) % 4) + symbol % 8"],
    ["new_capacity","32 * 3 * 398 * (baseTransitions.length * P * 11 * Q + T)"],
    ["tuple_cardinality","(BigInt(N) * BigInt(K)).toString()"],
    ["component_product_keys","return t + \",\" + checkedState(a) + \",\" + checkedState(b);"],
    ["candidate_input","memory?.schema !== \"p196.nine_alias_prefix398_candidate.v1\""],
    ["tuple_input","tupleSlots?.schema !== \"p196.state_center_tuple_codec.v1\""],
    ["fresh_frontier_schema","sparse-nine-alias398-tuple-length-three-Horn-frontier-v1"],
    ["fresh_delta_schema","sparse-nine-alias398-tuple-length-three-Horn-append-checkpoint-v1"],
    ["positive_bound","Number.isSafeInteger(budget.maxActions)"],
    ["node_bound","Number.isSafeInteger(budget.maxNewNodes)"],
    ["closed_guard","if (s.status !== \"RUNNING\") throw Error(\"Closed frontier cannot be replayed\");"],
    ["conflict_gate","accepted.current_forced_negative.length !== 0"],
    ["tuple_negative_guard","r.slotKey !== makeSlot(r.state,r.terminalSlot)"],
    ["fairness","AT_MOST_16_OUT_OF_ORDER_COMPLETIONS_BEFORE_LINEAR"],
    ["no_completed_replay","A completed product node would be replayed"],
    ["alias_honesty","Alias links are not physical steps. This does not resolve P196."],
    ["no_full_acceptance","full_kernel_acceptance:false, P196:\"UNRESOLVED\""]
  ])has("search/current_source/"+id,S,lit);
  has("numeric/current_pack",i.numeric_Lean.raw,"32 * (3 * (398 * b + p.val) + l.val) + s.val");
  has("numeric/current_projection",i.numeric_Lean.raw,"oldPack (baseState q) (NineAliasPrefixRefinement0001.projectTag (prefixTag q))");
  eq("search/retained_input_count",im.retained_inputs.length,6);
  for(const row of im.retained_inputs){
    const old=dm.inputs.find(x=>x.store_key===row.store_key),tree=input.searchInputsTree.tree.find(x=>x.path===row.path);
    eq("search/input_unchanged/"+row.store_key,{store_key:row.store_key,path:row.path,...pin(row)},old);
    eq("search/input_alias/"+row.path,{git_blob:tree.sha,bytes:tree.size},{git_blob:row.git_blob,bytes:row.bytes});
    has("search/input_store/"+row.store_key,U,'load("'+row.store_key+'")');
  }
  eq("search/future_constructor_pending",im.future_constructed_input.actual_output,null);
  eq("search/future_constructor_pin_pending",im.future_constructed_input.actual_output_pin,null);
  eq("search/future_constructor_commit_pending",im.future_constructed_input.actual_output_commit,null);
  eq("search/future_constructor_source",im.future_constructed_input.source_constructor,i.constructor_source.pin);
  eq("search/current_numeric_API",im.current_source_API.numeric_Root_record,i.numeric_SOURCE_API.pin);
  eq("search/tuple_codec",im.tuple_codec,i.tuple_codec.pin);
  eq("search/state_capacity",im.states,1198062178275840);
  eq("search/terminal_slot_decimal",im.terminal_slot_count_decimal,"13178683961034240");
  eq("search/no_Number_slot_packing",im.terminal_Number_packing,false);
  eq("search/budget",sq.first_batch_budget,{maxActions:75000,maxNewNodes:15000});
  has("run/actual_budget",U,"{maxActions:75000,maxNewNodes:15000}");
  has("run/reviewed_construction_readback_gate",U,'load("nineAliasConstructionReadbackResult")?.status!=="PASS"');
  has("run/once_only",U,'load(id+"_invoked")');
  has("run/provider_hold",U,'load("provider_rate_limit_hold")');
  has("run/candidate_closed",U,'load("nineAliasCandidateClosed")');
  has("run/predecessor_saved",U,'!load(prior+"_saved")');
  has("run/predecessor_counter",U,'load("nineAliasCurrentState")?.batches!==n-1');
  eq("run/reserve_before_search",U.indexOf('store(id+"_invoked",true)')<U.indexOf("out=search("),true);
  has("run/ambiguous_attempt_closed",U,"INTERRUPTED_NEW_ATTEMPT_NOT_REPLAYABLE");
  has("run/raw_before_blob",U,'store(id+"_transportRaw",tr)');
  eq("run/custody_before_provider",U.indexOf('store(id+"_transportRaw",tr)')<U.indexOf("github_create_blob"),true);
  has("run/no_blind_retry",U,"do not blindly retry");
  has("save/blob_custody_gate",V,'br?.sha!==tp.git_blob');
  has("save/exact_transport_roundtrip",V,'restored!==load(id+"_transportInputRaw")');
  has("save/exact_full_roundtrip",V,'full!==JSON.stringify(load("nineAliasCurrentState"))+"\\n"');
  has("save/computed_full_honesty",V,"COMPUTED_FROM_DURABLE_INITIAL_STATE_AND_ORDERED_APPEND_TRANSPORTS_NOT_RAW_FULL_GIT_BLOB");
  has("save/complete_scope",V,"complete_scope:true");
  eq("save/readback_before_saved",V.indexOf("const r=await read(")<V.indexOf('store(id+"_saved",true)'),true);
  has("save/terminal_closure",V,'if(sum.status!=="RUNNING")store("nineAliasCandidateClosed",true)');
  has("save/current_own_prefix",V,"nine_alias_prefix_refinement_0001/trial_0001/batch_");
  for(const [name,raw] of [["transport",T],["restore",D],["run",U],["save",V]])eq("current_namespace/no_retired_runtime_names/"+name,/rolling32(?:Current|Candidate|Construction|Transport|Restore|Horn)|rolling_pair32_tuple_0001_batch_/.test(raw),false);
  has("transport/current_capacity",T,"tupleSlots.states!==1198062178275840");
  has("transport/current_cardinality",T,'header.slotCountDecimal!=="13178683961034240"');
  has("transport/exact_canonical_text",T,'raw!==JSON.stringify(body)+(finalLF?"\\n":"")');
  has("transport/preserve_final_LF",T,'return JSON.stringify(restored)+(t.finalLF?"\\n":"");');
  has("restore/base_length_guard",D,'s[k].length!==d.baseLengths[k]');
  has("restore/current_schema",D,"sparse-nine-alias398-tuple-length-three-Horn-append-checkpoint-v1");
  const bodyMap={search_source:S,constructor_source:C};
  for(const [name,raw] of Object.entries(bodyMap)){
    eq("no_direct_provider/"+name,/tools\.|\bfetch\s*\(|github_/.test(raw),false);
    eq("no_compiler_or_decoder/"+name,/exec_command|subprocess|decodeOwned|lean --/.test(raw),false);
  }
  for(const [name,obj] of [["constructor_request",cq],["search_request",sq],["input_manifest",im]]){
    if("execution_authorized" in obj)eq("boundary/"+name+"/execution_authorized",obj.execution_authorized,false);
    eq("boundary/"+name+"/P196",obj.P196,"UNRESOLVED");
    if("full_kernel_acceptance" in obj)eq("boundary/"+name+"/full_kernel_acceptance",obj.full_kernel_acceptance,false);
  }
  eq("search/request_constructor_calls",sq.constructor_calls,0);
  eq("search/request_search_calls",sq.search_calls,0);
  eq("search/request_transport_evaluations",sq.transport_evaluations,0);
  eq("search/request_Lean_status",sq.Lean_status,"UNCOMPILED");
  eq("search/inherited_gap",im.numeric_base_to_typed_DFA_correspondence,"PENDING_INHERITED_GAP");
  const failures=out.filter(x=>x.status==="FAIL");
  return {schema:"p196.independent.nine_alias398.current_source_checks.v1",status:failures.length?"CURRENT_SOURCE_REVIEW_HAS_FAILED_OBLIGATIONS":"PASS_CURRENT_SOURCE_BINDINGS",passed:out.length-failures.length,failed:failures.length,checks:out,
    subject_programs_evaluated:0,constructor_calls:0,search_calls:0,transport_calls:0,physical_evaluations:0,old_checks_replayed:0,compiler_calls:0,original_calls:0,decoder_calls:0};
}