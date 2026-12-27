function reviewNineAlias398ActualOutput(c, previous, diagnosis, collision, invocation, request, contract) {
  const checks=[], coordinates=[], rowAudits=[], aliases=[], memo=new Map();
  const stringify=x=>JSON.stringify(x);
  function check(id,actual,expected){const pass=stringify(actual)===stringify(expected);checks.push({id,pass,actual,expected});return pass;}
  const projectMap=[383,381,180,180,144,144,340,340,340,267,267,100,100];
  const prefixFamilies={383:[17,4],381:[8,12],180:[8,8],144:[6,10],340:[16,16],267:[13,0],100:[4,4]};
  function project(t){return t<385?t:projectMap[t-385];}
  function classify(xs,oldTag,label){
    const key=stringify(xs),prior=memo.get(key);
    if(prior){check(label+":reused-old-tag",oldTag,prior.oldTag);return prior.newTag;}
    let color=oldTag;
    if(xs.length>=3&&prefixFamilies[oldTag]){
      check(label+":selected-prefix",xs.slice(0,2),prefixFamilies[oldTag]);
      const third=xs[2],fourth=xs[3];
      const table={
        383:third===13?385:383,
        381:third===14?386:381,
        180:third===4?387:388,
        144:third===3?389:390,
        340:third===4?(xs.length===3?391:fourth===9?393:392):392,
        267:third===11?394:395,
        100:third===7?396:397
      };
      color=table[oldTag];
    }
    memo.set(key,{oldTag,newTag:color,firstFour:xs.slice(0,4),length:xs.length});
    return color;
  }
  function coordinate(label,oldState,newState,word,record){
    const safe=Number.isSafeInteger(oldState)&&oldState>=0&&oldState<previous.states&&Number.isSafeInteger(newState)&&newState>=0&&newState<c.states;
    check(label+":safe-component-range",safe,true);
    if(!safe)return null;
    const old=BigInt(oldState),neu=BigInt(newState);
    const oldSuffix=Number(old%32n),oldInner=old/32n,oldLength=Number(oldInner%3n),oldRegister=oldInner/3n,oldTag=Number(oldRegister%385n),oldTrie=oldRegister/385n;
    const suffix=Number(neu%32n),inner=neu/32n,length=Number(inner%3n),reg=inner/3n,tag=Number(reg%398n),trie=reg/398n;
    const proj=32n*(3n*(385n*trie+BigInt(project(tag)))+BigInt(length))+BigInt(suffix);
    const expectedTag=classify(word.pairs,oldTag,label);
    check(label+":preserved-components",{suffix,length,trie:trie.toString()},{suffix:oldSuffix,length:oldLength,trie:oldTrie.toString()});
    check(label+":inverse-projection",proj.toString(),old.toString());
    check(label+":selected-bounded-prefix",tag,expectedTag);
    check(label+":projected-prefix",project(tag),oldTag);
    check(label+":trie-bound",trie>=0n&&trie<31356317480n,true);
    if(record){
      check(label+":stored-coordinates",{suffixTag:record.suffixTag,lengthResidue:record.lengthResidue,trieState:record.trieState,prefixTag:record.prefixTag,registerState:record.registerState},{suffixTag:suffix,lengthResidue:length,trieState:Number(trie),prefixTag:tag,registerState:Number(reg)});
      const center=word.center===null?0:word.center/2+1;
      check(label+":center",{terminalSlot:record.terminalSlot,slot:record.slot,slotKey:record.slotKey},{terminalSlot:center,slot:{state:newState,centerSlot:center},slotKey:String(newState)+","+String(center)});
      check(label+":center-range",Number.isInteger(center)&&center>=0&&center<11,true);
    }
    const result={label,oldState,newState,oldPrefixTag:oldTag,prefixTag:tag,suffix,length,trie:trie.toString(),inverse:proj.toString(),expectedPrefixTag:expectedTag};
    coordinates.push(result);return result;
  }
  check("schema",c.schema,contract.expected.schema);
  check("status",c.status,contract.expected.status);
  check("states",c.states,1198062178275840);
  check("state-product",(31356317480n*398n*3n*32n).toString(),String(c.states));
  check("slot-cardinality",(BigInt(c.states)*11n).toString(),c.slotCountDecimal);
  check("slot-cardinality-larger-than-safe-Number",BigInt(c.slotCountDecimal)>BigInt(Number.MAX_SAFE_INTEGER),true);
  check("initial-and-coordinate-radices",[c.initial,c.registerStates,c.prefixRegisterStates,c.modulus],[0,32,398,3]);
  check("positive-count",c.accepted.positives.length,11);
  check("negative-count",c.accepted.negatives.length,258);
  check("inherited-positive-count",previous.accepted.positives.length,11);
  check("inherited-negative-count",previous.accepted.negatives.length,257);
  check("exact-new-source",invocation.source.git_blob,request.source.git_blob);
  check("reserved-body-actor",invocation.actor,"/root/lean_environment");
  check("body-call-counts",invocation.execution.counters,{runtime_source_initializations:1,tuple_codec_source_initializations:1,tuple_factory_calls:1,constructor_body_invocations:1,search_calls:0,physical_evaluations:0,old_DFA_word_runs:0,old_product_replays:0,old_proof_replays:0,parse_only_replays:0,retries:0});
  check("closed-attempt",invocation.current_attempt_closed,true);
  check("whole-output-before-interpretation",invocation.entire_output_saved_and_read_back_before_interpretation,true);
  check("current-search0",invocation.search_calls,0);
  check("pending-Lean-status",c.Lean_status,"UNCOMPILED");
  check("pending-numeric-to-typed-gap",c.numeric_base_to_typed_DFA_correspondence,"PENDING_INHERITED_GAP");
  check("no-FULL",c.full_kernel_acceptance,false);
  check("P196",c.P196,"UNRESOLVED");
  check("tuple-encoding",c.encoding,{individual_state_safe:true,individual_slot_Number_safe:false,slot_keys:"state,centerSlot",product_keys:"physical,inputState,outputState",numeric_pair_packing:false});
  const replaced=new Set(["state","prefixTag","registerState","slot","slotKey","coordinate_derivation"]);
  for(const group of ["positives","negatives"]){
    previous.accepted[group].forEach((old,i)=>{
      const row=c.accepted[group][i],label=group+":"+i;
      check(label+":preserved-prior-fields",Object.fromEntries(Object.entries(row).filter(([k])=>!replaced.has(k)&&k!=="historical_rolling32")),Object.fromEntries(Object.entries(old).filter(([k])=>!replaced.has(k))));
      check(label+":exact-old-history",row.historical_rolling32,{state:old.state,slot:old.slot,slotKey:old.slotKey,prefixTag:old.prefixTag,registerState:old.registerState});
      const co=coordinate(label,old.state,row.state,row.word,row);
      rowAudits.push({group,index:i,coordinate:co,retained_word_exact:stringify(row.word)===stringify(old.word)});
    });
  }
  const added=c.accepted.negatives[257],supplier=previous.observedAliasFamily[8];
  check("collision-FULL",collision.full_kernel_acceptance,true);
  check("collision-FULL-status",collision.status,"FULL");
  check("collision-source",collision.source.git_blob,"b4c8af1a4eaa390d170acc90c23cd7e198113375");
  check("collision-object",collision.object.git_blob,"8054f4c36b3d6c36cb08492f75c40e13945e82d8");
  check("new-negative-word",added.word,collision.mathematical_scope.negative_word);
  check("saved-head-word",supplier.physicalInput,added.word);
  check("saved-head-old-state",supplier.inputState,298480037068576);
  check("new-head-not-in-prior-negatives",previous.accepted.negatives.some(r=>stringify(r.word)===stringify(added.word)),false);
  coordinate("new-negative-head",supplier.inputState,added.state,added.word,added);
  check("new-negative-supplier",added.supplier,{commit:"d48325d6e750540a47059cb497a0ac2a8afb503c",root_record_git:"a682faadd7ab709b2f2b23456192ece0f19098a4",endpoint:"Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001.negative_rejected",requires:["Closed M","Safe M"],original_seed_or_orbit_claim:false});
  check("new-negative-history",{state:added.historical_rolling32.state,prefixTag:added.historical_rolling32.prefixTag},{state:298480037068576,prefixTag:267});
  const acceptedChanged=new Set(["positives","negatives","existing_frontier_batches","current_forced_negative","proof_suppliers","historical_rolling32_candidate"]);
  check("other-accepted-metadata",Object.fromEntries(Object.entries(c.accepted).filter(([k])=>!acceptedChanged.has(k))),Object.fromEntries(Object.entries(previous.accepted).filter(([k])=>!acceptedChanged.has(k))));
  check("prior-suppliers",Object.fromEntries(Object.entries(c.accepted.proof_suppliers).filter(([k])=>k!=="six_row_negative")),previous.accepted.proof_suppliers);
  check("new-supplier-head-only",c.accepted.proof_suppliers.six_row_negative.only_exported_head_added,true);
  check("new-frontier-inactive",c.accepted.existing_frontier_batches,0);
  check("old-rolling32-retired",c.accepted.historical_rolling32_candidate,{status:"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS",commit:diagnosis.rejectedCommit});
  check("old-inactive-evidence-retained",c.historical_inactive_pending_evidence,previous.inactive_pending_evidence);
  check("terminal-uncompiled-supplier-excluded",c.inactive_pending_evidence.terminal_chain_source,"a8f89597f5ee73573bb711d85fcf3eb200f9ac97");
  check("alias-count",c.observedAliasFamily.length,18);
  previous.observedAliasFamily.forEach((old,i)=>{
    const a=c.observedAliasFamily[i],label="old-alias:"+i;
    check(label+":history",a.historical_rolling32,old);
    check(label+":words",[a.acceptedWord,a.physicalInput],[old.acceptedWord,old.physicalInput]);
    const l=coordinate(label+":left",old.acceptedState,a.acceptedState,a.acceptedWord,null),r=coordinate(label+":right",old.inputState,a.inputState,a.physicalInput,null);
    check(label+":separated",a.acceptedState!==a.inputState&&a.separated,true);
    check(label+":tags",[a.acceptedTag,a.inputTag,a.acceptedPrefixTag,a.inputPrefixTag],[l.suffix,r.suffix,l.prefixTag,r.prefixTag]);
    aliases.push({label,acceptedPrefixTag:a.acceptedPrefixTag,inputPrefixTag:a.inputPrefixTag,acceptedState:a.acceptedState,inputState:a.inputState});
  });
  diagnosis.aliases.forEach((old,i)=>{
    const a=c.observedAliasFamily[i+9],label="new-alias:"+i;
    check(label+":history",a.historical_rolling32,{state:old.retainedTags.state,aliasIndex:old.index,beforeImplication:old.beforeImplication,rejectionCommit:diagnosis.rejectedCommit});
    check(label+":words",[a.acceptedWord,a.physicalInput],[old.acceptedWord,old.physicalInput]);
    const l=coordinate(label+":left",old.retainedTags.state,a.acceptedState,a.acceptedWord,null),r=coordinate(label+":right",old.retainedTags.state,a.inputState,a.physicalInput,null);
    check(label+":separated",a.acceptedState!==a.inputState&&a.separated,true);
    check(label+":frozen-colors",[a.acceptedPrefixTag,a.inputPrefixTag],old.proposedColors);
    check(label+":suffix-preserved",[a.acceptedTag,a.inputTag],[l.suffix,r.suffix]);
    aliases.push({label,acceptedPrefixTag:a.acceptedPrefixTag,inputPrefixTag:a.inputPrefixTag,acceptedState:a.acceptedState,inputState:a.inputState});
  });
  const negativeByTuple=new Map();
  c.accepted.negatives.forEach((r,i)=>{const key=String(r.state)+","+String(r.terminalSlot);if(!negativeByTuple.has(key))negativeByTuple.set(key,[]);negativeByTuple.get(key).push(i);});
  const conflicts=c.accepted.positives.flatMap((r,i)=>negativeByTuple.has(r.slotKey)?[{positive:i,negativeIndices:negativeByTuple.get(r.slotKey),slot:r.slot,slotKey:r.slotKey}]:[]);
  check("conflicts-complete",c.positiveNegativeConflicts,conflicts);
  check("forced-negative-metadata",c.accepted.current_forced_negative,conflicts);
  check("saved-projection-count",c.counters.new_state_projection_checks,coordinates.length);
  check("saved-unique-word-count",c.counters.newly_extended_unique_word_tags,memo.size);
  check("saved-reused-word-count",c.counters.reused_current_word_tags,coordinates.length-memo.size);
  check("old-and-new-alias-counters",[c.counters.preserved_old_alias_pairs,c.counters.newly_separated_saved_alias_pairs],[9,9]);
  check("retained-row-counter",c.counters.retained_obligation_rows,268);
  check("total-row-counter",c.counters.transported_obligation_rows,269);
  check("only-one-new-negative-head",c.counters.added_accepted_negative_heads,1);
  for(const k of ["physical_evaluations","old_DFA_word_runs","old_product_replays","old_proof_replays"])check("no-replay:"+k,c.counters[k],0);
  check("pending-tag391",c.rules.pending_new_tag,391);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.root.nine_alias398.independent_actual_output_comparison.v1",status:failed.length?"FAIL_CURRENT_OUTPUT":"PASS_CURRENT_OUTPUT",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,coordinates,rowAudits,aliases,unique_literal_prefix_classifications:memo.size,conflicts,retained_rows:268,new_negative_heads:1,total_rows:269,positive_rows:11,negative_rows:258,preserved_old_alias_pairs:9,new_alias_pairs:9,constructor_replays:0,search_calls:0,physical_evaluations:0,old_DFA_word_runs:0,old_product_replays:0,Lean_status:"UNCOMPILED",numeric_to_typed_correspondence:"PENDING_INHERITED_GAP",full_kernel_acceptance:false,P196:"UNRESOLVED"};
}