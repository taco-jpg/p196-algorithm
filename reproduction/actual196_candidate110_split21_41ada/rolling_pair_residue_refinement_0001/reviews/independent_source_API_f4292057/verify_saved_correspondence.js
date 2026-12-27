function reviewRollingPairSavedData(I) {
  const rows=[]; const parse=k=>JSON.parse(I[k].raw);
  const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  const eq=(id,a,b)=>rows.push({id,pass:stable(a)===stable(b),actual:a,expected:b});
  const need=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
  const req=parse("request"), man=parse("manifest"), old=parse("previous_construction"), prior=parse("previous_rejected"), cur=parse("construction"), call=parse("invocation"), diag=parse("diagnosis"), ranges=parse("ranges");
  const source=I.source.raw,numeric=I.numeric_source.raw,ctor=I.constructor.raw,core=I.core.raw,dfa=I.dfa.raw;
  eq("source/generic_pin",I.source.pin,req.generic_source);
  eq("source/numeric_pin",I.numeric_source.pin,req.numeric_source);
  eq("source/constructor_pin",I.constructor.pin,req.constructor);
  for(const [key,v] of Object.entries(I)){const m=man.rows.find(r=>r.git_blob===v.pin.git_blob);if(m)eq("frozen_input/"+key,v.pin,{bytes:m.bytes,sha256:m.sha256,git_blob:m.git_blob});}
  eq("source/direct_imports",source.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  eq("source/endpoint_order",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),req.generic_endpoints);
  need("source/no_proof_holes",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source.replace(/^#print axioms.*$/gm,"")),I.source.pin);
  need("source/arbitrary_N_and_Nat",source.includes("variable {N : Nat}")&&source.includes("(xs : List Nat)")&&source.includes("step s q :="),["arbitrary supplied DFA N","total Nat labels"]);
  need("source/copied_final_exact",source.includes("final s c := M.final (projectState s) c"),"No change to optional center or final predicate");
  need("source/three_explicit_seed_hypotheses",source.includes("(hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)")&&source.includes("(hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)")&&source.includes("(hseed : M.accepts ⟨[7], some 18⟩)"),"Conditional transfer only");
  need("source/core_closed_safe_match",core.includes("def Closed {N : Nat} (M : DFA N)")&&core.includes("def Safe {N : Nat} (M : DFA N)")&&core.includes("∀ L q, Admissible L q → M.accepts (foldPrefix L q)"),I.core.pin);
  need("source/dfa_api_match",dfa.includes("step : Fin N → Nat → Fin N")&&dfa.includes("final : Fin N → Option Nat → Bool")&&dfa.includes("xs.foldl M.step a")&&dfa.includes("def start {N : Nat} (M : DFA N) : Fin N := ⟨0, M.positive⟩"),I.dfa.pin);
  const st=parse("source_commit"),ct=parse("construction_commit");
  eq("lineage/source_sha",st.sha,"f4292057c4e32bd8ed85189901d77f004e0a20ab");
  eq("lineage/source_tree",st.tree.sha,"41c5a7dc386103e4e75f30bbab7f528cbba69fe7");
  eq("lineage/constructor_parent",ct.parents.map(r=>r.sha),[st.sha]);
  eq("lineage/constructor_commit",ct.sha,"30e941adeccd9b11e6d3caacd1d8a134fff7635a");
  eq("invocation/frozen_source",call.source_publication,st.sha);
  eq("invocation/constructor_pin",call.constructor,I.constructor.pin);
  eq("invocation/output_pin",call.result,I.construction.pin);
  eq("invocation/exact_one_saved_call",call.invocations,1);
  eq("invocation/source_frozen",call.source_frozen_before_invocation,true);
  eq("invocation/no_compiler",call.compiler_invocations,0);
  eq("historical/source_constructor_count",req.constructor_invocations,0);
  need("historical/counts_temporally_scoped",req.status==="SOURCE_FROZEN_BEFORE_CONSTRUCTOR"&&call.source_frozen_before_invocation,"Source metadata count 0 belongs to pre-invocation freeze; saved invocation count is 1");
  eq("prior/rejection_status",prior.status,"REJECTED_BY_FINITE_SEEDED_HORN_WITNESS");
  eq("prior/not_physical_orbit",prior.witness.physicalSeedTrajectory,false);
  eq("diagnosis/prior_alias_count",diag.aliases.length,prior.witness.aliasLinks.length);
  const leanPairs=[...source.slice(source.indexOf("def savedAliasPairs"),source.indexOf("theorem saved_alias_residues_checked")).matchAll(/\(\[([0-9,]+)\], \[([0-9,]+)\]\)/g)].map(m=>m.slice(1).map(t=>t.split(",").map(Number)));
  eq("aliases/frozen_lean_pair_count",leanPairs.length,8);
  const suffix=xs=>4*((xs.length>1?xs[xs.length-2]:0)%4)+(xs.length?xs[xs.length-1]:0)%4;
  for(let i=0;i<diag.aliases.length;i++){
    const a=diag.aliases[i],w=prior.witness.aliasLinks[i],b=cur.observedAliasFamily[i];
    eq("alias/"+i+"/saved_witness_projection",{beforeImplication:a.beforeImplication,acceptedWord:a.acceptedWord,physicalInput:a.physicalInput,commonState:a.commonState,center:a.center},{beforeImplication:w.beforeImplication,acceptedWord:w.acceptedWord,physicalInput:w.physicalInput,commonState:w.commonState,center:w.commonCenter});
    eq("alias/"+i+"/literal_lean_pair",leanPairs[i],[a.acceptedWord.pairs,a.physicalInput.pairs]);
    eq("alias/"+i+"/suffix_values",[a.suffix16Accepted,a.suffix16Input],[suffix(a.acceptedWord.pairs),suffix(a.physicalInput.pairs)]);
    need("alias/"+i+"/distinct",a.suffix16Accepted!==a.suffix16Input,[a.suffix16Accepted,a.suffix16Input]);
    eq("alias/"+i+"/saved_new_states",[b.acceptedState,b.inputState],[16*a.commonState+a.suffix16Accepted,16*a.commonState+a.suffix16Input]);
    eq("alias/"+i+"/prior_fields_retained",Object.fromEntries(Object.keys(a).map(k=>[k,b[k]])),a);
    eq("alias/"+i+"/old_state_record",b.oldCommonState,a.commonState);
  }
  eq("constructor/input_capacity",old.states,36216546689400);
  eq("constructor/output_capacity",cur.states,579464747030400);
  eq("constructor/output_slots",cur.slotCount,6374112217334400);
  eq("constructor/inherited_capacity",cur.inheritedFocusedCapacity,old.states);
  for(const k of ["inheritedRegisterCapacity","inheritedTrieCapacity","modulus","initial"])eq("constructor/retained_"+k,cur[k],old[k]);
  eq("constructor/old_row_counts",[old.accepted.positives.length,old.accepted.negatives.length],[11,257]);
  eq("constructor/new_row_counts",[cur.accepted.positives.length,cur.accepted.negatives.length],[11,257]);
  const cached=new Set(diag.aliases.flatMap(a=>[JSON.stringify(a.acceptedWord.pairs),JSON.stringify(a.physicalInput.pairs)])),words=new Set([...cached]);
  let newKeys=0;const currentSlots=[new Set(),new Set()];
  for(const [bi,group] of ["positives","negatives"].entries()){
    for(let i=0;i<old.accepted[group].length;i++){
      const a=old.accepted[group][i],b=cur.accepted[group][i],id="row/"+group+"/"+i;
      const retained=Object.keys(a).filter(k=>!["state","encodedSlot","coordinate_derivation"].includes(k));
      eq(id+"/all_prior_coordinates",Object.fromEntries(retained.map(k=>[k,b[k]])),Object.fromEntries(retained.map(k=>[k,a[k]])));
      eq(id+"/prior_identity",{state:b.historical_focused385.state,encodedSlot:b.historical_focused385.encodedSlot},{state:a.state,encodedSlot:a.encodedSlot});
      const t=suffix(a.word.pairs);
      eq(id+"/suffix",b.suffixTag,t);
      need(id+"/exact_outer_arithmetic",BigInt(b.state)===16n*BigInt(a.state)+BigInt(t)&&BigInt(b.encodedSlot)===11n*BigInt(b.state)+BigInt(a.terminalSlot),{old_state:a.state,new_state:b.state,terminal_slot:a.terminalSlot,new_slot:b.encodedSlot,tag:t});
      need(id+"/integer_bounds",[a.state,b.state,b.encodedSlot,b.terminalSlot,t].every(Number.isSafeInteger)&&a.state>=0&&a.state<old.states&&b.state>=0&&b.state<cur.states&&b.encodedSlot>=0&&b.encodedSlot<cur.slotCount&&b.terminalSlot>=0&&b.terminalSlot<11&&t>=0&&t<16,{states:cur.states,slots:cur.slotCount});
      const key=JSON.stringify(a.word.pairs);if(!words.has(key)){words.add(key);newKeys++;}
      currentSlots[bi].add(b.encodedSlot);
    }
  }
  eq("constructor/cached_tag_accounting",{new:cur.counters.new_unique_suffix_tags,reused:cur.counters.reused_saved_or_same_word_suffix_tags},{new:newKeys,reused:268-newKeys});
  eq("constructor/transport_count",cur.counters.transported_obligation_rows,268);
  eq("constructor/no_positive_negative_slot_collision",[...currentSlots[0]].filter(x=>currentSlots[1].has(x)),[]);
  eq("constructor/saved_conflict_arrays",[cur.positiveNegativeConflicts,cur.accepted.current_forced_negative],[[],[]]);
  for(const k of ["schema","proof_suppliers","historical_prior_metadata"])eq("constructor/accepted_"+k,cur.accepted[k],old.accepted[k]);
  eq("constructor/current_history",{status:cur.accepted.historical_focused385_candidate.status,commit:cur.accepted.historical_focused385_candidate.commit},{status:prior.status,commit:diag.failed_commit});
  for(const k of ["physical_evaluations","old_candidate_runs","old_product_replays","old_proof_replays"])eq("constructor/zero_"+k,cur.counters[k],0);
  eq("constructor/explicit_typed_gap",cur.numeric_base_to_typed_DFA_correspondence,"PENDING_INHERITED_GAP");
  eq("constructor/uncompiled",cur.Lean_status,"UNCOMPILED");
  eq("constructor/no_kernel_acceptance",cur.full_kernel_acceptance,false);
  need("constructor/no_old_run_calls",!/\b(?:run|step|search|decoder|compile)\s*\(/.test(ctor),"Only frozen saved-state projection, suffix arithmetic, maps and integer checks");
  need("constructor/static_guards",ctor.includes('previous.states !== 36216546689400')&&ctor.includes('diagnosis.proposed_refinement.registerStates !== 16')&&ctor.includes("Number.isSafeInteger(states)")&&ctor.includes("Number.isSafeInteger(slotCount)")&&ctor.includes("Number.isSafeInteger(encodedSlot)"),I.constructor.pin);
  eq("constructor/tuple_encoding",cur.encoding.product_keys,"full comma-separated tuples");
  eq("constructor/no_numeric_pair_packing",cur.encoding.numeric_pair_packing,false);
  eq("ranges/capacities",[ranges.states,ranges.slots,ranges.strictLimit],[cur.states,cur.slotCount,9007199254740992]);
  need("ranges/exact_new_arithmetic",BigInt(old.states)*16n===BigInt(cur.states)&&BigInt(cur.states)*11n===BigInt(cur.slotCount)&&BigInt(cur.slotCount)<9007199254740992n,"Integer-only metadata arithmetic; no numeric run");
  const ub=[...numeric.matchAll(/def intermediateUpperBounds : List Nat :=\s*\[([0-9, ]+)\]/g)][0][1].split(",").map(x=>Number(x.trim()));
  eq("ranges/literal_bounds",ub,ranges.bounds.map(r=>r.maximum));
  ranges.bounds.forEach((r,i)=>need("ranges/"+i+"/safe_integer",Number.isSafeInteger(r.maximum)&&r.maximum>=0&&r.maximum<ranges.strictLimit,r));
  eq("ranges/new_outer_maxima",ranges.bounds.slice(-5).map(r=>r.maximum),[16*(old.states-1),15,cur.states-1,11*(cur.states-1),cur.slotCount-1]);
  need("numeric/conditional_step_bound",numeric.includes("(hbase : LengthThreeFocusedPrefixCandidate0001.step (project q) symbol <")&&numeric.includes("LengthThreeFocusedPrefixCandidate0001.states) : step q symbol < states"),"No unconditional typed bound is manufactured");
  need("numeric/no_final_or_dfa_constructor",!/^def (?:final|accepts|toDFA)/m.test(numeric),"Numeric run erasure is separate from typed-DFA correspondence");
  const inv=parse("generic_import_inventory");
  eq("generic/accepted_core_import",inv.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  eq("generic/accepted_dependency_count",inv.modules.length,13);
  const coreRow=inv.modules.find(r=>r.module==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
  need("generic/core_inventory_present",!!coreRow,coreRow);
  return {schema:"P196_ROLLING_PAIR_INDEPENDENT_SAVED_DATA_COMPARISONS_V1",scope:"New source/API text and saved constructor data correspondence only; no constructor or Lean execution",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length};
}