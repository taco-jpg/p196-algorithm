function bindForward81OriginalAPIs(input,H,extract) {
  const checks=[],records=[];
  const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const mapping=[["exceptional_prefix","ExceptionalPrefix",["partialRaw","partialEdgeB"]],["prefix_window_caps","PrefixWindowCaps",["profileWidth","caps_window_partial_edge"]],["finite_defs","ClockZeroFiveRowCellFiniteDefs",["Boundary","cellB","CaseClosed"]],["spec","Spec",["advance","clock","norm"]]];
  for(const [key,moduleShort,names] of mapping){
    const module="P196.W20ScalarT240."+moduleShort,r=input.sources[key],ds=extract(r.text);
    check("source_identity:"+module,JSON.stringify(H.pin(r.text))===JSON.stringify(r.pin));
    const graphRow=input.graph.original_records.find(x=>x.module===module);
    if(graphRow)check("retained_original_source:"+module,(graphRow.record.source?.sha256??graphRow.record.source_sha256)===r.pin.sha256,graphRow.record);
    for(const name of names){
      const d=ds.find(x=>x.name===name);check("declaration_found:"+module+":"+name,!!d);
      const previous=input.called.records.find(x=>x.module===module&&x.name===name);
      if(previous)check("complete_prior_api_exact:"+module+":"+name,previous.full===d.full&&previous.source.git_blob===r.pin.git_blob);
      if(name==="norm"){d.type="def norm : List Nat → Nat → List Nat × Nat";d.body=d.full.slice(d.type.length).trim();d.type_pin=H.pin(d.type);d.body_pin=H.pin(d.body);}
      records.push({module,source:r.pin,...d,...(graphRow?{original_record:graphRow.record}:{}),prior_descriptor:previous??null});
    }
  }
  const generic=input.sources.generic.text;
  check("generic_five_qualified_bits",generic.includes("∀ cQ cR cS cT cU : Fin 2,"));
  check("generic_source_bit_index",generic.includes("selectRows cQ.val cR.val cS.val srcs"));
  check("generic_target_bit_index",generic.includes("selectTree cS.val cT.val cU.val dsts"));
  check("generic_four_actual_edges",["partialEdgeB s q r","partialEdgeB (s+1) r z","partialEdgeB (s+2) z t","partialEdgeB (s+3) t u"].every(s=>generic.includes(s)));
  check("generic_requires_interior",generic.includes("(s : Nat) (hs : s≤49) (hodd : s%2=1)")&&generic.includes("(k : Nat) (hk2 : 2≤k) (hkw : k<width)"));
  const old=input.sources.old_guard.text,restrict=input.sources.restriction_guard.text;
  check("target_guard_unconditional_terminal_intervals",old.includes("if 45≤s ∧ s≤53")&&old.includes("q.take (profileWidth s)∈Terminal53.terminalDomain s"));
  check("target_guard_actual_final_pair",old.includes("if s=53")&&old.includes("(q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain"));
  check("restriction_full_phase27_prefix",restrict.includes("if s = 27 then decide (q.take 7 = [14,13,6,4,6,5,2]) else true"));
  check("restriction_phase36_thirteen",restrict.includes("if s = 36 then decide (q.getD 4 0 = 13) else true"));
  check("restriction_phase45_old_global_cut",restrict.includes("q.take 4 ∈ Terminal53.terminalDomain 45")&&restrict.includes("q.take 4 ≠ [4,5,10,9]"));
  check("no_conditional_A_or_late_masks",!/(?:s\s*=\s*(?:55|56|57)|TwelveFourteen|fourRow)/.test(old+restrict));
  check("accepted_tree_soundness_no_order_premise",input.sources.prefix_tree.text.includes("contains q tree = true → q ∈ members tree := by")&&!input.sources.prefix_tree.text.includes("Sorted"));
  return {schema:"P196.forward81-original-api-supplement.v1",status:"FULL_API_SOURCE_BINDING_PASS_METADATA_ONLY",checks,check_count:checks.length,records,notes:[{kind:"metadata_attribution",module:"P196.W20ScalarT240.PrefixWindowCaps",name:"profileWidth",status:"CONFIRMED_FROM_COMPLETE_ORIGINAL_SOURCE"},{kind:"metadata_signature_split",module:"P196.W20ScalarT240.Spec",name:"norm",previous_record_retained:true,source_bytes_changed:false,correct_signature:"def norm : List Nat → Nat → List Nat × Nat",status:"CORRECT_SEMANTIC_BOUNDARY_USED_IN_THIS_SUPPLEMENT"}],import_graph_pin:input.graphPin,called_descriptor_pin:input.calledPin,model_calls:0,native_invocations:0,original_object_reads:0,scope:"Finite81 direct contract and original definition provenance; generic actual proof is a separate independent peer."};
}