function(I) {
  const H = eval(I.hash_code);
  const part = eval("("+I.part_extractor+")");
  const first = eval("("+I.first_extractor+")");
  const checks = [];
  const add=(name,ok,detail)=>checks.push({name,passed:!!ok,detail});
  const get=k=>I.artifacts[k].text;
  const raw=get("raw_source"), audit=get("raw_audit"), actual=get("actual_source"), actualAudit=get("actual_audit");
  const parent=part(get("global_source"),"theorem actual196000_terminal100_seven_global_fifth");
  const parentAudit=part(get("global_audit"),"example");
  const act=part(actual,"theorem actual196000_terminal100_seven_excluded");
  const actAudit=part(actualAudit,"example");
  const examplePositions=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
  function names(header) {
    let result=[],i=0;
    while(i<header.length){
      if(!"([{".includes(header[i])){i++;continue;}
      const start=i,stack=[header[i]];i++;
      while(i<header.length&&stack.length){
        if("([{".includes(header[i]))stack.push(header[i]);
        else if(")]}".includes(header[i]))stack.pop();
        i++;
      }
      const inner=header.slice(start+1,i-1);
      let depth=0,colon=-1;
      for(let j=0;j<inner.length;j++){
        if("([{".includes(inner[j]))depth++;
        else if(")]}".includes(inner[j]))depth--;
        else if(inner[j]===":"&&depth===0){colon=j;break;}
      }
      if(colon>=0) result.push(...inner.slice(0,colon).trim().split(/\s+/).filter(Boolean));
    }
    return result;
  }
  const identities=Object.entries(I.artifacts).map(([key,a])=>{
    const computed=H.identity(a.text);
    return {key,passed:computed.computed_git_blob===a.record.git_blob&&computed.bytes===a.record.bytes&&computed.sha256===a.record.sha256,computed,expected:a.record};
  });
  add("all_frozen_text_identities_match",identities.every(x=>x.passed),identities.map(x=>({key:x.key,passed:x.passed,git_blob:x.computed.computed_git_blob})));
  add("exact_four_raw_public_declarations",JSON.stringify([...raw.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.bindings.map(x=>x[0])));
  add("exact_four_full_raw_examples",examplePositions.length===4);
  const rawSignatures=[];
  for(let i=0;i<I.bindings.length;i++){
    const [name,args]=I.bindings[i];
    const p=part(raw,"theorem "+name), a=part(audit.slice(examplePositions[i]),"example");
    const expH=p.header.replaceAll("FiveSevenFourGrowingIncoming b H","("+I.expanded_incoming+")");
    const expR=p.result.replaceAll("FiveSevenFourGrowingIncoming b H","("+I.expanded_incoming+")");
    const observedNames=names(p.header);
    add(name+"_entire_full_contract",a.header===expH&&a.result===expR);
    add(name+"_binder_and_call_order",JSON.stringify(observedNames)===JSON.stringify(args)&&audit.includes("exact "+name+" "+args.join(" ")));
    rawSignatures.push({endpoint:name,inputs:observedNames.length,names:observedNames});
  }
  add("raw_full_input_counts_10_7_13_20",JSON.stringify(rawSignatures.map(x=>x.inputs))===JSON.stringify([10,7,13,20]));
  add("complete_prior_growing_contract_retained",part(raw,"theorem growing_eleven_nine_next_le_ten").result.trim().startsWith("FiveSevenFourGrowingIncoming b H ∧")&&audit.split(I.expanded_incoming).length-1===2);
  add("actual_original23_header_literal",act.header===parent.header&&names(act.header).length===23);
  add("actual_audit_original23_header_literal",actAudit.header===parentAudit.header&&names(actAudit.header).length===23);
  add("entire_original_global_parent_source_literal",first(act.result).first.trim()===parent.result.trim(),{characters:parent.result.length});
  add("entire_original_global_parent_expanded_audit_literal",first(actAudit.result).first.trim()===parentAudit.result.trim(),{characters:parentAudit.result.length});
  add("same_unconditional_G7_exclusion_appended",first(act.result).tail==="∧ columnSum g W 3 ≠ 7"&&first(actAudit.result).tail==="∧ columnSum g W 3 ≠ 7");
  add("actual_exact_three_direct_imports",JSON.stringify([...actual.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([
    "P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalFifth",
    "P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor",
    "P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates"]));
  add("no_later_actual_U5_exclusion_dependency",!/^import .*SevenFourSixth|^import .*SevenSevenSixth|^import .*SevenSixthTwoValues/m.test(actual));
  add("original_eleven_private_names_reused_only",raw.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)")&&
    raw.includes("let supplier := `P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction")&&
    (raw.match(/savedG7Eleven\[eleven_after_two\]/g)||[]).length===1&&
    (raw.match(/savedG7Eleven\[eleven_after_eleven\]/g)||[]).length===1&&
    !/theorem eleven_after_(two|eleven)/.test(raw));
  add("generic_A_zero_growing_bound_reused",raw.includes("growing_output_bounds\n    0 (carry b (H - 4))")&&!/^import .*TenElevenGrowingAncestorFifth/m.test(raw));
  add("S_reverse_five_and_Q_delay_four_original_indices",raw.includes("(folded_carry_transition s J 5 h5J hs.2.2.2.1).2")&&
    raw.includes("folded_delay_update q K 4 h4K hq.2.2.2.1")&&
    raw.includes("(hMapS 5 h5K).symm.trans")&&raw.includes("(hMapQ 5 h5L).symm.trans"));
  add("explicit_active_B5_S5_Q5_U5_guards",raw.includes("have h5 : 5 < H")&&raw.includes("have h5J : 5 < J")&&raw.includes("have h5K : 5 < K")&&raw.includes("have h5L : 5 < L"));
  add("actual_one_original_six_witness_selection", (actual.match(/obtain ⟨a, K, e, J, b, H, hSame, hCase⟩/g)||[]).length===1&&
    actual.includes("hIncoming hS3Raw hS4Raw")&&actual.includes("hS5 hSLow5 hSBack5 hQ4 hQLow5"));
  add("compact_flat_candidate_supplier_used_directly",actual.includes("have hCandidates := physical_flat_sixth_four_candidates")&&
    actual.includes("hUFlat hVFlat hULow5 hVLow5 hUBack5 hVBack5 hRBack5")&&
    actual.includes("candidates_above_two (u 5) hCandidates hUpper.2.2"));
  add("no_D5_D6_new_assumption_or_terminal_branch_selection",!/(hD5|hD6|hTerminalNine|hTerminalEight)/.test(act.header)&&
    !/hAllLow|GeneralGrowingNineTail|growing_sixth_nine_output_reverse_one/.test(actual));
  add("exact_five_public_axiom_requests",[...audit.matchAll(/^#print axioms /gm)].length===4&&[...actualAudit.matchAll(/^#print axioms /gm)].length===1);
  add("no_admission_or_native_evaluation",![raw,audit,actual,actualAudit].some(x=>/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(x)));
  add("selected_options_stay_bounded",[raw,audit,actual,actualAudit].every(x=>x.includes("set_option maxHeartbeats 400000")&&x.includes("set_option maxRecDepth 10000")));
  return {schema:"P196_G7_BOUNDARY_AUTHOR_FIRST_V1",scope:"DATA_ONLY_FULL_TEXT_COMPARISON",status:checks.every(x=>x.passed)?"PASS":"OBSERVED_FAILURE_PRESERVED",
    passed:checks.filter(x=>x.passed).length,total:checks.length,checks,raw_signatures:rawSignatures,actual_inputs:names(act.header),identities,
    native_calls:0,lean_parser_calls:0,proof_replay_calls:0,enumeration_calls:0,
    limitation:"Structural observations and manual mathematical/source review are not Lean acceptance. Root owns original compile, official same-object replay and complete imported-audit gates."};
}
