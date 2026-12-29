function inspect(input) {
  const parts = eval("(" + input.extractors.parts + ")");
  const unparen = eval("(" + input.extractors.unparen + ")");
  const split = eval("(" + input.extractors.split + ")");
  const norm = s => s.replace(/\s+/g, "");
  const B = input.bodies;
  const checks = [];
  function check(id, pass, evidence) { checks.push({id, pass:!!pass, evidence}); }
  function examples(body) { return [...body.matchAll(/^example\b/gm)].map(m => parts(body.slice(m.index), "example")); }
  function definition(body, name) {
    const a = body.indexOf("def " + name + " ");
    if(a < 0) throw Error("definition missing " + name);
    const start=body.indexOf(" : Prop :=",a);
    if(start < 0) throw Error("Prop body missing " + name);
    const tail=body.slice(start+" : Prop :=".length);
    const next=tail.search(/\n(?:def |theorem |private theorem |macro |\/--|#print|end )/);
    return (next < 0 ? tail : tail.slice(0,next)).trim();
  }
  function lambda(binders, body, args) { return "((fun " + binders + " =>\n  " + body + ") " + args + ")"; }
  function groupCount(header) {
    let d=0,n=0;
    for(let i=0;i<header.length;i++) {
      if(header[i]==="(") { if(d===0){let j=i+1;while(j<header.length&&header[j]!==":")j++;n+=header.slice(i+1,j).trim().split(/\s+/).length;} d++;}
      else if(header[i]===")") d--;
    }
    return n;
  }
  function project(result,path) { let r=result; for(const c of path) r=split(r)[Number(c)-1]; return r; }
  function existsBody(s) { s=unparen(s);const p="∃ a K e J b H,";if(!s.startsWith(p))throw Error("SAME tuple mismatch");return unparen(s.slice(p.length)); }
  const n1="physical_nine_thirteen_four_sixth_ports";
  const n2="physical_nine_thirteen_four_ancestor_sixth";
  const na="actual196000_terminal100_nine_thirteen_four_sixth";
  const np="actual196000_terminal100_nine_four_sixth";
  const r1=parts(B.raw,"theorem "+n1),r2=parts(B.raw,"theorem "+n2);
  const a=parts(B.actual,"theorem "+na),p=parts(B.parent,"theorem "+np);
  const ra=examples(B.rawAudit),aa=examples(B.actualAudit),pa=examples(B.parentAudit);
  check("selected_four_original_blob_identities",Object.entries(input.selection).every(([k,v])=>input.identities[k].computed_git_blob===v),input.selection);
  check("exact_public_endpoint_sets",JSON.stringify([...B.raw.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify([n1,n2])&&JSON.stringify([...B.actual.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify([na]),[n1,n2,na]);
  check("full_input_counts_12_14_21",groupCount(r1.header)===12&&groupCount(r2.header)===14&&groupCount(a.header)===21,[groupCount(r1.header),groupCount(r2.header),groupCount(a.header)]);
  check("four_raw_two_actual_examples",ra.length===4&&aa.length===2&&pa.length===2,[ra.length,aa.length,pa.length]);
  check("raw12_named_complete_type",norm(r1.statement)===norm(ra[0].statement),"Complete header and result, whitespace only");
  check("raw14_named_complete_type",norm(r2.statement)===norm(ra[2].statement),"Complete header and result, whitespace only");
  check("actual21_named_complete_type",norm(a.statement)===norm(aa[0].statement),"Complete header and entire nested result");
  check("original21_header_unchanged",a.header===p.header&&norm(a.header)===norm(aa[1].header),"Literal parent header; expanded audit same 21 inputs");
  const state=definition(B.spatial,"NeutralFlatState");
  const upstream=definition(B.raw,"NineThirteenFourUpstream");
  const ancestor=definition(B.raw,"NineThirteenFourAncestorSixth");
  const cases=definition(B.matched,"NineThirteenAncestorCases");
  const fifth=definition(B.matched,"NineThirteenAncestorFifth");
  const bounds=definition(B.bounds,"SevenSixthAncestorBounds");
  check("state_definition_matches_prior_independent_source",state===input.previous_state_body,"Exact existing NeutralFlatState body");
  const eState="("+state.replace(/\bi\b/g,"3")+")";
  const eUp=lambda("(u : Nat → Nat) (L : Nat)",upstream,"u L");
  const eCases=lambda("(a q s x z low : Nat)",cases,"(u 4) (q 4) (s 4) (carry q (K - 4)) (carry s (J - 5)) (carry q 5)");
  const fifthExpanded=fifth.replace(/NineThirteenAncestorCases \(u 4\) \(q 4\) \(s 4\)\s*\(carry q \(K - 4\)\) \(carry s \(J - 5\)\) \(carry q 5\)/,eCases);
  const eHistory=lambda("(s q u : Nat → Nat) (J K L : Nat)",input.previous_history_expansion,"s q u J K L");
  const eFifth=lambda("(s q u : Nat → Nat) (J K : Nat)",fifthExpanded,"s q u J K");
  const eBounds=lambda("(s q u : Nat → Nat)",bounds,"s q u");
  const eAncestor=lambda("(s q u : Nat → Nat) (J K : Nat)",ancestor,"s q u J K");
  check("raw12_expanded_input_complete",norm(r1.header.replace("NeutralFlatState u L 3",eState))===norm(ra[1].header),"Same six original ordinary/reflected state coordinates at index3");
  check("raw12_expanded_result_complete",norm(eUp)===norm(ra[1].result),"All18 value/carry clauses expanded directly from selected definition");
  const replacements=[["AncestorHistory s q u J K L",eHistory],["NineThirteenAncestorFifth s q u J K",eFifth],["SevenSixthAncestorBounds s q u",eBounds],["NineThirteenFourAncestorSixth s q u J K",eAncestor]];
  function expand14(s){for(const [x,y] of replacements)s=s.split(x).join(y);return s;}
  check("raw14_expanded_input_complete",norm(expand14(r2.header))===norm(ra[3].header),"Full existing history, four-case prior, both bound arms and original supplied rows");
  check("raw14_expanded_result_complete",norm(expand14(r2.result))===norm(ra[3].result),"All three whole old contracts retained before new matched result");
  check("raw14_unnormalized_parent_retention",r2.result.trim().startsWith("AncestorHistory s q u J K L ∧ NineThirteenAncestorFifth s q u J K ∧\n    SevenSixthAncestorBounds s q u ∧"),"Whole named original contracts");
  check("entire_actual_parent_retained",unparen(split(a.result)[0])===unparen(p.result),{source_parent_chars:unparen(p.result).length});
  check("entire_expanded_parent_retained",unparen(split(aa[1].result)[0])===unparen(pa[1].result),{expanded_parent_chars:unparen(pa[1].result).length});
  const oldWitness=existsBody(project(p.result,"12"));
  const newWitness=existsBody(split(a.result)[1]);
  const oldExpandedWitness=existsBody(project(pa[1].result,"12"));
  const newExpandedWitness=existsBody(split(aa[1].result)[1]);
  check("same_original_six_witness_body_retained",unparen(split(newWitness)[0])===oldWitness,{chars:oldWitness.length});
  check("same_expanded_six_witness_body_retained",unparen(split(newExpandedWitness)[0])===oldExpandedWitness,{chars:oldExpandedWitness.length});
  const consequence=split(newWitness)[1];
  const expConsequence=consequence
    .replace("NineThirteenFourUpstream (columnSum p L) L",lambda("(u : Nat → Nat) (L : Nat)",upstream,"(columnSum p L) L"))
    .replace(/NineThirteenFourAncestorSixth \(columnSum e J\) \(columnSum a K\)\s*\(columnSum p L\) J K/,lambda("(s q u : Nat → Nat) (J K : Nat)",ancestor,"(columnSum e J) (columnSum a K) (columnSum p L) J K"));
  check("actual_new_complete_expansion",norm(unparen(expConsequence))===norm(unparen(split(newExpandedWitness)[1])),"No erased hypothesis, branch, state coordinate or carry");
  check("actual_guard_is_original_G9_U13_G4",norm(consequence).startsWith("columnSumgW3=9→columnSumpL3=13→columnSumgW4=4→"),"The consequence is conditional; no new actual input");
  check("private_existing_exit_api_reused",B.raw.includes("savedNineFourExit[thirteen_exit_ports]")&&B.raw.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)")&&B.range.includes("private theorem thirteen_exit_ports")&&!B.raw.includes("private theorem thirteen_exit_ports"),"Exact supplier private API reused once; no copied proof");
  check("generic_A4_B4_inverse_reused",B.raw.includes("Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance\n    4 4")&&B.raw.includes("hPrevious hEmit5 hCurrent"),"Actual previous/current reverse carries remain in all three relation hypotheses");
  check("growing_inverse_bound_casts",B.raw.includes("(Nat.lt_succ_of_le hQBit4)")&&B.raw.includes("(Nat.lt_succ_of_le (hq.2.2.1 5 h5K))")&&B.raw.includes("(Nat.lt_succ_of_le hQBit5)")&&B.raw.includes("(Nat.lt_succ_of_le hQBit6)"),"Explicit <2 / <19 conversions");
  check("ordinary_and_reflected_sixth_bindings",B.raw.includes("hUB6, hVB6, hRB6")&&B.raw.includes("carry q (K - 5) = (q 5 + carry q (K - 6)) / 10")&&B.raw.includes("carry s (J - 6)"),"Original widths; no shifted ancestry");
  check("active_indices_before_maps",B.raw.includes("h5K : 5 < K")&&B.raw.includes("h5J : 5 < J")&&B.raw.includes("h5L : 5 < L")&&B.raw.includes("hMapQ 5 h5L")&&B.raw.includes("hMapS 5 h5K"),"K=J and L=K+1; physical boundary J≥6");
  check("actual_selects_existing_witness_once",B.actual.includes("obtain ⟨a, K, e, J, b, H, hWitness⟩ := hPrevious.2")&&B.actual.includes("refine ⟨hOld, a, K, e, J, b, H, hWitness, ?_⟩"),"No fresh canonical witness or independently chosen bit");
  check("actual_complete_G_map_at_3_4_5",B.actual.includes("hUGMap 3 h3W")&&B.actual.includes("hUGMap 4 h4W")&&B.actual.includes("hUGMap 5 h5W")&&B.actual.includes("hWL : W = L := hSpatial.2.1"),"All raw G coordinates transported from the same canonical G");
  check("actual_physical_supplier_argument_order",B.actual.includes("hJ6 hHistory hMatched.2 hBounds hUpstream.1 hUpstream.2.1")&&B.actual.includes("exact ⟨hUpstream, hAncestor.2.2.2⟩"),"U4 and U5 from the same upstream theorem; final projection retains both matched branches");
  check("real_draft_19_edge_fixed_and_retained",B.raw.includes("have hM1 := Nat.mod_lt (b + 1)")&&B.raw.includes("have hM2 := Nat.mod_lt (b + y)")&&input.author_history.initial_scalar.includes("by_cases hEq : c = 19")&&!B.raw.includes("by_cases hEq : c = 19"),"Selected c≤18 comes from the actual sum of two remainders; old author draft preserved");
  check("both_matched_alternatives_preserved",ancestor.includes("q 5 = 4 ∧ s 5 = 11")&&ancestor.includes("q 5 = 13 ∧ s 5 = 6")&&ancestor.includes("carry s (J - 6) = 1")&&ancestor.includes("carry s (J - 6) = 0"),"Neither branch excluded");
  check("no_source_admission_bypass",![B.raw,B.rawAudit,B.actual,B.actualAudit].some(x=>/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b/m.test(x)), "No admissions, unjustified axioms, unsafe declarations or native_decide in selected artifacts");
  check("full_axiom_endpoint_lists", [n1,n2].every(n=>B.raw.includes("#print axioms "+n)&&B.rawAudit.includes("#print axioms "+n))&&B.actual.includes("#print axioms "+na)&&B.actualAudit.includes("#print axioms "+na), "All3 public endpoints in source and imported audits");
  check("source_only_operation_scope",input.native_calls===0&&input.lean_parser_calls===0&&input.author_observer_replays===0&&input.enumeration_calls===0,"No native/parser/enumeration/provider replay");
  return {schema:"p196.g9-four-sixth-ancestor-independent-first.v1",selection:input.selection,checks,passed:checks.filter(x=>x.pass).length,total:checks.length,status:checks.every(x=>x.pass)?"PASS_SOURCE_API":"REVIEW_CONCERN",derived:{source_parent_chars:unparen(p.result).length,expanded_parent_chars:unparen(pa[1].result).length,same_witness_chars:oldWitness.length,same_expanded_witness_chars:oldExpandedWitness.length,definitions:{state,upstream,ancestor,cases,fifth,bounds}},native_calls:0,lean_parser_calls:0,enumeration_calls:0};
}
