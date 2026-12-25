function reviewForward18(records, U, G) {
  const source = records.source.content, audit = records.audit.content;
  const oldSource = records.baseline_source.content, oldAudit = records.baseline_audit.content;
  const api = records.api.parsed || JSON.parse(records.api.content);
  const delta = records.delta.parsed || JSON.parse(records.delta.content);
  const prior = records.prior.parsed || JSON.parse(records.prior.content);
  const checks = [];
  const pin = text => { const b=U.utf8encode(text); return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}; };
  const same = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const check = (id, pass, detail) => {
    checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
    if(!pass) throw Object.assign(Error(id),{checks,id});
  };
  const identity = (r) => { const p=pin(r.content);return same(p,r.pin); };
  const matches = (s,re) => [...s.matchAll(re)].map(m=>m[0]);
  function blocks(s) {
    const ms=[...s.matchAll(/^(private )?theorem ([^\s]+)/gm)];
    return ms.map((m,i)=>({name:m[2],private:!!m[1],offset:m.index,
      text:s.slice(m.index,ms[i+1]?.index??s.indexOf("\nend ",m.index))
        .split("\n#print axioms ")[0].trimEnd()}));
  }
  function typeOf(block) {
    return block.text.slice(block.text.indexOf("\n")+1,block.text.indexOf(" := by"));
  }
  function bodyOf(block) {
    const marker=" := by\n";
    return block.text.slice(block.text.indexOf(marker)+marker.length);
  }
  function binderNames(arg) {
    let depth=0,start=-1,out=[];
    for(let i=0;i<arg.length;i++){
      if(arg[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(arg[i]===")"){depth--;if(depth===0)out.push(arg.slice(start,i).split(":")[0].trim());}
    }
    return out;
  }
  check("actual_source_identity",identity(records.source),records.source.pin);
  check("actual_audit_identity",identity(records.audit),records.audit.pin);
  check("actual_original_source_identity",identity(records.baseline_source),records.baseline_source.pin);
  check("actual_original_audit_identity",identity(records.baseline_audit),records.baseline_audit.pin);
  check("genuine_prior_review_body_identity",identity(records.prior),records.prior.pin);
  check("prior_review_source_binding",prior.source.bytes===pin(oldSource).bytes&&prior.source.sha256===pin(oldSource).sha256&&prior.source.git_blob_sha1===pin(oldSource).git_blob);
  check("prior_review_audit_binding",prior.audit.bytes===pin(oldAudit).bytes&&prior.audit.sha256===pin(oldAudit).sha256&&prior.audit.git_blob_sha1===pin(oldAudit).git_blob);
  check("prior_review_status_native_pending",prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false&&prior.checks_failed===0&&prior.blockers.length===0);
  check("five_complete_positional_patches",delta.patches.length===5);
  let forward=oldSource;
  delta.patches.forEach((p,i)=>{
    check("forward_exact_old_region_"+(i+1),forward.slice(p.offset,p.offset+p.old.length)===p.old,p.label);
    forward=forward.slice(0,p.offset)+p.new+forward.slice(p.offset+p.old.length);
  });
  check("whole_forward_source_identity",forward===source);
  let inverse=source;
  [...delta.patches].reverse().forEach((p,i)=>{
    check("inverse_exact_new_region_"+(i+1),inverse.slice(p.offset,p.offset+p.new.length)===p.new,p.label);
    inverse=inverse.slice(0,p.offset)+p.old+inverse.slice(p.offset+p.new.length);
  });
  check("whole_inverse_source_identity",inverse===oldSource);
  const nb=blocks(source),ob=blocks(oldSource);
  const kept=ob.filter(b=>b.private&&b.name!=="actual_nine_nine_trace");
  const retained=kept.map(b=>{
    check("unchanged_private_"+b.name,b.text===nb.find(n=>n.name===b.name)?.text);
    return {name:b.name,...pin(b.text)};
  });
  check("exactly_27_retained_private_blocks",retained.length===27);
  check("old_28_new_33_private_theorems",ob.filter(b=>b.private).length===28&&nb.filter(b=>b.private).length===33);
  check("only_existing_trace_modified",ob.filter(b=>b.private&&b.text!==nb.find(n=>n.name===b.name)?.text).map(b=>b.name).join()==="actual_nine_nine_trace");
  check("exact_three_imports",same(matches(source,/^import .*$/gm),matches(oldSource,/^import .*$/gm))&&matches(source,/^import .*$/gm).length===3);
  check("exact_all_source_options",same(matches(source,/^set_option .*$/gm),matches(oldSource,/^set_option .*$/gm)));
  check("exact_source_header_before_documentation",source.slice(0,source.indexOf("/-!"))===oldSource.slice(0,oldSource.indexOf("/-!")));
  check("whole_old_audit_is_exact_prefix",audit.startsWith(oldAudit));
  check("exact_audit_import_and_options",same(matches(audit,/^(?:import |set_option ).*$/gm),matches(oldAudit,/^(?:import |set_option ).*$/gm)));
  const pub=nb.filter(b=>!b.private),oldPub=ob.filter(b=>!b.private);
  const endpoints=pub.map(b=>api.module+"."+b.name);
  check("ordered_two_endpoint_inventory",pub.length===2&&same(endpoints,api.endpoints));
  check("source_print_axioms_exact",same(matches(source,/^#print axioms .*$/gm).map(x=>x.slice("#print axioms ".length)),endpoints));
  check("audit_print_axioms_exact",same(matches(audit,/^#print axioms .*$/gm).map(x=>x.slice("#print axioms ".length)),endpoints));
  const examples=[...audit.matchAll(/^example\n/gm)];
  check("exactly_two_full_imported_examples",examples.length===2);
  const fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},typeInventory=[];
  const expectedArgs=["s","L","ha","hL","hclock","hheads","hthird","_hterminal","hs3","hs4","hq3"];
  pub.forEach((b,i)=>{
    const raw=typeOf(b),start=examples[i].index+"example\n".length,end=audit.indexOf(" := by",start),expanded=audit.slice(start,end);
    check("raw_full_type_equal_"+(i+1),raw===expanded);
    check("trimmed_full_type_equal_"+(i+1),raw.trim()===expanded.trim());
    check("author_full_type_raw_equal_"+(i+1),raw===api.full_public_types[endpoints[i]]);
    const p=pin(raw);
    check("author_full_type_identity_"+(i+1),p.bytes===api.type_identities[i].bytes&&p.sha256===api.type_identities[i].sha256);
    const argument=raw.slice(0,raw.indexOf(" :\n    s 5 = 1"));
    check("exact_original_argument_block_"+(i+1),argument===api.original_argument_block);
    check("eleven_original_arguments_"+(i+1),same(binderNames(argument),expectedArgs));
    const callMarker="  exact "+b.name+" ";
    const callStart=audit.indexOf(callMarker,end);
    const callEnd=audit.indexOf("\n",callStart);
    const call=audit.slice(callStart,callEnd);
    check("imported_audit_exact_application_"+(i+1),call===callMarker+expectedArgs.join(" "));
    check("two_conclusion_side_conditions_"+(i+1),raw.includes("s 5 = 1 → (iterPairs s L 6).2 4 = 18 →"));
    fullPublic[endpoints[i]]=raw.trim();fullExpanded[endpoints[i]]=expanded.trim();
    rawPublic[endpoints[i]]=raw;rawExpanded[endpoints[i]]=expanded;
    typeInventory.push({endpoint:endpoints[i],raw_type:p,trimmed_type:pin(raw.trim()),audit_arguments:expectedArgs,explicit_argument_count:11,conclusion_side_conditions:2});
  });
  check("old_public_type_byte_exact",typeOf(oldPub[0])===typeOf(pub[0]));
  const shared=nb.find(b=>b.name==="nine_step_detailed_terminal_trace");
  const sharedBody=bodyOf(shared),oldBody=bodyOf(oldPub[0]);
  const oldFinal="  exact hE0";
  check("old_public_body_end_is_single_projection",oldBody.endsWith(oldFinal));
  const priorPrefix=oldBody.slice(0,-oldFinal.length);
  const expectedPrefix=priorPrefix.replace(
    "  obtain ⟨hs2, hb0zero, hx1, hx2, hx3, hx4, hx5⟩ :=",
    "  obtain ⟨hs2, hb0zero, hx1, hx2, hx3, hx4, hx5, hthird6⟩ :=");
  check("only_return_binding_changed_in_reused_prefix",expectedPrefix!==priorPrefix&&expectedPrefix===delta.original_detailed_actual_prefix);
  check("entire_reused_prefix_starts_shared_body",sharedBody.startsWith(expectedPrefix));
  const prefixPin=pin(expectedPrefix);
  check("shared_prefix_8418_identity",prefixPin.bytes===8418&&prefixPin.sha256==="978bcede77c596ff54213a3ad0c9765f7cc2baec373ab5dcfbc955bc3fdb2d16");
  pub.forEach((b,i)=>{
    const body=bodyOf(b);
    const call="nine_step_detailed_terminal_trace s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hfirst hfinal";
    check("public_projection_"+(i+1),body.includes(call)&&body.endsWith(")."+(i+1)));
    check("public_projection_no_arithmetic_"+(i+1),!/\bomega\b|\bdecide\b/.test(body));
  });
  const trace=nb.find(b=>b.name==="actual_nine_nine_trace").text;
  check("returned_same_row6_third",trace.includes("(iterPairs s L 5).2 3 = 14 ∧ (iterPairs s L 6).2 2 = 9")&&trace.includes("have ht6 : R 6 2 = 9")&&trace.endsWith("exact ⟨ht0, hb0zero, htd1, htd2, hd3, hd4, hd5, ht6⟩"));
  check("returned_third_uses_existing_actual_hn5",trace.includes("have h := hn5.1\n    have hb5 := hb 5\n    have hq : (14 + B 5) / 10 = 1 := by omega\n    rw [hd5, hq] at h\n    exact h"));
  const helpers=["sixth_six_explicit","fourth_after_zero_bound","terminal_fifth_cuts","terminal_sixth_profile"];
  check("four_exact_new_scalar_helpers",same(api.new_scalar_helpers,helpers)&&helpers.every(n=>nb.some(b=>b.private&&b.name===n)));
  check("new_tail_retains_same_row_and_width_aliases",typeOf(pub[1]).includes("let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2\n    let W : Nat → Nat := fun k => (iterPairs s L k).1\n    let E : Nat → Nat := fun k => carry (R k) (W k - 6)\n    let Z : Nat → Nat := fun k => R k 5"));
  check("width_seven_is_derived",sharedBody.includes("have hLseven : 7 ≤ L := by")&&!api.original_argument_block.includes("7 ≤ L"));
  check("actual_terminal_used_at_valid_fifth_index",sharedBody.includes("have hy9low : Y 9 ≤ 9 := by\n    have hwidth := (hf 9).1\n    exact _hterminal 4 (by omega)"));
  check("row7_and_row8_fifth_cuts_same_actual_rows",sharedBody.includes("terminal_fifth_cuts (C 7) (C 8) (Y 8) (Y 9)\n      (hc 7) (hc 8) hy8formula hy9formula hy9low"));
  check("terminal_sixth_call_order_exact",sharedBody.includes("terminal_sixth_profile (Z 6) (Z 8) (E 7) (E 8)\n    hz6bound (he 7) (he 8) he7cut hz8formula he8cut"));
  check("sixth_linear_call_order_exact",sharedBody.includes("sixth_six_explicit\n    (E 2) (E 4) (E 5) (Z 6) (he 2) (he 4) (he 5) hcut5 hz6formula"));
  check("actual_row7_folded_emission_call",sharedBody.includes("folded_emission_no_overflow (R 7) (W 7) 3\n      (by omega) (hr 7).2.2.2.1 hg7"));
  check("source_no_placeholders_or_added_axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("audit_no_placeholders_or_added_axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(audit));
  check("no_executable_evaluation_command",!/^#(?:eval|eval!)\b/m.test(source));
  check("native_status_not_asserted",api.native_acceptance===false&&delta.native_acceptance===false);
  check("foundation_exact_accepted_identity",pin(records.foundation.content).bytes===218799&&pin(records.foundation.content).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  check("foundation_folded_emission_actual_signature",records.foundation.content.includes("theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :"));
  check("foundation_carry_zero_ordinary_def",records.foundation.content.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  const carryOffset=records.foundation.content.indexOf("def carry (");
  const emissionOffset=records.foundation.content.indexOf("theorem folded_emission_no_overflow");
  check("carry_namespace_is_DecimalDigits",records.foundation.content.lastIndexOf("namespace DecimalDigits",carryOffset)>records.foundation.content.lastIndexOf("end DecimalDigits",carryOffset));
  check("emission_namespace_is_FoldedDecimal",records.foundation.content.lastIndexOf("namespace FoldedDecimal",emissionOffset)>records.foundation.content.lastIndexOf("end FoldedDecimal",emissionOffset));
  check("official_rw_macro_reducible_reflexivity",records.lean_tactics.content.includes("(try (with_reducible rfl))"));
  check("official_rewrite_local_and_target_dispatch",records.lean_rw.content.includes("(rewriteLocalDecl term symm · cfg)")&&records.lean_rw.content.includes("(rewriteTarget term symm cfg)"));
  return {checks,checks_passed:checks.length,checks_failed:0,retained_private_blocks:retained,
    types:typeInventory,full_public_types:fullPublic,full_expanded_types:fullExpanded,
    raw_full_public_types:rawPublic,raw_full_expanded_types:rawExpanded,
    argument_block:api.original_argument_block,argument_pin:pin(api.original_argument_block),
    shared_prefix_pin:prefixPin,new_private_helpers:helpers.map(name=>({name,body:nb.find(b=>b.name===name).text,...pin(nb.find(b=>b.name===name).text)})),
    prior_review_checks_reused:prior.checks_passed,prior_review_findings_reused:prior.findings_passed};
}
