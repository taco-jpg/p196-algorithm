function validateOpeningFourteen(input, H) {
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const s=input.source, info=H.inspectLeanSource(s), pinfo=H.inspectLeanSource(input.parent_source);
  const mod="P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenPeel";
  const raw="UniformCapLeftTailDynamics.OpeningThirteenTwelveFourteenPeel.phase4_fourteen_seven_thirteen_tail";
  const phys="UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel";
  check("exact_source_sha256",H.sha256(s)===input.expected_sha256);
  check("exact_source_utf8_bytes",H.utf8(s).length===input.expected_bytes);
  check("one_exact_direct_import",JSON.stringify(info.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel"]));
  check("two_exact_audit_endpoints",JSON.stringify(info.audits)===JSON.stringify([raw,phys]));
  check("six_complete_declaration_headers",Object.keys(info.declarations).length===6);
  check("accounting_namespace_open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("fixed_source_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
  check("no_hole_or_native_evaluator",!/(^|\s)(sorry|admit|native_decide|run_tac|by_contra)(\s|$)/m.test(s));
  check("no_new_axiom_declaration",!/^\s*axiom\s/m.test(s));
  const ph=info.declarations[phys].header;
  const oldPrefix=input.parent_header.slice(0,-2).trimEnd().replace("returning_phase0_seven_thirteen_twelve_phase4_peel","returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel");
  check("complete_old_physical_header_literal_prefix",ph.startsWith(oldPrefix+" ∧\n"));
  const body=s.slice(info.declarations[phys].start);
  const obtained=body.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim());
  const final=body.match(/\n  exact ⟨([\s\S]*?)⟩\n/)[1].split(",").map(x=>x.trim());
  check("same_155_fields_obtained_once",obtained.length===155&&JSON.stringify(obtained)===JSON.stringify(input.prior_names));
  check("same_155_fields_returned_in_order",final.length===156&&JSON.stringify(final.slice(0,155))===JSON.stringify(input.prior_names)&&final[155]==="hfourteen");
  check("single_parent_physical_supplier",(body.match(/returning_phase0_seven_thirteen_twelve_phase4_peel Q h F7 hrow7/g)||[]).length===1);
  check("conditional_actual_t7_and_F14",ph.includes("(t=7 → F7.headD 0=14 →"));
  check("same_C1_D1_E1_links",ph.includes("C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2"));
  check("actual_J_forward1_and_reverse1_ports",s.includes("(hJf : exitCarry J 1=1) (hJr : exitCarry J.reverse 1=0)"));
  check("same_bounded_phase6_word",s.includes("(h6 : phase6Residual K n=F++[4]) (hF : F.headD 0=14)"));
  check("phase6_terminal4_tail_retained",s.includes("phase6Residual L 17=F.tail++[4] ∧ F.tail≠[]"));
  check("phase4_neutral9_true_low1_retained",s.includes("phase4Tail C3 9 1=J1++[10]"));
  check("phase2_terminal16_tail_retained",s.includes("phase2Residual E3 e=D3++[16]"));
  check("same_phase3_actual_low0_high1_tail",s.includes("C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1"));
  check("true_C3_and_D3_reverse1_outlets",s.includes("exitCarry C3.reverse 1=1 ∧\n    exitCarry D3.reverse 1=1 ∧ exitCarry D3 0=1"));
  check("actual_J1_and_L_map",s.includes("exitCarry J1.reverse 1=0 ∧ exitCarry J1 0=1 ∧\n    L=N152CarrySeparation.NeutralRunInverse.aligned J1 0 1"));
  check("all_new_word_equalities",["J=8::J1","K=17::L","C=9::C3","D=4::D3","E=e::E3"].every(x=>s.includes(x)));
  check("E_source_pair_retained",s.includes("(k=2 ∨ k=11) ∧ (e=2 ∨ e=11)"));
  check("actual_nonneutral_inverse_three_calls",(s.match(/ffba_opening_phase3_aligned_head /g)||[]).length===3);
  check("accepted_preimage_three_calls",(s.match(/ffba_opening_phase4_preimage /g)||[]).length===3);
  check("raw_zero_C_branch_uses_positive_phase2",s.includes("ffba_opening_phase3_aligned_head D C3 0 0 0 0 0")&&s.includes("have hb := phase2_two_eleven_positive E k hE hk"));
  check("neutral_D4_scalar_uses_actual_quotient",s.includes("have hout : (d+r)/10=0")&&s.includes("have hcell3 : d%10+(d+r)%10=9"));
  check("all_tail_nonemptiness_explicit",["hJ1ne","hLne","hC3ne","hD3ne","hE3ne","hFtail"].every(x=>s.includes("have "+x+" :")));
  check("phase2_stability_uses_only_closed_two_pairs",s.includes("rcases hk with rfl|rfl <;> rcases he with rfl|rfl <;> decide"));
  check("new_branch_claim_is_necessity",s.includes("necessary prefix, not exclusion"));
  for(const a of input.api.private_aliases) {
    const support=Object.values(input.snapshots).find(t=>H.sha256(t)===a.source_sha256);
    check("exact_private_api_"+a.name,!!support&&H.inspectLeanSource(support).declarations[a.name]?.header===a.header&&s.includes(a.macro));
  }
  check("exact_parent_review_sha256",H.sha256(input.parent_review)==="dad8eb0c884fa03d92b52e0963cb1193caec913d4b93fabe4e3c57b0bb93eac9");
  check("exact_parent_review_pass",JSON.parse(input.parent_review).status.startsWith("PASS"));
  check("exact_parent_pending_binding",input.bindings.direct_pending_source.source_sha256===H.sha256(input.parent_source)&&input.bindings.direct_pending_source.native_gate==="PENDING");
  check("exact_501_context",input.accepted_core.pairs.length===501&&input.bindings.author_accepted_context.core_sha256==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77");
  for(const row of input.bindings.accepted_api_tuples) {
    const c=input.accepted_core.pairs.find(x=>x.module===row.module);
    check("accepted_tuple_"+row.module,JSON.stringify(c)===JSON.stringify(row));
    const t=Object.values(input.snapshots).find(t=>H.sha256(t)===row.source_sha256);
    check("accepted_source_and_imports_"+row.module,!!t&&JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(row.imports));
  }
  return {schema:"p196-opening-fourteen-phase4-author-text-validation/v1",status:checks.every(c=>c.pass)?"PASS_TEXT_AND_INTERFACE_ONLY":"FAIL_TEXT_CHECK",check_count:checks.length,checks,
    source_sha256:H.sha256(s),source_utf8_bytes:H.utf8(s).length,module:mod,endpoint_count:info.audits.length,
    native_compiler_calls:0,proof_calls:0,accepted_replays:0,numeric_queries:0,object_reads:0,remote_calls:0,
    limitation:"Text/API and symbolic author validation only; independent review and own native gate are pending."};
}
