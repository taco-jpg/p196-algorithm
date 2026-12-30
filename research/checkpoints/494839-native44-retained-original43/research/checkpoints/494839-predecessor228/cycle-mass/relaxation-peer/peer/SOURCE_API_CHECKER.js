function reviewMassRelaxationSource(api,refs,index,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const own=Object.fromEntries(api.own.map(x=>[x.name,x]));
 const subject=refs["P196.W20ScalarT240.CycleMassRelaxation"],s=subject.text;
 for(const r of [...api.own,...api.called]){
  const S=refs[r.module],p=S.text.indexOf(r.full);
  ck(r.qualified_name+":source",samePin(r.source,S.pin));
  ck(r.qualified_name+":unique_full",p>=0&&S.text.lastIndexOf(r.full)===p);
  ck(r.qualified_name+":byte_span",p>=0&&H.utf8(S.text.slice(0,p)).length===r.span.start_byte&&H.utf8(S.text.slice(0,p+r.full.length)).length===r.span.end_byte);
  ck(r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(r.qualified_name+":"+k,samePin(H.pin(r[k]),r[k+"_pin"]));
 }
 for(const r of api.source_map)ck("whole_source:"+r.module,samePin(H.pin(refs[r.module].text),r));
 ck("own24",api.own.length===24);
 ck("called34",api.called.length===34);
 const names=[...s.matchAll(/^(?:private )?(?:def|theorem|abbrev|structure) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 ck("all_declarations_in_order",eq(names,api.own.map(x=>x.name)));
 ck("direct_imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.CycleMass","P196.W20ScalarT240.ChargeQuotient"]));
 const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("seven_exact_prints",prints.length===7&&eq(prints,api.counts.prints)&&eq(prints,index.sources[0].prints));
 ck("source_index_subject",samePin(index.sources[0],subject.pin));
 for(let i=0;i<24;i++){
  const d=index.sources[0].declarations[i],r=api.own[i];
  ck("source_index:"+r.name,d.name===r.qualified_name&&d.kind===r.kind&&d.visibility===r.visibility&&eq(d.span,r.span)&&["full_pin","type_pin","body_pin"].every(k=>samePin(d[k],r[k])));
 }
 const bad=/^\s*(?:axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m;
 ck("no_source_shortcuts",!bad.test(s));
 for(const text of ["by sorry","axiom bad : False","by admit","by native_decide","unsafe def x := 0"])ck("checker_negative:"+text,bad.test(text));
 ck("mass_207_mod240",own.massAt.body.trim()==="207 + residues.getD (t % 240) 0");
 ck("carry_mod240",own.carryAt.body.trim()==="carryTable.getD (t % 240) 0");
 ck("low11",own.lowCarryAt.body.trim()==="11");
 ck("high_remainder",own.highCarryAt.body.trim()==="carryAt t - 11");
 ck("carry_bound_actual_caps",own.caps_carry_mass_bound.type.includes("(hc : capsB width rows = true)")&&own.caps_carry_mass_bound.type.includes("(ht : t < 240)"));
 ck("carry_bound_same_actual_row",own.caps_carry_mass_bound.type.includes("edgeCarryMass t (rows.getD t []) ≤ 2 * width"));
 ck("per_direction_bounded_bits",own.carryMass_le_length.type.includes("(hq : ∀ x ∈ q, x ≤ 18) (hc : c ≤ 1)")&&own.carryMass_le_length.body.includes("have hd : (x + c) / 10 ≤ 1 := by omega"));
 ck("carry_induction_preserves_inlet",own.carryMass_le_length.body.includes("ih ((x + c) / 10) hxs hd"));
 ck("same_actual_entering_ports",own.caps_carry_mass_bound.body.includes("(leftLow t (cut t)) hb' (leftLow_le_one t (cut t))")&&own.caps_carry_mass_bound.body.includes("(scalarCarry t) hr (scalarCarry_le_one t)"));
 ck("length_from_original_edge",own.caps_carry_mass_bound.body.includes("rw [hlen] at hl")&&own.caps_carry_mass_bound.body.includes("rw [List.length_reverse, hlen] at hh"));
 ck("universal_binary_ports",own.witness_binary_port_ledgers.type.includes("(l c h : Fin 2)"));
 ck("binary_ports_are_scalar_sums",own.witness_binary_port_ledgers.type.includes("∃ U V : Nat")&&!own.witness_binary_port_ledgers.type.includes("List"));
 ck("binary_ports_width23",own.witness_binary_port_ledgers.type.includes("(hw : 23 ≤ width)"));
 ck("binary_witness_sums",own.witness_binary_port_ledgers.body.includes("⟨massAt t + l.val - c.val - 99,")&&own.witness_binary_port_ledgers.body.includes("massAt t + c.val - h.val - 9 * (carryAt t - 11)"));
 ck("parity_specific_charge_table",own.chargeAt.body.trim()==="(if width % 2 = 0 then evenWidthCharges else oddWidthCharges).getD (t % 240) 0");
 ck("parity_correction_bit",own.chargeBit.body.trim()==="(massAt t + chargeAt width t) % 2");
 ck("even_mass_half",own.evenMass.body.trim()==="(massAt t + chargeAt width t + 11 * chargeBit width t) / 2");
 ck("odd_mass_complement",own.oddMass.body.trim()==="massAt t - evenMass width t");
 ck("bounded_split_type_complete",own.bounded_split.type.includes("let p := (s + q) % 2")&&own.bounded_split.type.includes("let e := (s + q + 11 * p) / 2")&&own.bounded_split.type.includes("let o := s - e"));
 ck("bounded_split_exact_budget",own.bounded_split.type.includes("e + 198 = o + 11 * (18 + p) + q"));
 ck("quotient_witness18_or19",own.witness_charge.body.includes("⟨⟨18 + chargeBit width t, by omega⟩, hs.2.2.2⟩"));
 ck("general_quotient_forward_use",own.witness_charge.body.includes("ChargeQuotient.bounded_quotient_iff")&&own.witness_charge.body.includes("(by omega) (by omega) hq).mpr hk"));
 ck("no_width23_actual_endpoint_reuse",!own.witness_charge.body.includes("caps_charge_quotient"));
 const quotient=api.called.find(r=>r.name==="bounded_quotient_iff");
 ck("quotient_actual_bounds",quotient.type.includes("(hE : E ≤ 216) (hO : O ≤ 198) (hq : q < 11)"));
 ck("charge_statement_arbitrary_width23up",own.witness_charge.type.includes("(hw : 23 ≤ width)")&&own.witness_charge.type.includes("∃ k : Fin 38"));
 const ledger=own.BoundedMassLedger;
 ck("ledger_all_variables_scalar",ledger.type.includes("(S K E O : Nat → Nat)"));
 ck("ledger_genuine240_closure",ledger.body.includes("S 240 = S 0"));
 ck("ledger_no_actual_word_claim",!/\bcapsB\b|\bedgeB\b|\bnorm\b|\bList\b/.test(ledger.full));
 ck("existence_exact_ledger",own.scalar_relaxation_exists.type.includes("∃ S K E O : Nat → Nat, BoundedMassLedger width S K E O"));
 ck("explicit_four_scalar_functions",own.scalar_relaxation_exists.body.includes("⟨massAt, carryAt, evenMass width, oddMass width, ?_⟩"));
 ck("unbounded_only_scalar_ledger",own.scalar_relaxation_unbounded.type.includes("∃ S K E O : Nat → Nat, BoundedMassLedger width S K E O")&&!own.scalar_relaxation_unbounded.full.includes("capsB"));
 ck("threshold_witness_n_plus23",own.scalar_relaxation_unbounded.body.includes("⟨n + 23, by omega, by omega, ?_⟩"));
 ck("cycle_identity_unconditional_scalar",own.witness_cycle_identities.type.includes("CycleMass.total carryAt 240")&&!own.witness_cycle_identities.type.includes("capsB"));
 for(const n of ["ledger_checked","charge_table_bounds","witness_cycle_identities"])ck(n+":ordinary_kernel_candidate",own[n].body.trim()==="by\n  decide +kernel");
 ck("source_explicit_limit",s.includes("not rows, normalization words")&&s.includes("remain source-only until native verification"));
 return {schema:"p196-cycle-mass-relaxation-independent-source-comparison-v1",status:checks.every(x=>x.pass)?"CLOSED_SOURCE_ONLY_NATIVE_PENDING":"BLOCKED",subject:subject.pin,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,method:"Complete source/type/body/UTF8 comparisons plus actual-vs-relaxation interface inspection. No physical or native invocation."};
}
