function reviewCycleMass(api, refs, sourceIndex, verification, H) {
 const checks=[]; const ck=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const own=Object.fromEntries(api.own.map(x=>[x.name,x]));
 const subject=refs["P196.W20ScalarT240.CycleMass"];
 const source=subject.text;
 for(const r of [...api.own,...api.called]){
  const s=refs[r.module], pos=s.text.indexOf(r.full),end=pos+r.full.length;
  ck(r.qualified_name+":source_pin",samePin(r.source,s.pin));
  ck(r.qualified_name+":unique_full_block",pos>=0&&s.text.lastIndexOf(r.full)===pos);
  ck(r.qualified_name+":byte_start",pos>=0&&H.utf8(s.text.slice(0,pos)).length===r.span.start_byte);
  ck(r.qualified_name+":byte_end",pos>=0&&H.utf8(s.text.slice(0,end)).length===r.span.end_byte);
  ck(r.qualified_name+":complete_decomposition",r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(r.qualified_name+":"+k+"_pin",samePin(H.pin(r[k]),r[k+"_pin"]));
  ck(r.qualified_name+":declaration_prefix",new RegExp("^(private )?"+r.kind+" "+r.name+"(?:\\s|\\()").test(r.full));
 }
 for(const r of api.source_map)ck("whole_source:"+r.module,samePin(H.pin(refs[r.module].text),r)&&refs[r.module].pin.git_blob===r.git_blob);
 const declared=[...source.matchAll(/^(private )?(def|theorem|abbrev|structure) ([A-Za-z0-9_]+)/gm)].map(x=>x[3]);
 const expected=["rowMass","carryMass","total","weighted","multiplier","offset","caps_step_mass","caps_total_prefix","caps_weighted_prefix","fixed_boundary_totals","fixed_multiplier","fixed_weighted_boundary","fixed_offset_bounds","caps_cycle_total","caps_cycle_weighted","caps_cycle_carry_residue","bounded_row_sum","caps_cycle_width_constraint"];
 ck("complete_18_declaration_order",eq(declared,expected)&&eq(api.own.map(x=>x.name),expected));
 ck("called21",api.called.length===21);
 ck("only_mass_import",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.Mass"]));
 ck("whole_source_index_subject",samePin(sourceIndex.sources[0],subject.pin));
 ck("source_index_order",eq(sourceIndex.sources[0].declarations.map(x=>x.name),api.own.map(x=>x.qualified_name)));
 for(let i=0;i<18;i++){
  const d=sourceIndex.sources[0].declarations[i],r=api.own[i];
  ck("source_index_record:"+r.name,d.kind===r.kind&&d.visibility===r.visibility&&eq(d.span,r.span)&&["full_pin","type_pin","body_pin"].every(k=>samePin(d[k],r[k])));
 }
 const prints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 ck("all_eight_prints",prints.length===8&&eq(prints,api.counts.prints)&&eq(prints,sourceIndex.sources[0].prints));
 ck("no_proof_shortcuts",!/^\s*(?:axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source));
 const forbidden=/^\s*(?:axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m;
 for(const text of ["theorem bad : True := by sorry","axiom bad : True","unsafe def x := 0","theorem bad : True := by admit","theorem bad : True := by native_decide"])ck("observer_negative:"+text,forbidden.test(text));
 ck("private_helpers_only",eq(api.own.filter(x=>x.visibility==="private").map(x=>x.name),["caps_step_mass","bounded_row_sum"]));
 ck("actual_row_mod240",own.rowMass.body.trim()==="(rows.getD (t % 240) []).sum");
 ck("actual_full_carry",own.carryMass.body.trim()==="edgeCarryMass t (rows.getD (t % 240) [])");
 const mass=api.called.find(x=>x.name==="edgeCarryMass");
 ck("both_actual_carry_directions",mass.body.includes("PaperMultiBand.carryMass src (leftLow t (cut t))")&&mass.body.includes("PaperMultiBand.carryMass src.reverse (scalarCarry t)"));
 const local=own.caps_step_mass;
 ck("local_phase_bound",local.type.includes("(ht : t < 240)"));
 ck("exact_actual_local_edge",local.body.includes("edge_mass_exact width t (rows.getD t []) (rows.getD ((t + 1) % 240) []) ht he"));
 ck("local_actual_caps_selection",local.body.includes("(List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)"));
 ck("no_mod80_identification",!/% 80|rowMass rows (?:80|160)\s*=/.test(source));
 for(const name of ["caps_total_prefix","caps_weighted_prefix"]){
  ck(name+":bounded_prefix",own[name].type.includes("(hn : n ≤ 240)"));
  ck(name+":induction",own[name].body.includes("induction n with")&&own[name].body.includes("have hp := ih (by omega)")&&own[name].body.includes("caps_step_mass width rows hc n (by omega)"));
 }
 ck("total_recurrence",own.total.body.trim()==="| 0 => 0\n  | n + 1 => total f n + f n");
 ck("weighted_recurrence",own.weighted.body.trim()==="| 0 => 0\n  | n + 1 => 2 * weighted f n + f n");
 ck("power_induction_identity",own.caps_weighted_prefix.body.includes("2 ^ (n + 1) * rowMass rows 0 =\n          2 * (2 ^ n * rowMass rows 0)")&&own.caps_weighted_prefix.body.includes("rw [Nat.pow_succ]\n        ac_rfl"));
 for(const name of ["fixed_boundary_totals","fixed_multiplier","fixed_weighted_boundary","fixed_offset_bounds"])ck(name+":ordinary_kernel_decision",own[name].body.trim()==="by\n  decide +kernel");
 for(const name of ["caps_cycle_total","caps_cycle_weighted"])ck(name+":only_240_closure",own[name].body.includes("have hw : rowMass rows 240 = rowMass rows 0 := by rfl"));
 ck("total_keeps27",own.caps_cycle_total.type.includes("9 * total (carryMass rows) 240 = total (rowMass rows) 240 + 27"));
 ck("weighted_keeps_offset",own.caps_cycle_weighted.type.includes("weighted (carryMass rows) 240 = multiplier * rowMass rows 0 + offset"));
 ck("residue_bounds",own.caps_cycle_carry_residue.body.includes("Nat.mod_eq_of_lt fixed_offset_bounds.2"));
 ck("actual_width_source0",own.caps_cycle_width_constraint.body.includes("(List.all_eq_true.mp h.2) 0 (List.mem_range.mpr (by decide))")&&own.caps_cycle_width_constraint.body.includes("∀ x ∈ rows.getD 0 [], x ≤ 18"));
 ck("actual_width_length",own.caps_cycle_width_constraint.body.includes("rw [hs] at hbnd"));
 ck("width_dependent_not_uniform",own.caps_cycle_width_constraint.type.includes("weighted (carryMass rows) 240 ≤ multiplier * (18 * width) + offset"));
 ck("width_monotonicity",own.caps_cycle_width_constraint.body.includes("Nat.add_le_add_right (Nat.mul_le_mul_left multiplier hbnd') offset"));
 ck("accepted_mass_source_sha",verification.source_modules_sha256["P196.W20ScalarT240.Mass"]===refs["P196.W20ScalarT240.Mass"].pin.sha256);
 ck("accepted_mass_process",verification.status==="passed"&&verification.phases.build.status==="passed"&&verification.phases.build.returncode===0);
 ck("accepted_mass_replay",verification.phases.kernel_replay.status==="passed"&&verification.phases.kernel_replay.requested_replay_count===1&&typeof verification.phases.kernel_replay.accepted_module_keys["P196.W20ScalarT240.Mass"]==="string");
 ck("accepted_mass_exact_endpoint",verification.endpoint_audits.W20ScalarT240Mass.requested.includes("W20ScalarT240.edge_mass_exact"));
 ck("accepted_mass_axioms",eq(verification.endpoint_audits.W20ScalarT240Mass.observed_axioms["W20ScalarT240.edge_mass_exact"],["propext","Classical.choice","Quot.sound"]));
 ck("accepted_mass_no_errors",verification.errors.length===0&&verification.phases.axioms.errors.length===0&&verification.phases.kernel_replay.errors.length===0);
 return {schema:"p196-cycle-mass-independent-source-api-comparison-v1",status:checks.every(x=>x.pass)?"CLOSED_SOURCE_ONLY_NATIVE_PENDING":"BLOCKED",subject:subject.pin,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,method:"Exact full source/API/spans, unchanged accepted receipt, source proof-shape and actual-variable binding only. No predicate, physical, native, original endpoint or accepted-source invocation."};
}
