function checkFiniteClockPacket(I,H){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 function raw(src,name){const marker="theorem "+name,p=src.indexOf(marker);if(p<0)return null;const a=p+marker.length;return src.slice(a,src.indexOf(":=",a));}
 for(const [key,f]of Object.entries(I.files)){
  const pin=H(f.content),b=I.origin_bindings[key],m=I.metadata["commits/"+f.binding.commit],c=f.binding.parents,p=f.binding.path.split("/");
  ck("whole_body_pin:"+key,same(pin,b.complete_body_pin));
  ck("actual_leaf_pin:"+key,pin.git_blob===f.binding.entry.sha&&pin.bytes===f.binding.entry.size);
  ck("actual_path_chain:"+key,!!m&&c.length===p.length&&c[0].tree===m.tree.sha&&c.every((v,n)=>v.entry.path===p[n]&&(n+1===c.length||v.entry.sha===c[n+1].tree))&&c[c.length-1].entry.sha===pin.git_blob);
 }
 const c=I.current,b=I.baseline,a=I.source_assembly_correction;
 ck("current_source_returned",c.source===I.files.current_source.content&&same(H(c.source),c.source_pin));
 ck("current_audit_returned",c.audit===I.files.current_audit.content&&same(H(c.audit),c.audit_pin));
 ck("baseline_source_audit_exact",b.source===I.files.conditional_source.content&&b.audit===I.files.conditional_audit.content);
 const api=JSON.parse(I.files.conditional_api.content);
 ck("baseline_literal_type",raw(b.source,b.name)===b.raw_type&&api.raw_public_type===b.raw_type);
 ck("two_exact_imports",same(c.source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import "+b.module]));
 ck("two_public_seven_private_declarations",(c.source.match(/^theorem /gm)||[]).length===2&&(c.source.match(/^private (?:def|theorem) /gm)||[]).length===7);
 const endpoints=[{name:c.finite_name,type:c.raw_finite,pin:c.finite_type_pin,args:"K W d hK hcanon h0"},{name:c.full_name,type:c.raw_full,pin:c.full_type_pin,args:"k W a d ha hcanon h0 h1 h2"}];
 for(const e of endpoints){
  ck("literal_source_type:"+e.name,raw(c.source,e.name)===e.type&&same(H(e.type),e.pin));
  ck("literal_imported_type_and_callers:"+e.name,c.audit.includes("example"+e.type+":= by\n  exact "+c.module+"."+e.name+"\n    "+e.args));
  ck("source_and_audit_axiom_commands:"+e.name,c.source.includes("#print axioms "+e.name)&&c.audit.includes("#print axioms "+c.module+"."+e.name));
 }
 for(const s of ["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false","set_option linter.unusedVariables true"])ck("strict_context:"+s,c.source.includes(s)&&c.audit.includes(s));
 let forward=b.raw_type;for(const f of c.type_frames){ck("unique_type_frame:"+f.before,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 let inverse=c.raw_full;for(const f of [...c.type_frames].reverse())inverse=inverse.replace(f.after,f.before);
 ck("exact_forward_and_inverse_type_frames",forward===c.raw_full&&inverse===b.raw_type);
 ck("original_nine_inputs_literal",same(api.callers,["k","W","a","d","ha","hcanon","h0","h1","h2"])&&c.raw_full.slice(0,c.raw_full.indexOf("    5 ≤ W"))===b.raw_type.slice(0,b.raw_type.indexOf("    5 ≤ W")));
 ck("k10_conclusion_only",c.raw_full.includes("v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧ 10 ≤ k ∧")&&!c.raw_full.includes("(u = 1 → 10 ≤ k →"));
 ck("same_conditional_public_call",c.full_proof.includes("ThreeTenFourteenAcceptedContinuations."+b.name+"\n      k W a d ha hcanon h0 h1 h2"));
 ck("same_s_clock_and_width",c.full_proof.includes(c.finite_name+" (k-2) M s hK hcanS hs0"));
 ck("exact_missing_clock_triple",c.full_proof.includes("have hK : k-2 = 5 ∨ k-2 = 6 ∨ k-2 = 7 := by omega"));
 ck("only_outer_coefficient_needed",c.full_proof.includes("have hs0 : columnSum s M 0 = 6")&&c.full_proof.includes("exact hp.1"));
 ck("std_contradiction",c.full_proof.includes("apply Decidable.byContradiction\n    intro hnot")&&!/\bby_contra\b/.test(c.full_proof));
 ck("same_all_inherited_fields",c.full_proof.includes("hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS")&&c.full_proof.includes("hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,h9,h14,fun hu1 => h8 hu1 hk10"));
 ck("finite_exact_six_inputs",c.raw_finite==="\n    (K W : Nat) (d : Nat → Nat)\n    (hK : K = 5 ∨ K = 6 ∨ K = 7)\n    (hcanon : Canonical (orbit 196 K) d W)\n    (h0 : columnSum d W 0 = 6) : False ");
 ck("three_only_finite_cases",c.finite_proof.includes("rcases hK with rfl | rfl | rfl")&&(c.finite_proof.match(/canonical_outer_eq /g)||[]).length===3);
 ck("accepted_first_steps_at_three",c.helpers.includes("have h3 : orbit 196 3 = 7436 := Lychrel196.first_steps.2.2"));
 ck("four_exact_closed_step_specifications",same(I.closed_step_goals.map(x=>[x.clock,x.previous_clock,x.previous_value,x.value]),[[4,3,7436,13783],[5,4,13783,52514],[6,5,52514,94039],[7,6,94039,187088]]));
 for(const g of I.closed_step_goals)ck("closed_step_proof_text:"+g.clock,c.helpers.includes("have h"+g.clock+" : orbit 196 "+g.clock+" = "+g.value+" := by\n    change "+g.statement+"\n    rw [h"+g.previous_clock+"]\n    decide"));
 ck("three_exact_canonical_specifications",same(I.closed_canonical_goals.map(x=>[x.clock,x.value,x.width,x.outer]),[[5,52514,5,9],[6,94039,5,18],[7,187088,6,9]]));
 for(const g of I.closed_canonical_goals){
  ck("closed_canonical_and_outer_text:"+g.clock,c.helpers.includes("Canonical "+g.value+" (decimal_digit "+g.value+") "+g.width+" := by")&&c.finite_proof.includes("have he : columnSum (decimal_digit "+g.value+") "+g.width+" 0 = "+g.outer+" := by decide"));
  ck("same_numeric_canonical_transport:"+g.clock,c.finite_proof.includes("canonical_outer_eq "+g.value+" d (decimal_digit "+g.value+") W "+g.width+" hc canonical_"+g.value));
 }
 ck("bounded_decimal_digits",c.helpers.includes("private def decimal_digit (n i : Nat) : Nat := (n / 10^i) % 10")&&c.helpers.includes("Nat.mod_lt _ (by decide)")&&c.helpers.includes("intro i _hi"));
 ck("public_width_and_digit_uniqueness",(c.helpers.match(/DecimalQuantitativeMass\.decimalLength_of_canonical/g)||[]).length===2&&c.helpers.includes("DecimalDigits.value_injective d e L hd.2.1 he.2.1 hvalue"));
 ck("first_last_valid_digit_indices",c.helpers.includes("hfirst : d 0 = e 0 := hdigits 0 hL")&&c.helpers.includes("hlast : d (L-1) = e (L-1) := hdigits (L-1) (by omega)"));
 for(const f of I.foundation_interfaces)ck("exact_foundation_interface:"+f.endpoint,raw(I.files.foundation.content,f.name)===f.raw_type&&same(H(f.raw_type),f.raw_type_pin));
 const fp=JSON.parse(I.files.foundation_provider_union.content).providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 ck("complete_saved_foundation_binding",same(fp,I.foundation_existing_acceptance));
 ck("foundation_source_accepted_identity",H(I.files.foundation.content).bytes===fp.source.bytes&&H(I.files.foundation.content).sha256===fp.source.sha256&&H(I.files.foundation.content).git_blob===fp.source.git_blob);
 ck("foundation_existing_key_only",fp.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"&&fp.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"&&fp.object.body_read_in_this_task===false);
 ck("initial_actual_pair",I.initial_metadata.sha===I.configuration.initial_pair&&same(I.initial_metadata.parents.map(x=>x.sha),[I.configuration.parent])&&I.initial_delta.length===2&&I.initial_delta.every(x=>x.status==="added"));
 ck("corrected_actual_pair",I.current_metadata.sha===I.configuration.source_origin&&same(I.current_metadata.parents.map(x=>x.sha),[I.configuration.initial_pair])&&I.current_delta.length===2&&I.current_delta.every(x=>x.status==="modified"));
 ck("historical_whole_source_audit",a.source_before===I.files.initial_source.content&&a.audit_before===I.files.initial_audit.content);
 ck("whole_source_correction_inverse",a.source_before.replace(a.source_frame.before,a.source_frame.after)===c.source&&c.source.replace(a.source_frame.after,a.source_frame.before)===a.source_before);
 ck("whole_audit_correction_inverse",a.audit_before.replace(a.audit_frame.before,a.audit_frame.after)===c.audit&&c.audit.replace(a.audit_frame.after,a.audit_frame.before)===a.audit_before);
 ck("only_one_lf_per_file",H(a.source_before).bytes-H(c.source).bytes===1&&H(a.audit_before).bytes-H(c.audit).bytes===1);
 ck("finite_metadata_separator_correction",a.finite_type_metadata_after==="\n"+a.finite_type_metadata_before&&a.finite_type_metadata_after===c.raw_finite);
 ck("proof_bodies_unchanged_by_correction",[c.helpers,c.finite_proof,c.full_proof].every(x=>c.source.includes(x)&&a.source_before.includes(x)));
 ck("no_new_classifier_or_admission",!/\b(?:NgCell|GrowingHead|previous_columns|sorry|admit|native_decide|run_tac)\b/.test(c.source)&&!/^axiom /m.test(c.source));
 ck("no_resource_option_expansion",!/^set_option (?:maxHeartbeats|maxRecDepth|maxRecursionDepth)/m.test(c.source));
 ck("closed_proofs_not_evaluated",I.qualifications.finite_numeric_program_executions===0&&I.qualifications.lean_executions===0&&I.qualifications.closed_decide_terms.includes("not evaluated"));
 ck("independent_reviews_separate",I.configuration.independent_review==="R134_ASSIGNED_PENDING"&&I.configuration.baseline_independent_review==="INCOMING_ASSIGNED_PENDING");
 ck("native_status_pending",I.configuration.status==="SOURCE_ONLY_UNCOMPILED"&&I.configuration.native_acceptance===null&&I.qualifications.native_executions===0);
 ck("no_original_accepted_proof_or_ref_action",I.qualifications.original_terminal_reads===0&&I.qualifications.original_payload_requests===0&&I.qualifications.accepted_proof_executions===0&&I.qualifications.ref_actions===0);
 return{schema:"p196-r126-focused-finite-clock-static-checks-v1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_UNCOMPILED":"FAIL",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,qualification:"Static source, exact type-delta, accepted-interface and custody checks only. No Lean parsing, compilation, kernel evaluation, finite numeric program or native execution."};
}