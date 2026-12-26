export function verifyFamilyRepair(input, H) {
const checks=[];

function decls(s){const m=[...s.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_']+)\b/gm)];return m.map((a,i)=>{let b=s.slice(a.index,i+1<m.length?m[i+1].index:s.length);const e=b.slice(a[0].length).search(/^(?:\/--|\/-!|#|end\b)/m);if(e>=0)b=b.slice(0,a[0].length+e);b=b.trimEnd();let p=b.indexOf(":=");return{name:a[3],private:!!a[1],kind:a[2],block:b,head:p<0?b:b.slice(0,p).trimEnd(),body:p<0?"":b.slice(p+2).trim()};});}
const by=(a,n)=>a.find(v=>v.name===n);
const sig=d=>d.head.replace(/^(?:private )?theorem\s+\S+\s*/,"").trim();
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const occur=(s,t)=>s.split(t).length-1;
const lines=(s,p)=>s.split("\n").filter(x=>x.startsWith(p));
const {cfg,source,audit,preliminary,baseline,baselineAudit,prior,delta,api,foundation,seven,copy,diagnostic,leanTactics,leanWHNF}=input;
const check=(name,ok,detail={})=>checks.push({name,pass:!!ok,...detail});
const old=decls(baseline),pre=decls(preliminary),cur=decls(source);
const endpoint="seven_predecessor_nine_step_unbounded_central_family";
const module="P196.Actual196NongrowthAdjacency.SevenAncestorUnboundedCentralFamily";
const fqn=module+"."+endpoint;
const ptype=sig(by(cur,endpoint)), oldtype=sig(by(old,endpoint));
const atype=(audit.match(/^example\s+([\s\S]*?)\s*:=/m)||[])[1]?.trim();

for(const [label,s,p] of [["preliminary_source",preliminary,delta.paired_source],["current_audit",audit,delta.paired_audit],["baseline_source",baseline,delta.baseline_source],["baseline_audit",baselineAudit,delta.baseline_audit]]){const h=H(s);for(const k of ["bytes","sha256","git_blob"])check(label+"_"+k,h[k]===p[k],{actual:h[k],expected:p[k]});}
const ch=H(source);check("corrected_source_exact",ch.bytes===24413&&ch.sha256==="a5e27ab7e6a513c8338918cc13ad572fcc868364c0fa487d22b0f5214be5006b"&&ch.git_blob==="7260fa5276cf141aead079ea660bf64f978f1570");
check("prior_standard_schema",prior.schema==="p196-independent-source-api-review-v1");
check("prior_targets_actual_baseline",prior.reviewed_commit===cfg.baseline&&prior.module===module&&same(prior.endpoints,[fqn]));
check("prior_source_identity",prior.source.git_blob_sha1===H(baseline).git_blob&&prior.source.sha256===H(baseline).sha256);
check("prior_audit_identity",prior.audit.git_blob_sha1===H(audit).git_blob&&prior.audit.sha256===H(audit).sha256);
let f=baseline;for(const p of delta.patches){check("patch_"+p.id+"_before_unique",occur(f,p.before)===1);f=f.replace(p.before,p.after);}
check("two_region_forward_reconstruction",f===preliminary);
let r=preliminary;for(const p of [...delta.patches].reverse()){check("patch_"+p.id+"_after_unique",occur(r,p.after)===1);r=r.replace(p.after,p.before);}
check("two_region_inverse_reconstruction",r===baseline);
check("exact_two_original_source_regions",delta.patches.length===2);
const before="    rw [Nat.pow_succ, Nat.mul_mod, ih]\n    rfl",after="    rewrite [Nat.pow_succ, Nat.mul_mod, ih]\n    rfl";
check("compatibility_correction_before_unique",occur(preliminary,before)===1);
check("compatibility_correction_after_unique",occur(source,after)===1);
check("compatibility_full_forward",preliminary.replace(before,after)===source);
check("compatibility_full_inverse",source.replace(after,before)===preliminary);
check("compatibility_exact_five_added_bytes",H(source).bytes-H(preliminary).bytes===5);
check("complete_original_to_corrected_forward",f.replace(before,after)===source);
check("full_audit_unchanged",audit===baselineAudit);
check("one_public_theorem",cur.filter(d=>d.kind==="theorem"&&!d.private).length===1);
check("exact_four_definitions",same(cur.filter(d=>d.kind==="def").map(d=>d.name),["packetOffset","packetFactor","pumpingFactor","pumpingSeed"]));
for(const n of ["packetOffset","packetFactor","pumpingFactor","pumpingSeed"])check("definition_unchanged_"+n,by(old,n).block===by(cur,n).block,{identity:H(by(cur,n).block)});
const op=old.filter(d=>d.private),nn=cur.filter(d=>d.private&&!op.some(x=>x.name===d.name)).map(x=>x.name);
check("ten_original_private_declarations",op.length===10);
check("six_new_private_declarations",same(nn,["initial_canonical_history","represented_central_history","width_fits_fixed_spacing","pumping_seed_residues","window_from_abstract_history","family_seed_window"]));
for(const d of op){const c=by(cur,d.name);check("private_type_unchanged_"+d.name,!!c&&d.head===c.head);if(d.name!=="ten_power_mod_nine")check("private_body_unchanged_"+d.name,!!c&&d.block===c.block,{identity:H(c.block)});}
check("full_public_type_byte_exact",ptype===oldtype,{identity:H(ptype)});
check("full_audit_type_byte_exact",ptype===atype,{identity:H(atype)});
check("private_seed_wrapper_type_exact",ptype===sig(by(cur,"family_seed_window")));
check("prior_public_type_same",prior.full_public_types[fqn]===ptype);
check("prior_expanded_type_same",prior.full_expanded_types[fqn]===ptype);
check("sole_public_caller_B",ptype.startsWith("(B : Nat) :\n    ∃ D"));
check("one_full_audit_example",(audit.match(/^example\b/gm)||[]).length===1);
check("audit_applies_FQN_B",audit.includes("  exact "+fqn+" B"));


const sc=[...source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),ac=[...audit.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
check("actual_short_source_axiom_command",same(sc,[endpoint]));
check("actual_FQN_audit_axiom_command",same(ac,[fqn]));
check("source_namespace_resolves_short_command",source.includes("namespace "+module)&&source.indexOf("#print axioms "+endpoint)<source.indexOf("end "+module));
check("raw_source_audit_commands_distinct",sc[0]!==ac[0]);
check("resolved_source_audit_command_equal",module+"."+sc[0]===ac[0]);
check("imports_byte_exact",same(lines(source,"import "),lines(baseline,"import ")));
check("exact_two_project_imports",same(lines(source,"import "),["import P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy","import P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"]));
check("audit_exact_target_import",same(lines(audit,"import "),["import "+module]));
check("options_byte_exact",same(lines(source,"set_option "),lines(baseline,"set_option ")));
for(const v of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("option_"+v,lines(source,"set_option ").includes(v));
for(const v of ["sorry","admit","native_decide","unsafe"])check("no_"+v,!new RegExp("\\b"+v+"\\b").test(source+"\n"+audit));
check("no_new_axiom_declaration",!/^(?:private )?axiom\b/m.test(source));
check("no_linter_disabling",!source.includes("linter."));
check("unsupported_pow_mod_removed",!source.includes("Nat.pow_mod"));
const mod=by(cur,"ten_power_mod_nine");
check("modulo_base_and_step_explicit",mod.body.includes("induction a with\n  | zero => rfl\n  | succ a ih =>"));
check("modulo_uses_existing_pow_succ",mod.body.includes("Nat.pow_succ")&&by(old,"packet_factor_mod_nine").body.includes("Nat.pow_succ"));
check("modulo_uses_existing_mul_mod",mod.body.includes("Nat.mul_mod")&&by(old,"packet_factor_mod_nine").body.includes("Nat.mul_mod"));
check("modulo_rewrite_preserves_explicit_final_rfl",mod.body.includes("rewrite [Nat.pow_succ, Nat.mul_mod, ih]\n    rfl")&&!mod.body.includes("    rw "));
check("official_rw_macro_automatic_refl",leanTactics.includes("try (with_reducible rfl)"));
check("official_nat_whnf_closed_mul_mod",leanWHNF.includes("Nat.mul => reduceBinNatOp Nat.mul a1 a2")&&leanWHNF.includes("Nat.mod => reduceBinNatOp Nat.mod a1 a2")&&leanWHNF.indexOf("match (← reduceNat? e')")<leanWHNF.indexOf("match (← unfoldDefinition? e')"));


const init=by(cur,"initial_canonical_history").block,rep=by(cur,"represented_central_history").block,wide=by(cur,"width_fits_fixed_spacing").block,res=by(cur,"pumping_seed_residues").block,win=by(cur,"window_from_abstract_history").block,seed=by(cur,"family_seed_window").block;
check("initial_choice_private",by(cur,"initial_canonical_history").private&&init.includes("Classical.choose (hrepresentation t)"));
check("initial_choice_same_two_projections",init.includes("(Classical.choose_spec (hrepresentation t)).1")&&init.includes("(Classical.choose_spec (hrepresentation t)).2"));
check("initial_history_accepted_representation",init.includes("iterPairs_representation 3049191999135602001740806000\n      initialDigits initialColumns 28 t hseed"));
check("initial_history_Fin28_supplier",init.includes("(fun i hi => hseedColumns ⟨i, hi⟩)"));
check("represented_history_actual_central_call",rep.includes("central_family_history n T B d W (fun t _ => hc t) hwidth"));
check("represented_history_same_lower_columns",rep.includes("(hcol t ht i hi).trans (hr t i hi)"));
check("represented_history_same_upper_cut",rep.includes("(carry_congr_upto (columnSum (d t) (W t)) (Q t)\n        (W t) (hr t) (W t - j) (Nat.sub_le _ _))"));
check("represented_history_all_j_range",rep.includes("∀ j, j ≤ W t")&&rep.includes("(B + 2898 + W t - j)"));
check("represented_history_terminal_all_low",rep.includes("apply hlow t ht\n    intro i hi\n    rw [hr t i hi]\n    exact hl i hi"));
check("scalar_width_exact_hypotheses",wide.includes("(w t : Nat)\n    (hw : w ≤ 28 + t) (ht : t ≤ 17) : w < 46"));
check("scalar_width_no_closed_history",!/(iterPairs|initialColumns|choose|packetFactor)/.test(wide));
check("seed_residues_original_projections",res.includes("residue_zero_ancestor_numeral_realizes_columns.2.2.1")&&res.includes("residue_zero_ancestor_numeral_realizes_columns.2.2.2"));
check("seed_residues_existing_factor_lemma",res.includes("pumping_factor_mod_nine"));
check("abstract_window_no_closed_history",!/(iterPairs|initialColumns|pumpingFactor|pumpingSeed|3049191999135602001740806000|Classical\.choose)/.test(win));
check("abstract_window_symbolic_shared_variables",win.includes("(B n m F : Nat) (D : Nat → Nat → Nat) (W : Nat → Nat)\n    (Q : Nat → Nat → Nat)"));
check("abstract_clock_zero_upper_cut",win.includes("exact hcuts t ht 0 (Nat.zero_le _)"));
check("abstract_W0_transport",win.includes("rw [hW0]"));
check("abstract_W7_transport",win.includes("congrArg (fun w => B + 2898 + w) hW7"));
check("abstract_W16_transport",win.includes("congrArg (fun w => B + 2898 + w) hW16"));
check("abstract_prefix_same_W7",win.includes("(hcolumns 7 (by decide) i.val hi).trans (hprefix i)"));
check("abstract_upper6_same_cut",win.includes("(hcuts 7 (by decide) 6 hj).trans hupper6"));
check("abstract_future_clock_same_time",win.includes("(hclock (7 + k.val) (by have hk := k.isLt; omega)).trans (hfuture k)"));
check("abstract_headpair_same_time",win.includes("(hcolumns (7 + k.val) ht 0 (by omega)).trans (hheads k).1")&&win.includes("(hcolumns (7 + k.val) ht 1 (by omega)).trans (hheads k).2"));
check("abstract_terminal_full_width",win.includes("exact hlow 16 (by decide) hterminal"));
check("abstract_palindrome_forward",win.includes("(hpal 17 (by decide)).mpr hfirst"));
check("abstract_firstness_backward",win.includes("hbefore k ((hpal k.val (by have h := k.isLt; omega)).mp hk)"));
check("concrete_wrapper_original_window",seed.includes("seven_predecessor_nine_step_window"));
check("concrete_wrapper_original_firstness",seed.includes("numeric_first_palindrome_at_seventeen"));
check("concrete_wrapper_actual_W",seed.includes("let W : Nat → Nat := fun t => (iterPairs initialColumns 28 t).1"));
check("concrete_wrapper_actual_Q",seed.includes("let Q : Nat → Nat → Nat := fun t => (iterPairs initialColumns 28 t).2"));
check("concrete_wrapper_width_supplier",seed.includes("width_fits_fixed_spacing (W t) t\n      (iterated_width_upper initialColumns 28 t) ht"));
check("concrete_wrapper_lower_width",seed.includes("fun t => iterated_width_lower initialColumns 28 t ha"));
check("concrete_wrapper_discharges_all_private_premises",seed.includes("hcan ho hcolumns hcuts hpal hlow rfl hwide (pumping_seed_residues B)\n      hincoming hW7 hprefix hupper6 hfuture hheads hW16 hterminal hfirst hbefore"));
check("concrete_wrapper_no_omega_simp_or_choice",!/(\bomega\b|\bsimp\b|Classical\.choose)/.test(by(cur,"family_seed_window").body));
check("public_exact_application",by(cur,endpoint).body==="by\n  exact family_seed_window B");
for(const seq of ["[0, 0, 1, 0, 0, 1, 0]","[7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9]","[0, 1, 0, 1, 0, 0, 1, 0, 0]","[7, 14, 5, 11, 2, 5, 11]","[4, 8, 13, 7, 9, 9, 9]"])check("abstract_retains_"+seq,win.includes(seq)&&ptype.includes(seq));


for(const [label,s] of [["foundation",foundation],["seven",seven],["finite_copy",copy]]){const p=api.sources[label],h=H(s);check("dependency_"+label+"_complete_identity",h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob,{actual:h});}
for(const a of api.external_apis.filter(x=>x.signature)){const s=a.source==="foundation"?foundation:seven;check("actual_dependency_signature_"+a.name,s.includes(a.signature),{source:a.source});}
check("actual_copy_endpoint_present",/^theorem finite_history_copy\b/m.test(copy));
check("actual_copy_definition_present",/^def copiedDigits\b/m.test(copy));
check("diagnostic_full_identity",H(diagnostic).bytes===delta.measured_failure.diagnostic.bytes&&H(diagnostic).sha256===delta.measured_failure.diagnostic.sha256&&H(diagnostic).git_blob===delta.measured_failure.diagnostic.git_blob);
check("actual_missing_pow_mod_recorded",diagnostic.includes("unknown constant 'Nat.pow_mod'"));
check("actual_deep_recursion_recorded",diagnostic.includes("(kernel) deep recursion detected"));
check("failed_self_axiom_record_not_acceptance",diagnostic.includes("depends on axioms: ["+fqn+"]")&&delta.measured_failure.failed_self_referential_axiom_print_is_acceptance===false);
check("no_claimed_measured_improvement",delta.measured_resource_improvement===null&&delta.native_result===null);
let wc=0,good=true;for(let t=0;t<=17;t++)for(let w=0;w<=28+t;w++){wc++;good=good&&w<46;}
check("scalar_width_bound_assignments",good,{assignments:wc,range:"0 <= t <=17; 0 <= w <=28+t"});
check("worst_case_strict_gap",28+17===45&&45<46);
check("five_copy_offset_initial_width",46*(2**5-1)===1426&&1472+1426===2898&&2898+28===2926);
check("row7_and_row16_widths",2898+30===2928&&2898+33===2931);
check("incoming_times_within_horizon",Array.from({length:7},(_,k)=>k<=17).every(Boolean));
check("future_times_within_horizon",Array.from({length:9},(_,k)=>7+k<=17).every(Boolean));
check("head_times_within_horizon",Array.from({length:7},(_,k)=>7+k<=17).every(Boolean));
check("firstness_times_within_horizon",Array.from({length:17},(_,k)=>k<17).every(Boolean));
check("prefix_and_cut_fit_width_lower_bound",Array.from({length:11},(_,i)=>i<27).every(Boolean)&&6<=27);
check("modulo_induction_base_closed_step",1%9===1&&(1*(10%9))%9===1);
check("retained_six_copy_factors_mod_nine",2**6%9===1&&((2**5%9)*2)%9===1);


const cd=input.currentDelta,corr=input.correction,ca=input.currentApi,ck=input.currentCheckpoint;
check("corrected_delta_origin",cd.paired_source.commit===cfg.corrected_pair&&cd.paired_audit.commit===cfg.corrected_pair);
check("corrected_delta_source_pin",same(H(source),{bytes:cd.paired_source.bytes,sha256:cd.paired_source.sha256,git_blob:cd.paired_source.git_blob}));
let f=baseline;for(const p of cd.patches){check("corrected_patch_"+p.id+"_before_unique",occur(f,p.before)===1);f=f.replace(p.before,p.after);}
check("corrected_full_delta_forward",f===source);
let r=source;for(const p of [...cd.patches].reverse()){check("corrected_patch_"+p.id+"_after_unique",occur(r,p.after)===1);r=r.replace(p.after,p.before);}
check("corrected_full_delta_inverse",r===baseline);
check("corrected_delta_two_regions",cd.patches.length===2);
check("correction_record_actual_pair",corr.current_pair===cfg.corrected_pair&&corr.baseline_pair===cfg.pair);
check("correction_record_exact_bytes",preliminary.replace(corr.before,corr.after)===source&&source.replace(corr.after,corr.before)===preliminary);
check("correction_record_no_native_claim",corr.measured_failure_claim===false&&corr.native_result===null);
check("current_api_pair",ca.source_commit===cfg.corrected_pair);
check("current_checkpoint_pair",ck.source_pair_commit===cfg.corrected_pair&&ck.source.sha256===H(source).sha256&&ck.audit.sha256===H(audit).sha256);
check("author_conclusion_only_byte_count",cd.public_type_raw_utf8_bytes===H(ptype.slice(ptype.indexOf(":\n")+2)).bytes);
check("raw_canonical_full_type_retained",cd.full_public_declaration===by(cur,endpoint).head);

return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
