function check1616(I,pin){
 const checks=[];const ck=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const s=I.source,a=I.audit,plan=I.plan,base=I.base;
 ck("whole_source_pin",pin(s).bytes===32125&&pin(s).sha256==="b4270dfd04e53bd0255d6d9dee68286237059d64f1a469972a86c39b49bf2382",pin(s));
 ck("whole_audit_pin",pin(a).bytes===6032&&pin(a).sha256==="2bd5aa38b2948d7e0dd9e02ed96786f4200a933a1c3d4b6bfc5e613458f21fba",pin(a));
 ck("source_segment_inverse",I.segments.segments.map(x=>x.text).join("")===s);
 ck("segments_contiguous",I.segments.segments.every((x,i,all)=>x.index===i&&x.start_character===(i?all[i-1].end_character:0)&&x.end_character===x.start_character+x.text.length));
 ck("three_public_theorems",(s.match(/^theorem /gm)||[]).length===3);
 ck("two_public_definitions",(s.match(/^def /gm)||[]).length===2);
 ck("five_full_audit_checks",(a.match(/^#check /gm)||[]).length===5);
 ck("two_full_predicate_rfl_audits",(a.match(/\) := rfl/g)||[]).length===2);
 ck("source_exact_imports",(s.match(/^import .+$/gm)||[]).join("\n")==="import Lean\nimport P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\nimport P196.Agent107FoldedTransducer.Agent107TransducerDefs");
 ck("audit_exact_target_import",a.startsWith("import P196.Direct196Overflow.BSixteenSixteenReturn\n"));
 ck("audit_target_namespace_open",a.includes("open Direct196Overflow.BSixteenSixteenReturn\n"));
 ck("no_admission_or_unsafe",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by)\b|^axiom /m.test(s));
 ck("no_unavailable_by_contra",!/\bby_contra\b/.test(s));
 ck("no_linter_suppression",!/set_option (?:linter|warningAsError)/.test(s+a));
 for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 20000","maxHeartbeats 1000000"])ck("option_"+o,s.includes("set_option "+o));
 for(const t of I.types){
  ck("complete_source_statement_"+t.name,s.includes(t.statement+" := by")||s.includes(t.statement+":= by"),t.statement);
  ck("complete_audit_type_"+t.name,a.includes("#check (_root_.Direct196Overflow.BSixteenSixteenReturn."+t.name+" :\n  "+t.audit_type+")"),t.audit_type);
  ck("source_axiom_print_"+t.name,(s.match(new RegExp("^#print axioms Direct196Overflow\\.BSixteenSixteenReturn\\."+t.name+"$","gm"))||[]).length===1);
  ck("audit_axiom_print_"+t.name,(a.match(new RegExp("^#print axioms Direct196Overflow\\.BSixteenSixteenReturn\\."+t.name+"$","gm"))||[]).length===1);
 }
 for(const d of I.defs){
  ck("complete_predicate_declaration_"+d.name,s.includes(d.declaration));
  ck("complete_predicate_body_inverse_"+d.name,d.body===d.audit_body,d.body);
  ck("anonymous_definition_signature_"+d.name,a.includes("#check (_root_.Direct196Overflow.BSixteenSixteenReturn."+d.name+" : Nat → Nat → Nat → (Nat → Nat) → Prop)"));
  ck("source_predicate_axiom_print_"+d.name,s.includes("#print axioms Direct196Overflow.BSixteenSixteenReturn."+d.name));
  ck("audit_predicate_axiom_print_"+d.name,a.includes("#print axioms Direct196Overflow.BSixteenSixteenReturn."+d.name));
 }
 for(const c of I.copies)ck("literal_zero_credit_copy_"+c.name,c.body===c.donor_declaration&&s.includes(c.body)&&I.refs[c.donor_source.git_blob].includes(c.donor_declaration)&&c.new_mathematical_credit===0,{source:c.donor_source,body_pin:pin(c.body),status:c.status});
 for(const api of I.apis){
  ck("exact_old_API_"+api.name,I.refs[api.source.git_blob].includes(api.declaration)&&pin(I.refs[api.source.git_blob]).sha256===api.source.sha256,{visibility:api.visibility,source:api.source});
  ck("API_visibility_"+api.name,api.visibility==="PRIVATE_OFFICIAL_MKPRIVATE_NAME_CORE"?api.declaration.startsWith("private theorem "):!api.declaration.startsWith("private "));
 }
 ck("private_alias_official_constructor",s.includes("mkPrivateNameCore\n    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\n    `Actual196TwoFourteenOuterOneZero.zero_zero_ports")&&I.refs["230eb015df2537745d73957b4458b7b0f2cef61c"].includes("mkPrivateNameCore"));
 ck("no_false_public_zero_alias",!/(?<!`)Actual196TwoFourteenOuterOneZero\.zero_zero_ports/.test(s));
 ck("existing_zero_impossible_used",s.includes("exact Actual196TwoFourteenOuterOneZero.zero_low_one_high_zero_impossible\n    C z reverse2 emission2"));
 ck("both_bit_cases_at_zero_nine",s.includes("rcases (show v=0 ∨ v=1 by omega) with rfl | rfl")&&s.includes("nine_zero_ports (q i)")&&s.includes("acceptedEightEightZeroPorts (q i)"));
 ck("raw_equal_balance_uses",(s.match(/:= growing_actual_equal_balance/g)||[]).length===2);
 ck("raw_interior_balance_used",s.includes(":= growing_actual_interior_balance q K 2 0 4 a"));
 ck("same_oldest_actual_1700_application",s.includes("(actual_seventeen_zero_zero_impossible (t-1) R r roomR canR bad)"));
 ck("same_88_attachment",s.includes("have older:=previous_eight_eight_zero_or_four\n    (t-1) R v r vbit (by omega) canR source"));
 ck("final_free_carry_retained",I.defs[0].body.includes("∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2"));
 ck("both_modes_retained",I.defs[0].body.includes("carry (columnSum r R) R=0 ∧ R=n")&&I.defs[0].body.includes("carry (columnSum r R) R=1 ∧ R+1=n"));
 ck("source_width_four_not_removed",I.defs[0].body.includes("4≤R")&&I.defs[0].body.includes("(R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=17)"));
 ck("source_width_five_corner",I.defs[0].body.includes("(R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)"));
 for(const d of I.defs){
  ck("complete_own_width_map_"+d.name,d.body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
  ck("own_canonical_predecessor_"+d.name,d.body.includes("Canonical (orbit 196 (t-1)) r R"));
  for(const k of [1,2,3,4])ck("physical_cut_"+d.name+"_"+k,d.body.includes("actualState R (columnSum r R) "+k+"="));
 }
 ck("source_status_honest",s.includes("SOURCE_ONLY_UNCOMPILED")&&plan.status==="SOURCE_ONLY_UNCOMPILED");
 ck("exact_plan_counts",Object.keys(plan.providers).length===126&&plan.provider_count===126&&plan.p196_graph_nodes===127);
 ck("exact_standard_roots",plan.standard_runtime_roots.join(",")==="Lean,Std");
 for(const [m,r] of Object.entries(plan.providers))ck("literal_provider_tuple_"+m,JSON.stringify(r)===JSON.stringify(base.providers[m]));
 const seen=new Set(),need=new Set(),std=new Set(["Lean"]);let good=true;
 function visit(m){if(need.has(m))return;const r=plan.providers[m];if(!r){good=false;return;}need.add(m);for(const d of r.imports)if(d.startsWith("P196."))visit(d);else std.add(d);}
 for(const m of plan.imports)if(m.startsWith("P196."))visit(m);
 ck("complete_minimal_dependency_graph",good&&need.size===126&&[...std].sort().join(",")==="Lean,Std");
 let topo=true;for(const m of plan.topological_order){if(seen.has(m)||!plan.providers[m])topo=false;for(const d of plan.providers[m]?.imports||[])if(d.startsWith("P196.")&&!seen.has(d))topo=false;seen.add(m);}
 ck("topological_order",topo&&seen.size===126);
 ck("no_pending_1670_or_1518_import",!Object.keys(plan.providers).some(m=>/BSixteenSevenZero|BFifteenEightFamilyReturn/.test(m)));
 ck("no_new_native_query_replay_restore",plan.native_actions===0&&plan.transition_queries===0&&plan.accepted_dependency_replays===0&&plan.provider_restorations===0);
 return {status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_CHECKS_SOURCE_ONLY":"FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,transition_queries:0,accepted_proof_replays:0,independent_peer:false};
}
