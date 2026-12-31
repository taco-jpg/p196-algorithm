function verifyShiftedPhase(input,H,parts,extract) {
 const checks=[], add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=(s,x)=>eq(H.ident(s),x),norm=s=>s.replace(/\s+/g," ").trim();
 const occurrences=(s,t)=>s.split(t).length-1;
 const components=input.components,api=input.api,inv=input.inverse,owner=input.owners;
 const all=[...api.new_public,...api.additional_imported];
 add("author_complete_identity",id(input.complete,input.complete_identity));
 add("author_receipt_identity",id(input.receipt,input.receipt_identity));
 const packet=JSON.parse(input.complete);
 add("author_17_complete_members",packet.records.length===17);
 for(const r of packet.records)add("whole_member:"+r.path,id(r.body,r.identity));
 add("reused_independent_parent_packet",id(input.parent_review,input.parent_review_identity));
 for(const r of JSON.parse(input.parent_review).records)add("reused_parent_member:"+r.path,id(r.body,r.identity));
 for(const [pin,s] of Object.entries(owner))add("owner_identity:"+pin,H.ident(s).git_blob===pin);
 function assertion(r) {
  const call=r.qualified+(r.args.length?" "+r.args.join(" "):"");
  let type,proof;
  if(r.kind==="theorem"){type=r.type;proof="exact "+call;}
  else if(r.equation_style){
   type=call+" = (fun | 0 => 0 | n + 1 => IntervalSum f s n + f (s + n))";
   proof="funext n cases n <;> rfl";
  } else {type=call+(r.type==="Prop"?" ↔ ":" = ")+"("+r.body+")";proof=r.type==="Prop"?"exact Iff.rfl":"exact rfl";}
  return norm("example "+r.binders+" : "+type+" := by "+proof);
 }
 for(const r of all) {
  const source=owner[r.owner.git_blob];
  add("literal_complete_declaration:"+r.qualified,source.includes(r.declaration));
  if(r.equation_style){
   add("complete_recursive_header:"+r.qualified,r.header==="def IntervalSum (f : Nat → Nat) (s : Nat) : Nat → Nat");
   add("complete_recursive_cases:"+r.qualified,r.body==="| 0 => 0\n  | n + 1 => IntervalSum f s n + f (s + n)"&&r.declaration===r.header+"\n  "+r.body);
   add("complete_recursive_arguments:"+r.qualified,eq(r.args,["f","s"])&&r.arity===2);
  } else {
   const p=parts(r.declaration);
   add("source_header:"+r.qualified,p.header===r.header&&p.kind===r.kind&&p.name===r.name);
   add("complete_result_type:"+r.qualified,p.type===r.type);
   add("full_ordered_binders:"+r.qualified,p.binders===r.binders&&eq(p.args,r.args)&&p.args.length===r.arity);
   add("complete_definition_or_proof:"+r.qualified,p.body===r.body);
  }
  const isNew=api.new_public.some(x=>x.qualified===r.qualified),a=components[isNew?"publicAudit":"extraAudit"];
  add("component_full_assertion:"+r.qualified,norm(a).includes(assertion(r)));
  add("combined_full_assertion:"+r.qualified,norm(components.fullAudit).includes(assertion(r)));
  add("single_component_query:"+r.qualified,occurrences(a,"#print axioms "+r.qualified+"\n")===1);
  add("single_combined_query:"+r.qualified,occurrences(components.fullAudit,"#print axioms "+r.qualified+"\n")===1);
 }
 const combine=xs=>{
  const imports=[...new Set(xs.flatMap(s=>[...s.matchAll(/^import .+$/gm)].map(x=>x[0])))];
  return imports.join("\n")+"\n\n"+xs.map(s=>s.replace(/^import .+\n/gm,"").trim()).join("\n\n")+"\n";
 };
 add("literal_public_audit_assembly",combine([components.rawAudit,components.actualAudit])===components.publicAudit);
 add("literal_complete_parent_audit_preserved",combine([components.parentAudit,components.publicAudit,components.extraAudit])===components.fullAudit);
 for(const [name,key] of [["rawAudit","Raw"],["actualAudit","Actual"],["publicAudit","Public"],["extraAudit","Extra"],["fullAudit","Full"]])
  add("selected_audit_identity:"+name,id(components[name],api.selected_audits[key]));
 const scopes={
  raw:{rows:api.new_public.filter(r=>r.owner.git_blob===api.sources.raw.git_blob),audit:components.rawAudit},
  actual:{rows:api.new_public.filter(r=>r.owner.git_blob===api.sources.actual.git_blob),audit:components.actualAudit},
  public:{rows:api.new_public,audit:components.publicAudit},
  additional_imported:{rows:api.additional_imported,audit:components.extraAudit}
 };
 for(const [scope,o] of Object.entries(scopes)){
  const expected=api.inventory[scope];
  add("full_inventory:"+scope,eq({queries:o.rows.length,arguments:o.rows.reduce((n,r)=>n+r.arity,0),body_checks:o.rows.filter(r=>r.kind!=="theorem").length},expected));
  add("ordered_axiom_queries:"+scope,eq([...o.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),o.rows.map(r=>r.qualified)));
  add("complete_example_inventory:"+scope,(o.audit.match(/^example\b/gm)||[]).length===o.rows.length);
 }
 const whole=api.inventory.whole;
 add("full153_query_count",(components.fullAudit.match(/^#print axioms /gm)||[]).length===153&&whole.queries===153);
 add("full153_example_count",(components.fullAudit.match(/^example\b/gm)||[]).length===153);
 add("full1045_argument_count",api.inventory.inherited.arguments+api.inventory.public.arguments+api.inventory.additional_imported.arguments===1045&&whole.arguments===1045);
 add("full87_body_count",api.inventory.inherited.body_checks+api.inventory.public.body_checks+api.inventory.additional_imported.body_checks===87&&whole.body_checks===87);
 for(const name of ["raw","actual","rawAudit","actualAudit","publicAudit","extraAudit","fullAudit"]){
  const s=components[name];
  add("no_holes_new_axioms_or_native:"+name,!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(s));
  add("no_resource_override:"+name,!/set_option (?:maxHeartbeats|maxRecDepth)/.test(s));
  add("imports_precede_declarations:"+name,s.lastIndexOf("\nimport ")<Math.min(...[s.indexOf("\nexample"),s.indexOf("\nnamespace")].filter(x=>x>=0)));
 }
 for(const name of ["raw","actual"]){
  const s=components[name],rows=scopes[name].rows;
  add("literal_public_declaration_inventory:"+name,eq([...s.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),rows.map(r=>r.name)));
  add("literal_options:"+name,eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false"]));
  add("selected_source_identity:"+name,id(s,api.sources[name]));
 }
 const old=Object.fromEntries(input.parent_api.new_public.map(r=>[r.name,r]));
 const neu=Object.fromEntries(api.new_public.map(r=>[r.name,r]));
 add("original_nine_binders_literal",neu.retain_same_ten_shifted_phase.binders===old.retain_same_ten_continuation.binders&&eq(neu.retain_same_ten_shifted_phase.args,old.retain_same_ten_continuation.args));
 add("whole_old_pointwise_result_first",neu.TenShiftedPhaseAt.body.startsWith("TenContinuationAt t W P w d p g ∧\n  "+old.TenContinuationAt.body));
 add("whole_old_actual_result_first",neu.ActualTenShiftedPhaseHistory.body.startsWith("ActualTenContinuationHistory t P d p g ∧\n  "+old.ActualTenContinuationHistory.body));
 add("one_original_nine_parent_call",occurrences(components.actual,"have parent := retain_same_ten_continuation t P d p g ht old fourth start")===1);
 add("same_actual_witnesses_retained",components.actual.includes("oldAncestors, v, V, hv, stepV, vmap, vports, vmem, qdigits,")&&components.actual.includes("r, M, hr, stepR, widthR, mapR, a, L, ha, stepA, widthA, mapA, ports,"));
 add("no_new_predecessor_or_actual_choice",!/\b(?:previous_columns|Classical\.choose|canonical_unique|canonical_exists)\b/.test(components.actual));
 for(const name of ["actual_growing_eq","actual_back","actual_ng_eq"])
  add("literal_private_primitive_copy:"+name,extract(components.raw,"theorem",name)===extract(components.parentRaw,"theorem",name));
 for(const op of inv.operations){
  const s=op.path.endsWith("TwoEntryTenShiftedPhaseCore.lean")?components.raw:components.actual;
  add("additive_exact_body:"+op.path,op.before===null&&op.after_body===s&&id(s,op.after));
  const tree={[op.path]:op.after_body};delete tree[op.path];add("additive_inverse:"+op.path,Object.keys(tree).length===0);
 }
 const span=inv.proof_only_span;
 const draft=components.raw.replace(span.after,span.before);
 add("old_raw_draft_exact_identity",id(draft,span.parent)&&occurrences(components.raw,span.after)===1);
 add("raw_forward_and_inverse",draft.replace(span.before,span.after)===components.raw);
 for(const r of scopes.raw.rows){
  const d=extract(draft,r.kind,r.name);
  add("raw_header_preserved:"+r.name,d.includes(r.header));
  if(r.kind==="def")add("raw_definition_preserved:"+r.name,d===r.declaration);
 }
 const restored=JSON.parse(JSON.stringify(api)),correction=restored.metadata_correction;
 delete restored.metadata_correction;
 for(const change of correction.changes){
  const r=restored.new_public.find(x=>x.name===change.name);
  add("metadata_only_selected_delta:"+change.name,r[change.key]===change.after);
  r[change.key]=change.before;
 }
 add("prior_API_exact_inverse",id(JSON.stringify(restored,null,2)+"\n",correction.parent));
 add("exact_current_constant_sum_proof",neu.interval_sum_constant.body.includes("simp only [IntervalSum, old, last, Nat.mul_succ]"));
 const graph=input.graph;
 for(const [i,name] of [[0,"raw"],[1,"actual"]]){
  add("exact_import_graph:"+name,eq(graph.new_nodes[i].imports,[...components[name].matchAll(/^import (.+)$/gm)].map(x=>x[1])));
  add("exact_graph_selected_source:"+name,eq(graph.new_nodes[i].source,api.sources[name]));
 }
 add("genuine_growing_and_all_three_flat_maps",neu.GrowingAncestralHistory.body.includes("(∀ i, i < W → nextColumns a L i = r i)")&&neu.GrowingAncestralHistory.body.includes("ThreeNongrowingHistory W r u v q"));
 add("arbitrary_cut_uses_next_column_room",neu.source_thirteen_cannot_enter_low_v.binders.includes("(room : i + 1 < L)"));
 add("all_true_inlets_not_independent_bits",["(ca : carry a (i + 1) = 1)","(ba : carry a (L - i) = 1)","(br : carry r (W - (i + 1)) = 0)","(bu : carry u (W - (i + 1)) = 0)","(bv : carry v (W - (i + 1)) = 0)"].every(x=>neu.source_thirteen_cannot_enter_low_v.binders.includes(x)));
 add("excluded_seven_phase_consumes_true_v_bit",neu.two_ten_successor_high.body.includes("wholeHistory room a13 aNext ba rNext rBackNext ulNext ubNext vbNext"));
 add("old_successor_state_retained",neu.TenHighPhaseAt.body.startsWith("TwoTenSuccessorAt W P q h p g u v i ∧ q i = 17 ∧"));
 add("both_correlated_high_phase_arms",neu.TenHighPhaseAt.body.includes("a i = 14 ∧ carry a (i + 1) = 1")&&neu.TenHighPhaseAt.body.includes("a i = 9 ∧ carry a (i + 1) = 0")&&neu.TenHighPhaseAt.body.includes("carry a (L - (i + 1)) = 1"));
 add("actual_L7_center_contradiction",components.actual.includes("have room : 7 < L := by")&&components.actual.includes("have center : P = 2 * 4 + 1 := by omega")&&components.actual.includes("nine_state_not_at_center P g 4 (Or.inl center) full4.1.1"));
 add("actual_canonical_admissibility_derived",["ha","hr","hu","hv"].every(x=>components.actual.includes("NormalizationBridge.canonical_admissible _ _ _ "+x)));
 add("actual_no_caller_room_added",!neu.retain_same_ten_shifted_phase.binders.includes("room")&&!neu.retain_same_ten_shifted_phase.binders.includes("7 < L"));
 add("source17_u2_guard_preserved",components.actual.includes("have strengthened : columnSum w W 4 = 17 →")&&components.actual.includes("have high (u2 : columnSum u U 5 = 2)"));
 add("interval_positive_and_interior_guards",neu.ancestral_interval_balance.binders.includes("(positive : 0 < s) (room : s + n < W)"));
 add("interval_all_column_records",neu.AncestralIntervalBalance.body.includes("(∀ j, j ≤ n →")&&neu.AncestralIntervalBalance.body.includes("AncestralColumnBalance W P r u v q h p g (s + j)"));
 add("interval_boundary_plus_twice_interior",neu.AncestralIntervalBalance.body.includes("32 * (r (s - 1) + r (s + n) + 2 * IntervalSum r s n)"));
 add("interval_actual_I_O_functions",neu.AncestralIntervalBalance.body.includes("IntervalSum (AncestralOut W P r u v q h p) s (n + 1)")&&neu.AncestralIntervalBalance.body.includes("IntervalSum (AncestralIn W P r u v q h p) s (n + 1)"));
 add("exact_interval_induction",neu.ancestral_interval_balance.body.includes("induction n with")&&neu.ancestral_interval_balance.body.includes("have index : s + (n + 1) - 1 = s + n := by omega"));
 add("existing_first_exit_preserved",neu.ancestral_existing_exit_balance.type.startsWith("GrowingCoupledLowExit W P q h p g (s + n) ∧"));
 add("no_new_least_return",!/(?:have|obtain|rcases).*(?:least_g_return|same_first_return|same_ancestral_return)/.test(components.actual+"\n"+components.raw));
 add("same_supplied_return_and_postreturn",components.actual.includes("have oldReturn := current.2 k returnIndex hk exited before first")&&components.actual.includes("refine ⟨bound, first, oldReturn.2.2, ?_⟩"));
 add("true_both_center_alternatives",neu.existing_nine_interval_before_center.body.includes("P = 2 * center + 1 ∨ P = 2 * center + 2"));
 add("specialized_old_exit_index",components.actual.includes("have endIndex : 6 + (k - 3) = 3 + k := by omega"));
 add("specialized_inclusive_count",components.actual.includes("have count : k - 3 + 1 = k - 2 := by omega"));
 add("specialized_before_shift",components.actual.includes("have prior := before (3 + j) (by omega)")&&components.actual.includes("have index : 3 + (3 + j) = 6 + j := by omega"));
 add("specialized_previous_boundary_11",components.actual.includes("have previous : 6 - 1 = 5 := by decide")&&components.actual.includes("simpa only [endIndex, count, previous, rEleven] using balance"));
 add("conditional_PostReturn_body_unchanged",extract(components.parentActual,"def","RetainedPostReturn")===input.retained_postreturn);
 const failure=checks.filter(x=>!x.pass);
 return {schema:"p196.independent-shifted-phase-text-api-review.v1",classification:failure.length?"REVIEW_CHECKS_REQUIRE_RESOLUTION":"PASS_SOURCE_API_ONLY_UNCOMPILED",
  selected_sources:api.sources,full_audit:api.selected_audits.Full,checks,total:checks.length,passed:checks.length-failure.length,failures:failure,
  executed:{cloud_javascript:1,Lean_parser:0,Lean_compile:0,native:0,provider_proofs:0,host:0,finite_enumeration:0,ref_actions:0},
  limits:"Independent source/header/body/audit/inverse comparisons; mathematical scope is assessed in the separate review topics. This output is not kernel acceptance."};
}
return verifyShiftedPhase;
