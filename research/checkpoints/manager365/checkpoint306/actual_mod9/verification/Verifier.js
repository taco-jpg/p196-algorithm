function verifyModNine(input,H,parts) {
  const checks=[];
  const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const count=(s,q)=>s.split(q).length-1;
  const ident=(s,id)=>{const got=H.ident(s);return ["bytes","sha256","git_blob"].every(k=>got[k]===id[k]);};
  const api=input.api, c=input.components, owners=input.owners;
  const allRows=[...api.public,...api.imported];
  const indent=(s,n)=>s.split("\n").map(x=>" ".repeat(n)+x).join("\n");
  function block(r) {
    const call=r.qualified+(r.args.length?" "+r.args.join(" "):"");
    const ex="example"+(r.binders?" "+r.binders:"")+" :\n";
    if(r.kind==="def"){
      return "#print axioms "+r.qualified+"\n\n"+ex+"    "+call+
        (r.type==="Prop"?" ↔":" =")+"\n    (\n"+indent(r.body,6)+"\n    ) := by\n"+
        (r.audit_proof||(r.type==="Prop"?"  exact Iff.rfl":"  rfl"))+"\n";
    }
    return "#print axioms "+r.qualified+"\n\n"+ex+indent(r.type,4)+" := by\n  exact "+call+"\n";
  }
  add("selected_core_identity",ident(c.core,api.selected.core));
  add("selected_actual_identity",ident(c.actual,api.selected.actual));
  for(const [pin,body] of Object.entries(owners))add("whole_owner_identity:"+pin,H.ident(body).git_blob===pin);
  for(const name of ["core","actual","public","imported","full"])
    add("whole_audit_identity:"+name,ident(c[name+"_audit"],api.audit_identities[name]));
  for(const r of allRows) {
    const owner=owners[r.owner.git_blob];
    add("literal_owner_declaration:"+r.qualified,typeof owner==="string"&&owner.includes(r.declaration));
    if(r.recursive_equations) {
      add("complete_recursive_equations:"+r.qualified,r.declaration===r.recursive_equations&&owner.includes(r.recursive_equations));
      const expected=r.name==="orbit"?
        "fun age =>\n  match age with\n  | 0 => n\n  | i + 1 => step (orbit n i)":
        "fun len =>\n  match len with\n  | 0 => 0\n  | i + 1 => value d i + d i * 10 ^ i";
      add("complete_recursive_body:"+r.qualified,r.body===expected);
      add("recursive_body_proof_specification:"+r.qualified,r.audit_proof==="  funext "+(r.name==="orbit"?"age":"len")+"\n  cases "+(r.name==="orbit"?"age":"len")+" <;> rfl");
      add("recursive_ordered_arguments:"+r.qualified,r.arity===1&&JSON.stringify(r.args)===JSON.stringify([r.name==="orbit"?"n":"d"]));
    } else {
      const p=parts(r.declaration);
      add("complete_header:"+r.qualified,p.header===r.header&&p.kind===r.kind&&p.name===r.name);
      add("complete_result_type:"+r.qualified,p.type===r.type);
      add("complete_body:"+r.qualified,p.body===r.body);
      add("full_ordered_binders:"+r.qualified,p.binders===r.binders&&JSON.stringify(p.args)===JSON.stringify(r.args)&&p.args.length===r.arity);
    }
    const isPublic=api.public.some(x=>x.qualified===r.qualified);
    const body=block(r);
    add("component_full_audit_assertion:"+r.qualified,
        norm(c[isPublic?"public_audit":"imported_audit"]).includes(norm(body)));
    add("combined_full_audit_assertion:"+r.qualified,norm(c.full_audit).includes(norm(body)));
    add("single_component_axiom_query:"+r.qualified,
        count(c[isPublic?"public_audit":"imported_audit"],"#print axioms "+r.qualified+"\n")===1);
    add("single_combined_axiom_query:"+r.qualified,
        count(c.full_audit,"#print axioms "+r.qualified+"\n")===1);
  }
  const scopes={
    core:api.public.filter(r=>r.owner.git_blob===api.selected.core.git_blob),
    actual:api.public.filter(r=>r.owner.git_blob===api.selected.actual.git_blob),
    public:api.public,imported:api.imported,full:allRows
  };
  for(const [scope,rows] of Object.entries(scopes)) {
    const a=c[scope+"_audit"], declared=api.counts[scope==="full"?"whole":scope];
    const q=[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    add("ordered_query_inventory:"+scope,JSON.stringify(q)===JSON.stringify(rows.map(r=>r.qualified)));
    add("complete_example_count:"+scope,(a.match(/^example\b/gm)||[]).length===rows.length);
    add("complete_argument_count:"+scope,rows.reduce((n,r)=>n+r.arity,0)===declared.arguments);
    add("full_body_count:"+scope,rows.filter(r=>r.kind==="def").length===declared.body_checks);
    add("complete_query_count:"+scope,rows.length===declared.queries);
    add("imports_precede_declarations:"+scope,a.lastIndexOf("\nimport ")<a.indexOf("#print axioms "));
    add("strict_options:"+scope,a.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/set_option (?:maxHeartbeats|maxRecDepth)/.test(a));
    add("no_audit_holes_or_new_axioms:"+scope,!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(a));
  }
  for(const key of ["core","actual"]) {
    const s=c[key];
    const rows=scopes[key];
    const declarations=[...s.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
    add("whole_public_declaration_inventory:"+key,JSON.stringify(declarations)===JSON.stringify(rows.map(r=>r.name)));
    add("whole_source_axiom_query_inventory:"+key,JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(rows.map(r=>r.name)));
    add("no_new_assumption_or_resource_override:"+key,!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide|set_option maxHeartbeats|set_option maxRecDepth)\b/m.test(s));
    add("source_status_uncompiled:"+key,s.includes("SOURCE_ONLY_UNCOMPILED"));
  }
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  add("exact_core_imports",JSON.stringify(imports(c.core))===JSON.stringify([
    "P196.Foundation","P196.Direct196Nongrowth.TwoEntryElevenBlockPhysicalFamily"]));
  add("exact_actual_imports",JSON.stringify(imports(c.actual))===JSON.stringify([
    "P196.Direct196Nongrowth.TwoEntryTiledActualModNineCore","P196.Direct196Nongrowth.TwoEntryTiledAllIncomingMasks"]));
  add("standalone_core_audit_no_all_mask_dependency",
      !c.core_audit.includes("TwoEntryTiledAllIncomingMasks")&&!c.core_audit.includes("TwoEntryTiledMaskActualModNine"));
  const byName=Object.fromEntries(api.public.map(r=>[r.name,r]));
  add("main_five_original_inputs",JSON.stringify(byName.same_actual_oldest_phase.args)===JSON.stringify(["k","tau","d","canonical","columns"]));
  add("main_actual_age_preserved",byName.same_actual_oldest_phase.binders.includes("Canonical (orbit 196 tau) d (L k)")&&byName.same_actual_oldest_phase.type.includes("(7 * 2 ^ tau) % 9"));
  add("main_only_stated_parameter_exclusion",norm(byName.same_actual_oldest_phase.type)==="(4 * (k + 1)) % 9 = (7 * 2 ^ tau) % 9 ∧ ¬ (3 ∣ (k + 1))");
  add("no_artificial_age_substitution",!/\b(?:let|def|abbrev)\s+tau\b|2 \* L k - 2|earlier_width_constraints_compatible/.test(c.core+"\n"+c.actual));
  add("no_independent_digit_allocation",!/\b(?:canonical_exists|choose|Classical\.choose)\b/.test(c.core+"\n"+c.actual));
  add("same_parent_representation_once",count(c.actual,"representation_next N d x M canonical columns")===1);
  add("same_parent_full_input_map",byName.same_incoming_canonical_phases.binders.includes("columns : ∀ i, i < M → columnSum d M i = x i")&&byName.same_incoming_canonical_phases.binders.includes("incoming : CompleteIncoming k M x"));
  add("same_parent_full_input_retained",byName.same_incoming_canonical_phases.type.startsWith("CompleteIncoming k M x ∧"));
  add("same_actual_mask_nine_inputs",JSON.stringify(byName.same_actual_mask_parent_phase.args)===JSON.stringify(["k","tau","M","d","x","positiveAge","canonical","columns","incoming"]));
  add("same_actual_parent_age",byName.same_actual_mask_parent_phase.binders.includes("Canonical (orbit 196 (tau - 1)) d M"));
  add("same_actual_clock_equality_derived",byName.same_actual_mask_parent_phase.body.includes("have clock : (tau - 1) + 1 = tau := by omega"));
  add("all_mask_exact_classification_reused",byName.same_actual_mask_parent_phase.body.includes("(complete_incoming_iff k M x).mp incoming"));
  add("all_mask_full_profile_retained",byName.same_actual_mask_parent_phase.type.includes("ReflectedChoices k choice ∧")&&byName.same_actual_mask_parent_phase.type.includes("∀ i, i < L k → x i = blockParent choice i"));
  add("parent_phase_factor_two",byName.same_actual_mask_parent_phase.type.includes("(2 * (k + 1)) % 9 = (7 * 2 ^ (tau - 1)) % 9"));
  add("child_phase_factor_four",byName.same_actual_mask_parent_phase.type.includes("(4 * (k + 1)) % 9 = (7 * 2 ^ tau) % 9"));
  add("all_parameter_block_induction",byName.coefficient_sum_tiled.body.includes("induction t with")&&byName.coefficient_sum_tiled.type.includes("t * coefficientSum f 24 + coefficientSum f len"));
  add("truncated_last_block_21",byName.family_coefficient_sum.body.includes("coefficient_sum_tiled baseA (extraBlocks k) 21"));
  add("all_parameter_148_total",byName.family_coefficient_sum.type==="coefficientSum (oldest k) (L k) = 148 * (11 * (k + 1))");
  add("trailing_three_slots_zero_proved",byName.base_coefficient_sums.type.includes("∀ i, 21 ≤ i → i < 24 → baseA i = 0"));
  add("true_center_reused_not_assumed",byName.family_block_geometry.body.includes("have center := family_true_centers k")&&byName.family_block_geometry.type.includes("oldest k (132 * k + 130) = (if k % 2 = 0 then 18 else 0)"));
  add("actual_step_mod9_reused",c.core.includes("Lychrel196.step_mod9 N")&&c.core.includes("Lychrel196.step_mod9 n"));
  add("canonical_full_word_bridge",byName.same_canonical_oldest_residue.body.includes("step_eq_word_value N d (oldest k) (L k) canonical columns"));
  add("actual_phase_induction",byName.orbit_mod_nine_phase.body.includes("induction tau with"));
  add("nonzero_mod3_induction",byName.orbit196_mod_three_nonzero.body.includes("induction tau with"));
  for(const op of input.inverse.operations) {
    const name=op.path.includes("Core.lean")?"core":"actual";
    add("additive_forward:"+name,op.before===null&&op.after===c[name]&&ident(op.after,op.after_identity));
    const tree={};tree[op.path]=op.after;delete tree[op.path];
    add("additive_inverse:"+name,Object.keys(tree).length===0);
  }
  for(const id of input.inverse.unchanged_owners)add("unchanged_frozen_owner:"+id.git_blob,ident(owners[id.git_blob],id));
  const test=parts("theorem regression (k : Nat) : let age := 2 * k - 2\n    age ≤ 2 * k ∧ k ≤ k := by\n  omega");
  add("result_type_let_delimiter_regression",test.type==="let age := 2 * k - 2\n    age ≤ 2 * k ∧ k ≤ k"&&test.body==="by\n  omega");
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196.mod9.author-text-data-checks.v1",status:failures.length?"TEXT_CHECKS_FAILED":"TEXT_DATA_CHECKS_PASS",
    classification:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length-failures.length,total:checks.length,failures,
    executed:{language:"cloud JavaScript",lean:0,parser:0,native:0,host:0,provider_proofs:0,word_search:0,ref_updates:0},
    limitation:"Text, identity, full type/body/application, source-scope 和 inverse comparisons do not execute Lean or establish kernel acceptance."};
}
return verifyModNine;
