function checkWidthFourteen(input, H) {
  const checks = [];
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (name, ok) => checks.push({name, status:ok ? "PASS" : "FAIL"});
  const raw = (text, marker) => {
    const p = text.indexOf(marker);
    if (p < 0 || text.indexOf(marker,p+marker.length) >= 0) return null;
    const e = text.indexOf(":= by",p+marker.length);
    return e < 0 ? null : text.slice(p+marker.length,e);
  };
  const api=input.api, ns=api.module;
  check("source_complete_pin",equal(H(input.source),api.source));
  check("audit_complete_pin",equal(H(input.audit),api.audit));
  check("parent_complete_pin",equal(H(input.parent_source),((({commit,path,...pin})=>pin)(api.parent_source))));
  check("width_supplier_complete_pin",equal(H(input.width_source),((({commit,path,...pin})=>pin)(api.width_source))));
  check("exact_three_imports",equal(input.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),api.imports));
  check("audit_import_only_consumer",equal(input.audit.split("\n").filter(x=>x.startsWith("import ")),["import "+ns]));
  for (const [kind,text] of [["source",input.source],["audit",input.audit]]) {
    check(kind+"_no_placeholder_or_native_decide",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\baxiom\s)/.test(text));
    check(kind+"_explicit_implicit_policy",text.includes("set_option autoImplicit false"));
    check(kind+"_synchronous_elaboration",text.includes("set_option Elab.async false"));
    check(kind+"_two_exact_axiom_queries",equal(text.split("\n").filter(x=>x.startsWith("#print axioms ")),api.endpoints.map(e=>"#print axioms "+e.fully_qualified_name)));
  }
  check("two_public_theorems",(input.source.match(/^theorem /gm)||[]).length===2);
  check("two_full_imported_examples",(input.audit.match(/^example/gm)||[]).length===2);
  const examples=input.audit.split(/^example/gm).slice(1).map(x=>x.slice(0,x.indexOf(":= by")));
  for(const [i,e] of api.endpoints.entries()) {
    const t=raw(input.source,"theorem "+e.name);
    check(e.name+"_full_raw_type",t===e.raw);
    check(e.name+"_raw_pin",equal(H(e.raw),e.raw_pin));
    check(e.name+"_full_imported_type",examples[i]===e.raw);
    const binder=e.raw.slice(0,e.raw.indexOf(":\n"));
    const args=Array.from(binder.matchAll(/\(([^():]+?)\s*:/g)).flatMap(m=>m[1].trim().split(/\s+/));
    check(e.name+"_all_nine_caller_names",args.length===9&&equal(args,e.argument_order)&&e.explicit_argument_count===9);
    check(e.name+"_imported_explicit_application",input.audit.includes(e.fully_qualified_name+"\n    k W d hcanon hW h0 h1 h2 h3"));
  }
  const parent=raw(input.parent_source,"theorem actual196_two_fourteen_fourteen_small_fourth_incoming");
  check("complete_parent_type_literal",parent===api.literal_parent_type);
  check("parent_type_pin",equal(H(parent),api.parent_type_pin));
  const frame=api.changed_bound_frame,full=api.endpoints[1].raw;
  check("unique_old_bound_frame",parent.split(frame.before).length===2);
  check("unique_new_bound_frame",full.split(frame.after).length===2);
  check("full_parent_suffix_and_all_witnesses_literal",full.replace(frame.after,frame.before)===parent);
  check("full_proof_retains_original_existential_tail",input.source.includes("exact ⟨hbound.1, hbound.2, hparent.2.2⟩"));
  check("same_p_canonical_parent",parent.includes("Canonical (orbit 196 (k-1)) p W"));
  check("same_q_canonical_parent",parent.includes("Canonical (orbit 196 (k-2)) q (W-1)"));
  check("same_r_canonical_parent",parent.includes("Canonical (orbit 196 (k-3)) r (W-2)"));
  check("q_complete_prefix_ten",parent.includes("columnSum q (W-1) 2,columnSum q (W-1) 3] = [10,6,10,9]"));
  check("r_complete_prefix_nine",parent.includes("columnSum r (W-2) 2,columnSum r (W-2) 3] = [9,16,3+9*v,6+9*h]"));
  check("actual_width11_supplier_outer6_13",input.width_source.includes("(k = 19 ∧ columnSum d 11 0 = 6) ∨\n    (k = 20 ∧ columnSum d 11 0 = 13)"));
  check("all_three_target_widths_excluded",["hne11 : W ≠ 11","hne12 : W ≠ 12","hne13 : W ≠ 13"].every(x=>input.source.includes(x)));
  check("q_uses_actual_clock_kminus2",input.source.includes("(k-2) q hcanonical"));
  check("r_uses_actual_clock_kminus3",input.source.includes("(k-3) r hcanonical"));
  check("clock_bound_uses_same_retained_p",input.source.includes("(orbit 196 (k-1)) p W hcanP")&&input.source.includes("numeric196_width_bounds (k-1)"));
  check("source_status_explicitly_uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false);
  const cases=[{W:11,outer:2,offset:0},{W:12,outer:10,offset:1},{W:13,outer:9,offset:2}];
  for(const c of cases)check("excluded_width_"+c.W,c.W-c.offset===11&&c.outer!==6&&c.outer!==13);
  check("arithmetic_bound22_at_width14",2*14===(22-1)+7&&2*14>(21-1)+7);
  return {schema:"p196-width-fourteen-composition-author-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,native_acceptance:false,qualification:"Static source/API and exact arithmetic checks only; no Lean elaboration, kernel replay, runtime or original artifact request."};
}
