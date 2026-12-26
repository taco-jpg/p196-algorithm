function verifySourcePacket(I,U,G) {
  function pin(t) {
    const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);
    return {bytes:b.length,git_blob:G.finish(h),sha256:U.sha256(b)};
  }
  const checks=[];
  function C(name,pass,details) {checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});}
  const declarations=new Function(I.declaration_extractor+"\nreturn declarations;")();
  const binderNames=new Function(I.binder_extractor+"\nreturn binderNames;")();
  const B=I.build,source=I.source,audit=I.audit;
  C("published_source_bytes",JSON.stringify(pin(source))===JSON.stringify(I.pins.source));
  C("published_audit_bytes",JSON.stringify(pin(audit))===JSON.stringify(I.pins.audit));
  C("exact_four_imports",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(B.imports));
  const ds=declarations(source),ex=[...audit.matchAll(/^example([\s\S]*?):=/gm)].map(m=>m[1]);
  C("two_public_theorems",ds.filter(d=>!d.private).length===2);
  C("no_private_mathematical_reproof",ds.every(d=>!d.private));
  C("two_full_imported_examples",ex.length===2);
  for(let i=0;i<2;i++) {
    const d=ds.find(x=>x.name===B.names[i]);
    C("raw_audit_"+(i+1),d.raw_type===ex[i]);
    C("binder_application_"+(i+1),binderNames(d.raw_type).join(" ")===B.args[i],{binders:binderNames(d.raw_type)});
    C("source_print_"+(i+1),source.includes("#print axioms "+B.module+"."+B.names[i]));
    C("audit_print_"+(i+1),audit.includes("#print axioms "+B.module+"."+B.names[i]));
  }
  C("35_explicit_history_fields",(B.history.match(/^  [A-Za-z_]+ :/gm)||[]).length===35);
  C("history_definition_published_exactly",source.includes(B.history));
  C("all_five_canonical_rows",["q","z","y","x","a"].every(d=>B.history.includes("  "+d+"_canonical : Canonical (orbit 196")));
  C("all_four_full_digit_and_column_joins",["z","y","x","a"].every(d=>B.history.includes("  "+d+"_digits : ∀ i")&&B.history.includes("  "+d+"_join : ∀ i")));
  C("all_four_actual_low_and_reflected_vectors",["z","y","x","a"].every(d=>B.history.includes("  "+d+"_low : [")&&B.history.includes("  "+d+"_high : [")));
  C("terminal_fifth_not_assumed_inside_history",!B.history.includes("q W 4"));
  C("terminal_fifth_explicit_in_each_endpoint",[B.type1,B.type2].every(t=>t.includes("(hq4 : columnSum q W 4 = 2+9*e)")));
  C("terminal_bit_bound_explicit",[B.type1,B.type2].every(t=>t.includes("(he : e ≤ 1)")));
  C("original_W6_width_guard_explicit",[B.type1,B.type2].every(t=>t.includes("(hW : 6 ≤ W)")));
  C("deeper_call_time_guard_eight",B.type2.includes("(hk : 8 ≤ k)"));
  C("alternate_growing_actual_profile_retained",B.type2.includes("= [9,14,10,9]")&&B.type2.includes("= [0,0,1,1,1]")&&B.type2.includes("= [1,1,1,0,0]"));
  C("same_actual_first_predecessor",B.type2.includes("Canonical (orbit 196 (k-1)) d L"));
  C("complete_first_edge_join",B.type2.includes("nextColumns (columnSum d L) L i = columnSum a (W-1) i"));
  C("four_predecessor_specific_guards_derived_not_inputs",!B.type2.split(" :\n")[0].match(/hdng|hdhigh|hnext5|hHe/));
  C("reflected_guard_uses_same_actual_vector",B.body2.includes("have hdhigh4 : carry (columnSum d L) (L-4) = 0 := (List.cons.inj"));
  C("fifth_guard_uses_same_complete_join",B.body2.includes("(hjoin 4 (by omega)).trans ha4"));
  const inverse=B.guardedConclusion.replace(/\bpPrev\b/g,"p").replace(/\bqPrev\b/g,"q").replace(/\brPrev\b/g,"r").replace(/\(k-1\)/g,"k").replace(/\bL\b/g,"W");
  C("complete_guarded_conclusion_rename_inverse",inverse===B.originalConclusion);
  const compact=t=>t.replace(/\s+/g," ").trim();
  C("complete_guarded_conclusion_in_public_type",compact(B.type2).includes(compact(B.guardedConclusion)));
  C("guarded_supplier_called_once",(B.body2.match(/actual196_five_two_three_zero_guarded_fifth_predecessor_profile/g)||[]).length===1);
  C("actual_first_edge_supplier_called_once",(B.body2.match(/actual196_ten_four_surviving_parent_incoming_profile/g)||[]).length===1);
  C("three_ng_fifth_supplier_called_once",(B.body1.match(/\.three_nongrowing_fifth_columns/g)||[]).length===1);
  C("growing_fifth_supplier_called_once",(B.body1.match(/\.growing_parent_fifth_column/g)||[]).length===1);
  for(const p of I.providers) {
    C("provider_bytes_"+p.role,JSON.stringify(pin(p.content))===JSON.stringify(p.pin));
    C("provider_namespace_"+p.role,p.content.includes("namespace "+p.module));
  }
  const fifth=declarations(I.providers[0].content),first=declarations(I.providers[1].content),guarded=declarations(I.providers[2].content);
  const expectedCalls=[
    [fifth,"three_nongrowing_fifth_columns",22],
    [fifth,"growing_parent_fifth_column",16],
    [first,"actual196_ten_four_surviving_parent_incoming_profile",15],
    [guarded,"actual196_five_two_three_zero_guarded_fifth_predecessor_profile",17]
  ];
  for(const [list,name,count] of expectedCalls) {
    const d=list.find(d=>d.name===name);
    C("exact_available_public_API_"+name,!!d&&!d.private&&binderNames(d.raw_type).length===count);
  }
  const oldGuarded=guarded.find(d=>d.name==="actual196_five_two_three_zero_guarded_fifth_predecessor_profile").raw_type;
  C("guarded_profile_copied_from_actual_provider",oldGuarded.slice(oldGuarded.indexOf(" :\n")+4).trim()===B.originalConclusion);
  C("exact_source35_donor_bytes",JSON.stringify(pin(I.source35.content))===JSON.stringify(I.source35.pin));
  const oldSource35=declarations(I.source35.content).find(d=>d.name==="actual_ten_four_four_twelve_ancestry");
  C("source35_original_prefix_remains_four",oldSource35.raw_type.includes("wordPrefix (columnSum q W) 4=[10,4,4,12]"));
  C("source35_public_type_has_no_fifth_equation",!oldSource35.raw_type.includes("columnSum q W 4="));
  C("strict_source_options",source.includes(B.options));
  C("strict_audit_options",audit.includes(B.options));
  C("no_admission_or_native_tactic",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/#print axioms[^\n]*/g,"")));
  C("no_broad_simp_or_linter_suppression",!/\bsimp_all\b|set_option linter|set_option diagnostics/.test(source));
  C("source_axiom_commands_inside_namespace",source.lastIndexOf("#print axioms")<source.indexOf("end "+B.module));
  C("no_Source35_or_Original81_import",B.imports.every(m=>!m.includes("Original81")&&!m.includes("BWideCThree")));
  return {schema:"p196-source35-5230-history-author-static-checks-v1",status:checks.every(c=>c.pass)?"STATIC_CHECKS_PASS_NATIVE_PENDING":"STATIC_CHECKS_FAILED",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_executions:0,original_endpoints:0,scalar_enumerations:0,proof_acceptance:false};
}
