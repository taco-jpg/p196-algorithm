function bindCurrent(sources,docs,copies,selected,H){
  const checks=[];
  const ck=(name,test)=>checks.push({name,pass:!!test});
  for(const s of sources){
    ck("source_pin:"+s.module,H(s.complete_source).blob===s.source.blob);
    ck("source_three_identities:"+s.module,JSON.stringify(H(s.complete_source))===JSON.stringify(s.source));
    ck("imports:"+s.module,JSON.stringify([...s.complete_source.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]))===JSON.stringify(s.imports));
    ck("audit_pin:"+s.module,H(s.audit.complete_text).blob===s.audit.blob);
    ck("audit_output_flags:"+s.module,["Elab.async false","pp.deepTerms true","pp.maxSteps 1000000"].every(x=>s.audit.complete_text.includes("set_option "+x)));
    ck("no_prohibited_method_token:"+s.module,!/sorry|admit|native_decide/.test(s.complete_source));
    ck("ordered_prints:"+s.module,JSON.stringify([...s.complete_source.matchAll(/^#print axioms ([^\s]+)$/gm)].map(x=>s.namespace+"."+x[1]))===JSON.stringify(s.ordered_public_endpoints.map(x=>x.name)));
    for(const d of s.declarations){
      ck("declaration_member:"+s.module+"."+d.name,s.complete_source.includes(d.complete_text));
      ck("declaration_pin:"+s.module+"."+d.name,H(d.complete_text).blob===d.complete_pin.blob);
      ck("header_pin:"+s.module+"."+d.name,H(d.header).blob===d.header_pin.blob);
    }
    for(const d of s.ordered_public_endpoints){
      const ty=d.full_type.replace(/\b(h[a-zA-Z0-9_]*)\b/g,"_$1").replace(/\binput(?=\s*:)/g,"_input");
      ck("full_literal_assertion:"+d.name,s.audit.complete_text.includes("example : "+ty+" :=\n  "+d.name));
      ck("audit_check:"+d.name,s.audit.complete_text.includes("#check "+d.name+"\n#print axioms "+d.name));
    }
  }
  for(const d of docs){
    ck("whole_doc:"+d.module,JSON.stringify(H(d.complete_source))===JSON.stringify(d.source));
    for(const q of d.selected_interfaces){
      ck("selected_text:"+d.module+"."+q.name,d.complete_source.includes(q.complete_text));
      ck("selected_pin:"+d.module+"."+q.name,H(q.complete_text).blob===q.complete_pin.blob);
      ck("selected_header:"+d.module+"."+q.name,H(q.header).blob===q.header_pin.blob);
    }
  }
  for(const p of copies)ck("exact_copy:"+p.current_module+"."+p.name,p.current_complete.blob===p.donor_complete.blob);
  for(const r of selected){
    ck("saved_nil:"+r.prefix.join(","),r.complete_predecessors.length===0);
    ck("eight_length:"+r.prefix.join(","),r.prefix.length===8);
  }
  const actual=sources[3],reduced=sources[4],frame=sources[2];
  ck("whole_previous_actual_record",actual.complete_source.includes("previous : EighteenThirteenFiveGrowingEarlierHistory t L v e"));
  ck("all_following_canonical_witnesses",["a_actual","p_actual","c_actual"].every(x=>actual.complete_source.includes(x+" : Canonical")));
  ck("all_following_widths",["width_EA","width_AP","width_PC"].every(x=>actual.complete_source.includes(x+" :")));
  ck("all_following_full_maps",["map_EA","map_AP","map_PC"].every(x=>actual.complete_source.includes(x+" : ∀ j,")));
  ck("word_restriction_retains_full_frame",frame.complete_source.includes("FirstGrowingEighthFrame L N M V v I H G F E A P C ∧"));
  ck("actual_retains_input",actual.complete_source.includes("FirstGrowingActualFrame t L N M V v e a p c ∧"));
  ck("reduced_retains_previous",reduced.complete_source.includes("FirstGrowingActualEighthHistory t L N M V v e a p c ∧"));
  ck("unchanged_v_separation",["v=0 ∧ I 6=15","v=0 ∧ I 6=16","v=1 ∧ I 6=16","v=1 ∧ I 6=17"].every(x=>frame.complete_source.includes(x)));
  ck("complete_actual_predecessor_map",sources[1].complete_source.includes("Direct196Overflow.ZeroGapASecondActual.previous_columns")&&sources[1].complete_source.includes("actual_mem_prefixPredecessors r K 8 har"));
  ck("actual_width9_is_derived",sources[1].complete_source.includes("have hL9 : 9≤L := by")&&sources[1].ordered_public_endpoints[0].header.includes("(hL : 8≤L)"));
  ck("no_first_hit_input_claim",sources.every(x=>x.ordered_public_endpoints.every(d=>!d.header.includes("FirstHitSegment"))));
  return {schema:"p196.j0-first-growing-eighth.current-source-bindings.v1",checks,summary:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},scope:"Current static exact-source/API/data bindings. Prior incomplete field-alias preparation and overescaped-regex helper output are preserved separately; only the corrected current helper passes241. No scalar/inverse regeneration, old metadata reproduction or native execution."};
}