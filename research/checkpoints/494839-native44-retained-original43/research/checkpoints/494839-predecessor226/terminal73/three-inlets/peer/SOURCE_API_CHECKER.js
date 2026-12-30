function reviewInlets(api, source, refs, projection, original, H) {
 const checks=[];
 const ck=(name,ok)=>checks.push({name,pass:!!ok});
 for(const r of [...api.own,...api.called]){
  const S=r.module===api.subject.module?source:refs[r.module];
  ck(r.qualified_name+":source",JSON.stringify(S.pin)===JSON.stringify(r.source));
  ck(r.qualified_name+":whole",S.text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck(r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);
  for(const p of ["full","type","body"])ck(r.qualified_name+":"+p,JSON.stringify(H.pin(r[p]))===JSON.stringify(r[p+"_pin"]));
  ck(r.qualified_name+":byte_span",H.utf8(S.text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(S.text.slice(0,r.span.char_end)).length===r.span.byte_end);
 }
 for(const [m,r]of Object.entries(api.source_map))ck("whole_reference:"+m,JSON.stringify(H.pin(refs[m].text))===JSON.stringify(refs[m].pin)&&refs[m].pin.git_blob===r.git_blob);
 const s=source.text;
 ck("own10",api.own.length===10);
 ck("called18",api.called.length===18);
 ck("prints7",(s.match(/^#print axioms /gm)||[]).length===7);
 ck("only_corrected_twocell_import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73TwoCell"]));
 ck("no_axiom_or_holes",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/#print axioms .*/g,"")));
 const inlet=api.own.find(x=>x.name==="actualInlet3");
 ck("actual_suffix_at3",inlet.body.includes("(rows.getD (b+s) []).drop 3"));
 ck("actual_global_scalar",inlet.body.includes("(scalarCarry (b+s))"));
 const claim=api.own.find(x=>x.name==="inletClaim");
 ck("all_three_bits_universal",claim.body.includes("∀ c d e : Fin 2"));
 ck("full_raw_three_step_composition",claim.body.includes("(rawNext 75 (rawNext 74 (rawNext 73 p c.val) d.val) e.val).take 2 ∈ live76"));
 ck("only_first_bit_conclusion",claim.body.includes("c.val = required"));
 const helper=api.own.find(x=>x.name==="actual_inlet_of_certificate");
 ck("same_caps_width",helper.type.includes("(hc : capsB width rows = true)"));
 ck("same_base",helper.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
 ck("width3",helper.type.includes("(hw : 3 ≤ width)"));
 ck("same_actual_source",helper.type.includes("(hsrc : (rows.getD (b+73) []).take 3 = p)"));
 for(const phase of [73,74,75]){
  ck("actual_partial_edge:"+phase,helper.body.includes("have he"+phase+" := caps_late_partial_edge width rows hc b hb\n    "+phase+" (by decide) (by decide) 3 (by decide) hw"));
  ck("actual_forward:"+phase,helper.body.includes("partial_edge_forward "+phase+" _ _ (actualInlet3 rows b "+phase+") he"+phase));
  ck("phase_range:"+phase,53<=phase&&phase<=78);
 }
 ck("three_distinct_fin_witnesses",["let c : Fin 2","let d : Fin 2","let e : Fin 2"].every(x=>helper.body.includes(x)));
 ck("actual_pair76_provider",helper.body.includes("caps_pair76 width rows hc b hb (by omega)"));
 ck("take3_then_take2",helper.body.includes("simpa only [List.take_take]"));
 ck("apply_same_c_d_e",helper.body.includes("exact certificate c d e hpair"));
 const items=[{tag:"1214",prefix:[11,12,14],required:0,node:14,wrong:1,raw:[4,6,10]},{tag:"1215",prefix:[11,12,15],required:1,node:15,wrong:0,raw:[4,6,11]},{tag:"1705",prefix:[11,17,5],required:1,node:24,wrong:0,raw:[4,15,11]}];
 for(const x of items){
  const f=api.own.find(y=>y.name==="finite_inlet_"+x.tag);
  ck("finite_statement:"+x.tag,f.type==="theorem finite_inlet_"+x.tag+" : inletClaim ["+x.prefix.join(",")+"] "+x.required);
  ck("finite_unfold_before_decide:"+x.tag,f.body===" by\n  unfold inletClaim\n  decide +kernel");
  const actual=api.own.find(y=>y.name==="caps_inlet73_"+x.tag);
  ck("actual_literal:"+x.tag,actual.type.includes("take 3 = ["+x.prefix.join(",")+"]")&&actual.type.includes("actualInlet3 rows b 73 = "+x.required));
  ck("actual_same_certificate:"+x.tag,actual.body.includes("finite_inlet_"+x.tag+" hsrc"));
  const p=projection.new_restricted_triples.find(y=>y.node===x.node);
  ck("saved_projection:"+x.tag,JSON.stringify(p?.prefix)===JSON.stringify(x.prefix)&&JSON.stringify(p?.eta)===JSON.stringify([x.required]));
  const n=original.nodes.find(y=>y.id===x.node);
  ck("saved_original_node:"+x.tag,n?.phase===73&&JSON.stringify(n.prefix)===JSON.stringify(x.prefix));
  const e=original.edges.find(y=>y.source===x.node&&y.eta===x.wrong);
  ck("saved_wrong_first_raw:"+x.tag,e?.phase===73&&JSON.stringify(e.raw)===JSON.stringify(x.raw));
 }
 ck("projection_original_exact",projection.original_result.git_blob==="318dac26b3e1ab4015115d7cd1d0db82a5e4e36a");
 return {schema:"p196-terminal73-three-special-inlets-independent-comparison-v1",status:checks.every(x=>x.pass)?"CLOSED_SOURCE_ONLY_NATIVE_PENDING":"BLOCKED",source:source.pin,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,method:"Complete source/API identity and exact saved node/record joins; no rawNext, partialRaw, partialEdgeB, guard, recurrence or Lean evaluation."};
}
