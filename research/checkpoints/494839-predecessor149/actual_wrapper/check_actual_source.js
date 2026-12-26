function checkFiveRootActual(input,H,parse) {
 const checks=[];
 function test(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
 test("whole_source_identity",JSON.stringify(H.pin(input.source))===JSON.stringify(input.source_pin));
 const decls=parse(input.source);
 test("ten_complete_declarations",decls.length===10);
 for(const r of input.declarations){
  const now=decls.find(x=>x.name===r.name);
  test("declaration_full:"+r.name,!!now&&now.full===r.full);
  test("declaration_type:"+r.name,!!now&&now.type===r.type);
  test("declaration_body:"+r.name,!!now&&now.body===r.body);
  for(const k of ["full","type","body"])test("declaration_"+k+"_pin:"+r.name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 test("assembly_exact",input.sections.map(x=>x.text).join("")===input.source);
 for(const section of input.sections)test("section_pin:"+section.name,JSON.stringify(H.pin(section.text))===JSON.stringify(section.pin));
 test("guard_context_whole_inverse",input.guard_context===input.sections.find(x=>x.name==="guard_setup").text);
 test("all_thirty_guard_blocks_whole_inverse",input.guards===input.sections.find(x=>x.name==="guards24_53").text);
 const oldType=parse(input.previous_actual).find(x=>x.name==="caps_phase20_low_twelve_thirteen_ten_one_two_seven_excluded").type;
 const newType=decls.find(x=>x.name==="caps_phase20_low_twelve_five_row_bad_parameters_excluded").type;
 const bodyStart=t=>t.indexOf("\n    (width");
 const binderEnd=t=>t.indexOf(" :\n    ((rows.getD");
 test("original15_binders_byte_exact",oldType.slice(bodyStart(oldType),binderEnd(oldType))===newType.slice(bodyStart(newType),binderEnd(newType)));
 test("original_conclusion_tuple_text_exact",oldType.slice(binderEnd(oldType))===newType.slice(binderEnd(newType)));
 test("no_new_public_h27_or_carry_hypothesis",!newType.includes("(h27")&&!newType.includes("(hseed4"));
 test("actual_width13_derived",input.source.includes("have hw13 := caps_bad_seed_width_thirteen width rows hc b hb hw12 h22"));
 test("scalar_tail22_used",input.source.includes("caps_scalar_tail width rows hc (b+22)"));
 test("fifth_supplier_full_disjunction",input.source.includes("exact certificate edge (hseed4 hp)")&&input.source.includes("exact h.2.2.2.2.2"));
 test("last53_global_pair_guard_retained",input.source.includes("Terminal53CarryDomain.caps_phase53_pair_domain width rows hc b hb"));
 const depths={23:12,25:11,27:11,29:10,31:10,33:9,35:9,37:8,39:8,41:7,43:7,45:6,47:6,49:5,51:5};
 for(let s=23;s<=49;s+=2){
  test("step_actual:"+s,input.source.includes("width rows hc b hb "+s+" (by decide) (by decide)"));
  test("step_four_guards:"+s,input.source.includes("at"+s+" guard"+(s+1)+" guard"+(s+2)+" guard"+(s+3)+" guard"+(s+4)+" step"+s));
  test("step_members:"+s,input.source.includes("rw [members_select"+(s+2)+"] at h"));
  test("step_three_actual_tags:"+s,input.source.includes("selectRows (highCarry (b+"+(s+2)+") (Q "+(s+2)+") "+depths[s+2]+")\n        (highCarry (b+"+(s+3)+") (Q "+(s+3)+") "+depths[s+2]+")\n        (highCarry (b+"+(s+4)+") (Q "+(s+4)+") "+(depths[s]-1)+")"));
 }
 for(let i=0;i<5;i++)test("seed_certificate:"+i,input.source.includes("seed"+i+"_step c22 c23 c24 c25"));
 test("all_fourteen_sound_closed_predicates",(input.source.match(/extendedCellB extended_cell_closed/g)||[]).length===14);
 for(const r of input.called_api.records){
  for(const k of ["full","type","body"])test("api_"+k+"_pin:"+r.module+"."+r.name,r[k]===null?r[k+"_pin"]===null:JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 test("eighty_complete_called_api_records",input.called_api.records.length===80);
 test("no_proof_holes_or_unproved_native_steps",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(input.source));
 test("no_selected_cell_redecision",!/\b(?:cellB|CaseClosed|CaseTree)\b/.test(input.source));
 test("two_prints",(input.source.match(/^#print axioms /gm)||[]).length===2);
 test("acyclic_import_closure_resolved",input.graph.missing.length===0&&input.graph.conflicts.length===0);
 test("all_current81_finite_sources_exact",input.finite_readbacks.length===81&&input.finite_readbacks.every(x=>x.actual.git_blob===x.expected.git_blob&&x.actual.bytes===x.expected.bytes&&x.actual.sha256===x.expected.sha256));
 return {schema:"p196-five-row-joint-cut-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",source:input.source_pin,checks,counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},qualification:"Author text/API/import comparisons only. No Lean, finite decision, model, selector, payload, install or original acquisition. Independent root source review remains separate.",execution:{native:0,model:0,finite_evaluation:0,payload:0}};
}
