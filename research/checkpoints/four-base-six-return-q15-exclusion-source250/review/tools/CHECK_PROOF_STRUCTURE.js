function reviewSource250Structure(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),U=eval("(function(){"+load("root250_type_utilities_raw")+";return {decls,telescope,compact};})()"),src=load("root250_source_raw"),audit=load("root250_audit_raw"),ds=U.decls(src),get=n=>{const x=ds.filter(d=>d.name===n);if(x.length!==1)throw Error("Source250 declaration:"+n);return x[0];},checks=[...load("root250_root_exact_helper_checks").map(x=>({name:"exact zero-credit helper:"+x.name,pass:x.pass,origins:x.origins}))];
 const check=(name,pass)=>checks.push({name,pass:!!pass}),compact=U.compact;
 const g=get("same_matched_six_eighteen_return_not_fifteen").body,a=get("existing_exhaustive_six_attachment").body,w=get("same_small_low110_four_six_eleven_base_six_fifteen_exclusion").body;
 check("generic endpoint retained before decomposition",g.includes("refine ⟨state,?_⟩")&&g.indexOf("refine ⟨state,?_⟩")<g.indexOf("obtain ⟨room"));
 check("base6 uses exact atLarge branch",g.includes("atLarge (Or.inr (Or.inl rfl))")&&g.includes("change R i+20=4*6+2*x+y at rBalance")&&g.includes("change Q i=2*R i+z at qValue"));
 check("local balance is independent of original inlet Q",g.includes("six_endpoint_q_balance (R i) (Q i) x y z rBalance qValue")&&!g.includes("Q i=18"));
 check("actual low U and T bits retained at next index",g.includes("change carry U j=1 at nextULow")&&g.includes("change carry T j=1 at nextTLow"));
 check("reflected bits use SAME next frame",["x","y","z"].every(v=>g.includes("change "+v+"="))&&g.includes("let j := i+1")&&g.includes("let a := carry U (L-(j+1))")&&g.includes("let b := carry T (L-(j+1))")&&g.includes("let c := carry R (L-(j+1))"));
 check("three high transitions and two nongrowth emissions",["row_high U L j hU jL","row_high T L j hT jL","row_high R L j hR jL","row_ng U L j hU jL hcU","row_ng T L j hT jL hcT"].every(s=>g.includes(s)));
 check("same original phase provider at exact endpoint",compact(g).includes("same_matched_ancestor_phase_step P U W i 6 hP room hGrowP hPU (by decide) matched"));
 check("matched/lower cases bound below16; upper bounded16",["six_normal_bound (U j) base bounded emission","six_lower_bound (U j) emission","six_upper_bound (U j) emission"].every(s=>g.includes(s)));
 check("old scalar consumes all actual bits and emissions",compact(g).includes("high111_at_most_sixteen (U j) (T j) (R j) a b c uBound aBit bBit cBit highU highT highR nextT nextR"));
 check("same phase recovers actual Upper case",g.includes("have upper : UpperMismatch P W j")&&g.includes("below_sixteen_contradiction")&&(g.match(/rcases phase with/g)||[]).length===2);
 check("accepted13 HeadTen applied at SAME j with complete inputs",compact(g).includes("same_head_ten_upper_reflected_zero P U W L j hP hU hLW hGrowP hPU hP0 room upper"));
 check("contradiction uses actual a zero and one",g.includes("Nat.zero_ne_one (aZero.symm.trans forced.2)"));
 check("final bounds use all three bit bounds and actual balance",compact(g).includes("six_nonfifteen_bounds (Q i) x y z xBit yBit zBit qBalance noAll"));
 check("later selected witness and whole parent reused",a.includes("obtain ⟨finish,base,parentBody,atSeven⟩ := state")&&a.includes("refine ⟨finish,base,⟨parentBody,atSeven⟩,?_⟩"));
 check("Q18/base6 remain conclusion guards",a.includes("intro initialEighteen baseSix")&&a.includes("middle_not_eighteen (Q i) middle.1 initialEighteen"));
 check("same later endpoint taken from supplied eighteen suffix",a.includes("have current := eighteen.2.2.2")&&a.includes("simpa only [baseSix] using current")&&compact(a).includes("same_matched_six_eighteen_return_not_fifteen P U W L finish hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR endpoint"));
 check("complete249 proof called once", (w.match(/same_small_low110_four_six_eleven_base_seven_controlled_reentry/g)||[]).length===1&&w.includes("refine ⟨previous,?_⟩"));
 check("first selected witness and base2 guard preserved",w.includes("obtain ⟨finish,parentBody,atBaseTwo⟩ := previous.2 qFour uSix qEleven")&&w.includes("refine ⟨finish,⟨parentBody,atBaseTwo⟩,?_⟩")&&w.includes("intro uTwelve")&&w.includes("(atBaseTwo uTwelve)"));
 check("no fresh finite-return witness search",![g,a,w].some(s=>/\b(Nat\.find|Classical\.choose|Nat\.findX|WellFounded\.fix)\b/.test(s))&&!src.includes("same_lower_four_low010_has_finite_matched_exit"));
 const headDecl=U.decls(load("root250_headten_origin_raw")).find(d=>d.name==="same_head_ten_upper_reflected_zero"),phaseDecl=U.decls(load("root250_phase_origin_raw")).find(d=>d.name==="same_matched_ancestor_phase_step");
 check("accepted head supplier exact13 interface",U.telescope(headDecl.header).args.length===13&&U.telescope(headDecl.header).result==="carry U (L-(i+1))=0");
 check("phase supplier exact11 interface and disjunction",U.telescope(phaseDecl.header).args.length===11&&phaseDecl.header.includes("hi : i + 1 < V")&&phaseDecl.header.includes("UpperMismatch A V (i + 1)"));
 const out={schema:"p196-root797-source250-current-proof-structure-v1",source:load("root250_source_pin"),audit:load("root250_audit_pin"),checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),helper_reuse:load("root250_root_exact_helper_checks"),supplier_headers:{HeadTen:headDecl.header,phase:phaseDecl.header},native_execution:0,old_suite_reruns:0};
 store("root250_root_structure_review",out);if(out.failed.length)throw Error("Source250 structure:"+out.failed.map(x=>x.name).join("; "));return {checks:out.total,passed:out.passed,exact_reused_helpers:6};
}
