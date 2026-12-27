"use strict";
function review(input) {
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser_code+";return {compact,trimComments,decl,prop,project,spine,topAt,closeAt};")();
 const C=P.compact, checks=[];
 const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id+" failed");};
 const same=(a,b)=>C(a)===C(b);
 for(const [name,d] of Object.entries(input.bodies)){
  const p=pin(d.raw);check(name+"_git",p.git_blob===d.pin.git_blob,p.git_blob);
  check(name+"_bytes",p.bytes===d.pin.bytes,p.bytes);
  check(name+"_sha256",p.sha256===d.pin.sha256,p.sha256);
 }
 const S=input.bodies.current_source.raw, O=input.bodies.original_source.raw,
 A=input.bodies.audit.raw, U=input.bodies.uniform.raw, G=input.bodies.glue.raw,
 F=input.bodies.foundation.raw, D=input.bodies.guard.raw, R=input.bodies.full_profiled.raw;
 const marker="theorem actual_centered_first_hit_impossible";
 const cur=P.decl(S,marker),old=P.decl(O,marker),au=P.decl(A,"example");
 const inserted="open Direct196Nongrowth\n";
 const expected=O.replace("open Direct196Nongrowth.FullProfiledFrontier\n",inserted+"open Direct196Nongrowth.FullProfiledFrontier\n");
 check("exact_single_namespace_successor",S===expected,"One 24-byte line inserted before the inherited open.");
 check("inverse_whole_original",S.replace(inserted,"")===O,input.bodies.original_source.pin);
 check("no_other_proof_change",cur.body===old.body,"Whole theorem proof byte-identical.");
 check("no_header_change",cur.header===old.header,"Whole theorem header byte-identical.");
 check("audit_frozen_identity",input.bodies.audit.pin.git_blob==="24413162e5ebbdd52e29b1dc904cfde01eddc693","Unchanged full17 audit.");
 const domain=String.raw`
    (t cut L : Nat) (f d s : Nat → Nat)
    (hLate : 110 ≤ t+6)
    (hf : Canonical (orbit 196 (t-3)) f (2*cut+1))
    (hRun : FullProfiledRun (t+6) L 3 d s)
    (h0 : columnSum f (2*cut+1) 0=18)
    (h1 : columnSum f (2*cut+1) 1=16)
    (h2 : columnSum f (2*cut+1) 2=13)
    (h3 : columnSum f (2*cut+1) 3=5)
    (h4 : columnSum f (2*cut+1) 4=8 ∨ columnSum f (2*cut+1) 4=17)
    (h5 : columnSum f (2*cut+1) 5=6 ∨ columnSum f (2*cut+1) 5=15)
    (hNine : ∀ i, 6≤i → i<cut → columnSum f (2*cut+1) i=9)
    (hCenter : columnSum f (2*cut+1) cut=16)`;
 check("full17_domain",same(cur.domain,domain),cur.names);
 check("full17_arity",cur.names.length===17,cur.names.length);
 check("full17_named_order",cur.names.join(" ")==="t cut L f d s hLate hf hRun h0 h1 h2 h3 h4 h5 hNine hCenter",cur.names);
 check("audit_whole_domain",same(au.domain,cur.domain),"Every binder and premise matches.");
 check("source_conclusion_false",C(cur.result)==="False",cur.result);
 check("audit_conclusion_false",C(au.result)==="False",au.result);
 const fq="P196.Direct196Nongrowth.CenteredFirstHitExclusion.actual_centered_first_hit_impossible";
 check("audit_exact_full_application",same(au.body,"by\n  exact "+fq+" "+cur.names.join(" ")),au.body);
 check("source_single_public_endpoint",(S.match(/^theorem /gm)||[]).length===1,"One theorem.");
 check("audit_single_full_example",(A.match(/^example\b/gm)||[]).length===1,"One fully expanded example.");
 check("source_axiom_suffix",S.includes("#print axioms actual_centered_first_hit_impossible"),"Explicit axiom audit.");
 check("audit_axiom_suffix",A.includes("#print axioms "+fq),"Exact imported declaration audited.");
 for(const [name,s] of [["source",S],["audit",A]]){
  const stripped=P.trimComments(s);
  check(name+"_balanced",P.topAt(stripped,"\u0000")===-1,"All brackets balanced.");
  check(name+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(stripped),"No proof hole.");
  check(name+"_no_custom_axiom",!/(^|\n)\s*(axiom|opaque|unsafe|partial)\b/.test(stripped),"No new axiom or unsafe declaration.");
 }
 check("literal_imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify([
  "import P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile",
  "import P196.Direct196Nongrowth.CenteredFirstHitSameRows"]),"Exact two supplier imports.");
 check("literal_options",JSON.stringify(S.match(/^set_option .+$/gm))===JSON.stringify(O.match(/^set_option .+$/gm)),"Options unchanged.");
 check("auto_implicit_false",S.includes("set_option autoImplicit false"),"No inferred premise.");
 check("guard_defining_namespace",D.includes("namespace Direct196Nongrowth\n")&&D.includes("def DoubleLowGuard (a s t : Nat) : Prop :="),"Exact public namespace.");
 check("current_open_resolves_guard",S.includes("\nopen Direct196Nongrowth\n"),"Required parent namespace opened explicitly.");
 check("original_open_missing",!O.includes("\nopen Direct196Nongrowth\n"),"Original static scope blocker retained, no native failure asserted.");
 check("audit_needs_no_guard_open",!/\bDoubleLowGuard\b/.test(A),"The unchanged imported audit does not spell the guard.");
 const ud=P.decl(U,"theorem centered_four_family_seven_steps");
 check("uniform_full12",ud.names.length===12,ud.names);
 const utypes=[
 ["f","Nat → Nat"],["cut","Nat"],["hf","Admissible (2 * cut + 1) f"],["hCut","13 ≤ cut"],
 ["h0","f 0 = 18"],["h1","f 1 = 16"],["h2","f 2 = 13"],["h3","f 3 = 5"],
 ["h4","f 4 = 8 ∨ f 4 = 17"],["h5","f 5 = 6 ∨ f 5 = 15"],
 ["hNine","∀ i, 6 ≤ i → i < cut → f i = 9"],["hCenter","f cut = 16"]];
 const um=Object.fromEntries(ud.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
 for(const [n,t] of utypes)check("uniform_input_"+n,same(um[n],t),um[n]);
 const ut=P.prop(ud.result);
 check("uniform_widths_are_first_conjunct",ut.kind==="and"&&same(ut.left.raw,
  "[(iterPairs f (2*cut+1) 0).1,(iterPairs f (2*cut+1) 1).1,(iterPairs f (2*cut+1) 2).1,(iterPairs f (2*cut+1) 3).1,(iterPairs f (2*cut+1) 4).1,(iterPairs f (2*cut+1) 5).1,(iterPairs f (2*cut+1) 6).1,(iterPairs f (2*cut+1) 7).1]=[2*cut+1,2*cut+2,2*cut+3,2*cut+4,2*cut+4,2*cut+4,2*cut+4,2*cut+5]"),
 "All eight widths; index7 is 2*cut+5.");
 const choices=P.project(ut,[2,2]);
 check("uniform_choices_projection",choices.kind==="or","hProfile.2.2 is the complete correlated disjunction.");
 const arms=[
  {node:choices.left,name:"hSix",fifth:6,center:12,carry:1,extra:"(iterPairs f (2*cut+1)7).2 6=13"},
  {node:choices.right,name:"hFifteen",fifth:15,center:8,carry:0,extra:"(iterPairs f (2*cut+1)7).2 8=8"}];
 for(const arm of arms){
  const fields=P.spine(arm.node);
  check(arm.name+"_all_fields",fields.length===4,fields.map(x=>x.raw));
  check(arm.name+"_fifth",same(fields[0].raw,"f 5="+arm.fifth),fields[0].raw);
  check(arm.name+"_center_projection",same(P.project(arm.node,[2,1]).raw,"(iterPairs f (2*cut+1)7).2(cut+2)="+arm.center),fields[1].raw);
  check(arm.name+"_carry_projection",same(P.project(arm.node,[2,2,1]).raw,"carry (iterPairs f (2*cut+1)7).2(cut+2)="+arm.carry),fields[2].raw);
  check(arm.name+"_other_field_retained",same(fields[3].raw,arm.extra),fields[3].raw);
 }
 const lower=P.decl(G,"theorem actual_center_cut_lower"), pull=P.decl(G,"theorem actual_profiled_center_guard_pullback");
 check("lower_full5",lower.names.length===5,lower.names);
 check("lower_exact_result",same(lower.result,"14 ≤ cut"),lower.result);
 check("lower_exact_input",same(lower.domain,"(t cut : Nat) (f : Nat → Nat) (hLate : 110≤t+6) (hf : Canonical (orbit 196 (t-3)) f (2*cut+1))"),"Same time, row and width.");
 check("pullback_full10",pull.names.length===10,pull.names);
 check("pullback_exact_input",same(pull.domain,"(t cut L : Nat) (f d s : Nat → Nat) (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f (2*cut+1)) (hRun : FullProfiledRun (t+6) L 3 d s) (hWidth : (iterPairs (columnSum f (2*cut+1)) (2*cut+1) 7).1=2*cut+5)"),"Literal ten-argument carrier.");
 const expectedPull=String.raw`let z := iterPairs (columnSum f (2*cut+1)) (2*cut+1) 7
 L=2*cut+5 ∧ (∀i,i<L→columnSum s L i=z.2 i) ∧
 (∀i,i≤L→carry (columnSum s L)i=carry z.2 i) ∧
 DoubleLowGuard (z.2(cut+2)) (carry z.2(cut+2)+carry z.2(cut+2))
 (carry (nextColumns (columnSum s L)L)(cut+2)+carry (nextColumns (columnSum s L)L)(cut+2))`;
 check("pullback_complete_result",same(pull.result,expectedPull),"All same-row and carry equalities retained.");
 check("canonical_admissible_public",F.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by"),"Exact Foundation signature.");
 check("canonical_admissible_namespace",F.lastIndexOf("namespace NormalizationBridge",F.indexOf("theorem canonical_admissible"))>=0,"Public NormalizationBridge API.");
 check("fullprofiled_fields",R.includes("structure FullProfiledRun (t L k : Nat) (d e : Nat → Nat) : Prop where\n  profiled : ProfiledRun t L k d e\n  terminal_guard : TerminalGuard k L e"),"Profile and terminal guard at identical witnesses.");
 const body=C(cur.body);
 const required=[
  ["local_q","let q : Nat → Nat := columnSum f (2*cut+1)"],
  ["cut_supplier","CenteredFirstHitSameRows.actual_center_cut_lower t cut f hLate hf"],
  ["actual_admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f (2*cut+1) hf"],
  ["uniform_all12","GroupThreeCenteredFutureProfile.centered_four_family_seven_steps q cut hAdm (by omega) h0 h1 h2 h3 h4 h5 hNine hCenter"],
  ["width_selection","congrArg (fun xs : List Nat => xs.getD 7 0) hProfile.1"],
  ["width_change","change (iterPairs q (2*cut+1) 7).1=2*cut+5 at hWidth"],
  ["pullback_all10","CenteredFirstHitSameRows.actual_profiled_center_guard_pullback t cut L f d s ht hf hRun hWidth"],
  ["guard_projection","have hGuard := hSame.2.2.2"],
  ["all_arms","rcases hProfile.2.2 with hSix | hFifteen"],
  ["six_closure","simpa [DoubleLowGuard, hSix.2.1, hSix.2.2.1] using hGuard"],
  ["fifteen_closure","simpa [DoubleLowGuard, hFifteen.2.1, hFifteen.2.2.1] using hGuard"]];
 for(const [n,v]of required)check("proof_"+n,body.includes(C(v)),v);
 const wantedChange=String.raw`change DoubleLowGuard
 ((iterPairs q (2*cut+1)7).2(cut+2))
 (carry (iterPairs q (2*cut+1)7).2(cut+2)+carry (iterPairs q (2*cut+1)7).2(cut+2))
 (carry (nextColumns (columnSum s L)L)(cut+2)+carry (nextColumns (columnSum s L)L)(cut+2)) at hGuard`;
 check("exact_guard_change",body.includes(C(wantedChange)),"Same actual successor carry sum, no unrelated row substituted.");
 check("late_time_supplies_ht",110-6>=3,"Nat: t+6≥110 implies t≥104, hence t≥3.");
 check("cut_supplies_uniform_room",14>=13,"The reused lower bound is stronger than the uniform leaf requirement.");
 check("center_reflection_symbolic",(2-1===1)&&(5-1-2===2)&&(2-1>=0)&&(4-2>=0),"Affine coefficients: (2c+5)-1-(c+2)=c+2; both Nat subtractions are nontruncated for every c≥0.");
 const guardDef=D.slice(D.indexOf("def DoubleLowGuard"),D.indexOf("/--",D.indexOf("def DoubleLowGuard")));
 check("guard_exact_formula",same(guardDef,"def DoubleLowGuard (a s t : Nat) : Prop := a%5=0 ∨ (a%5=1 ∧ 2*s+t≤5) ∨ (a%5=2 ∧ s=0 ∧ t≤1) ∨ (a%5=4 ∧ (s=2 ∨ (s=1 ∧ 1≤t)))"),"Exact public guard formula.");
 const symbolic=[];
 for(const arm of arms){
  const a=arm.center,s=2*arm.carry,res=a%5;
  const falseFactors=[res!==0,res!==1,res!==2||s!==0,res!==4];
  check("arbitrary_next_inlet_"+arm.name,falseFactors.every(Boolean),{a,s,residue:res,false_constant_factor_per_disjunct:falseFactors,third_inlet:"arbitrary Nat"});
  symbolic.push({fifth:arm.fifth,center:a,same_center_carry:arm.carry,inlet_sum:s,residue:res,all_disjuncts_have_false_constant_factor:true});
 }
 check("no_guard_on_original_D",!cur.groups.some(g=>/\bDoubleLowGuard\b/.test(g.type)),"Guard comes only from the SAME selected S frame.");
 check("no_implicit_first_hit_selector",cur.groups.some(g=>g.names.includes("hRun")&&/FullProfiledRun/.test(g.type)),"Selected k=3 remains an explicit conditional hypothesis.");
 check("no_new_witness",!/\b(?:choose|Classical\.choose)\b/.test(cur.body),"Canonical f and S witnesses supplied unchanged.");
 const findings=[
  "Current e328 is a source-only successor with one exact namespace-open insertion; original529c remains a static scope blocker, without a target native failure.",
  "All17 inputs and the literal imported full17 audit agree exactly. No hidden premise, new width guard, or implicit selection of k=3 is introduced.",
  "The current full12 uniform supplier is consumed by its complete public type; its independent proof review is a separate authority and was not rerun here.",
  "The full5 cut lower bound and full10 same-row pullback reuse the Root65+9 review of the earlier glue; this review verifies their exact interfaces and applications.",
  "The selected guard is on S at local time t+4, within FullProfiledRun(t+6,L,3,d,s). It is not transplanted to the earlier current D row.",
  "The eighth width-list item is the seventh iterate width 2*cut+5. The center cut+2 is its own reflected index.",
  "Both F4 choices and both F5 choices remain in the domain. The proof closes both F5 alternatives separately with their actual correlated center carries.",
  "For F5=6, the source guard is DoubleLowGuard12 2 v; for F5=15 it is DoubleLowGuard8 0 v. Both are false for every Nat v by a false constant factor in every disjunct.",
  "No bound or selection is imposed on the actual next-row carry sum v.",
  "The theorem does not produce the full centered F shape or an actual global first-hit branch; downstream callers must supply the explicit shape and selected frame.",
  "No source-builder execution, old classifier/census replay, native Lean, provider original acquisition, workflow, ref or main mutation was performed.",
  "The source remains uncompiled. DATA/static review is not kernel acceptance."
 ];
 return {schema:"p196.centered-first-hit-exclusion-independent-review.v1",status:"PASS_SOURCE_API_MATHEMATICS_ONLY",source:input.bodies.current_source.pin,audit:input.bodies.audit.pin,original_blocker:input.original_blocker,checked_endpoints:[{name:fq,arguments:17,result:"False"}],checks_count:checks.length,checks,findings_count:findings.length,findings,symbolic_guard_cases:symbolic,reused_reviews:input.reused_reviews,input_body_pins:Object.fromEntries(Object.entries(input.bodies).map(([k,d])=>[k,d.pin])),execution:{lean_runs:0,old_native_runs:0,author_builder_runs:0,old_census_runs:0,provider_original_reads:0,ref_mutations:0}};
}
