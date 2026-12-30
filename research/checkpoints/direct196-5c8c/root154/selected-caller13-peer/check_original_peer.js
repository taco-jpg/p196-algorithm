"use strict";
function review(I,H) {
 const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=s=>s.replace(/\s+/g,"");
 const im=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const P=JSON.parse(I.plan),O=JSON.parse(I.parent_plan),rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
 for(const [m,r]of Object.entries(O.providers))add("literal.provider."+m,eq(P.providers[m],r));
 for(const [m,r]of Object.entries(O.pending_providers))add("literal.pending."+m,eq(P.pending_providers[m],r));
 for(const r of O.targets)add("literal.parent_target."+r.module,eq(P.pending_providers[r.module],r));
 for(const k of ["pending_metadata_variants","standard_root_projection_reconciliation","source_review_corrections"])add("literal.qualification."+k,eq(P[k],O[k]));
 add("parent.exact_pin",eq(H.pin(I.parent_plan),P.parent_plan));
 add("graph.domain194",Object.keys(rows).length===194&&eq(Object.keys(rows).sort(),Object.keys(P.graph).sort()));
 const pos=new Map(P.topological_order.map((m,i)=>[m,i]));
 add("graph.topological_domain",pos.size===194&&eq([...pos.keys()].sort(),Object.keys(rows).sort()));
 for(const [m,ds]of Object.entries(P.graph)){
  add("imports."+m,eq(ds,rows[m].imports));
  add("acyclic."+m,ds.every(d=>P.standard_roots.includes(d)||(pos.has(d)&&pos.get(d)<pos.get(m))));
 }
 add("graph.296edges",Object.values(P.graph).flat().filter(d=>!P.standard_roots.includes(d)).length===296);
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]??[])if(!P.standard_roots.includes(d))visit(d);}visit(P.targets[0].module);
 add("graph.minimal194",seen.size===194);
 add("counts.161_32_1",Object.keys(P.providers).length===161&&Object.keys(P.pending_providers).length===32&&P.targets.length===1);
 add("counts.139qualified22null",P.accepted_object_provider_count===139&&P.historical_source_rows_with_null_object_metadata===22);
 add("qualification.no_native",P.status==="SOURCE_ONLY_UNCOMPILED"&&["native_actions","accepted_provider_replays","provider_restorations","object_reads","host_actions","ref_actions"].every(k=>P[k]===0));
 const header=(s,name)=>{const at=s.indexOf("theorem "+name);if(at<0)throw Error(name);const start=at+("theorem "+name).length;return s.slice(start,s.indexOf(":=",start)).trim();};
 for(const M of I.modules){
  const r=rows[M.module];
  for(const k of ["source","audit","imported_audit"])add(M.module+"."+k+".pin",eq(H.pin(M[k]),r[k]));
  add(M.module+".imports",eq(im(M.source),r.imports));
  add(M.module+".pending",r.status==="SOURCE_ONLY_UNCOMPILED");
  add(M.module+".no_admission",!(/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque)\s/gm.test(M.source)));
  add(M.module+".no_bare_by_contra",!(/\bby_contra\b/.test(M.source)));
  const examples=[...M.audit.matchAll(/\bexample\s+([\s\S]*?)(?::=)/g)].map(x=>x[1]);
  add(M.module+".full_count",examples.length===r.full_theorem_count+r.definition_count);
  for(const n of r.theorem_endpoints)add(M.module+".full_type."+n,examples.some(x=>c(x)===c(header(M.source,n.split(".").at(-1)))));
  for(const [k,s]of [["audit",M.audit],["imported",M.imported_audit]])add(M.module+"."+k+".prints",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].replace(/^_root_\./,"")),[...r.theorem_endpoints,...r.definition_endpoints]));
 }
 const A=I.modules[0].source,M=I.modules[1].source,MA=I.modules[1].audit,T=I.modules[2].source,TA=I.modules[2].audit;

 add("X13-OPEN-01",/^open .*SevenColumnProjection/m.test(M)&&/^open .*SevenColumnProjection/m.test(MA),"Physical source and full2 audit must open the defining namespace of wordPrefix.");
 add("API.wordPrefix",I.actual_prefix.includes("namespace SevenColumnProjection")&&I.actual_prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 add("API.growing_private_binding",M.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&M.includes("let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission")&&M.includes("Lean.mkPrivateNameCore supplier name"));
 add("API.growing_private_header",I.ten_source.includes("private theorem growing_emission\n    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)\n    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1)"));
 add("API.growing_shift",I.ten_source.includes("(p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"));
 add("API.NG_emission",I.foundation.includes("(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"));
 add("API.reverse_transition",I.foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 add("API.carry_bound",I.foundation.includes("∀ i, i ≤ L → carry q i ≤ 1"));
 add("API.canonical_unique",I.palindrome_bridge.includes("L = W ∧ ∀ i, i < L → d i = e i"));
 const equations=[
 "(xw : wx = (13+1)%10 + (13+xf6)%10)",
 "(wv : vx = wx%10 + (3+(wx+wf6)/10)%10)",
 "(vu : ux = vx%10 + (6+(vx+vf6)/10)%10)",
 "(ur3f : r34 = 10%10 + (10+(ux+uf6)/10)%10)",
 "(ur3s : r3x = (ux+1)%10 + (ux+uf6)%10)",
 "(r3r2f : r24 = (r34+1)%10 + (r34+(r3x+r3f6)/10)%10)",
 "(r3r2s : r2x = (r3x+(r34+1)/10)%10 + (r3x+r3f6)%10)",
 "(r2r1f : r14 = r24%10 + (r24+(r2x+r2f6)/10)%10)",
 "(r1df : final4 = r14%10 + (r14+r1f5)%10)"
 ];
 equations.forEach((x,i)=>add("scalar.exact_original_equation."+i,A.includes(x)));
 const low=[["x",[4,9,15,5,11],5,1],["w",[9,9,10,12,3],5,0],["v",[10,9,0,4,6],5,0],["u",[1,0,10,4],4,0],["u",[1,0,10,4,10],5,1],["r3",[2,1,0,10],4,1],["r2",[4,2,1,0],4,0],["r1",[8,4,2,0],4,0]];
 for(const [q,list,i,value] of low){let a=0;for(const x of list)a=Math.floor((x+a)/10);add("physical.low_port."+q+i,a===value&&M.includes("carry "+q+" "+i+"="+value));}
 for(const [q,K]of [["w","J"],["v","(J+1)"],["u","(J+2)"],["r3","(J+2)"],["r2","(J+2)"]])add("physical.reverse_sixth."+q,M.includes("(folded_carry_transition "+q+" "+K+" 5 (by omega)")&&M.includes(q+" 5+carry "+q));
 add("physical.seven_modes",["(zx : carry x J=0)","(gw : carry w J=1)","(gv : carry v (J+1)=1)","(zu : carry u (J+2)=0)","(z3 : carry r3 (J+2)=0)","(z2 : carry r2 (J+2)=0)","(z1 : carry r1 (J+2)=0)"].every(s=>M.includes(s)));
 add("physical.seven_NG_cells_two_G_cells",(M.match(/have \w+ := folded_emission_no_overflow/g)||[]).length===7&&(M.match(/have \w+ := selectedCallerGrowingEmission/g)||[]).length===2);
 add("physical.ownwidth6",M.includes("(room : 6≤J)")&&M.includes("(by decide) (by omega) gw")&&M.includes("(by decide) (by omega) gv"));
 add("physical.distinct_free_far_carries",["xFar6Bit","wFar6Bit","vFar6Bit","uFar6Bit","r3Far6Bit","r2Far6Bit","r1Far5Bit"].every(s=>M.includes(s)));
 add("physical.exact_conclusion",M.includes("d 4=10 ∨ d 4=11"));

 const def=s=>s.slice(s.indexOf("def ")+4,s.indexOf("\ntheorem ")).trim();
 const oldDef=def(I.late_one),newDef=def(T);
 add("history.entire_old_predicate_preserved",newDef===oldDef.replace("LateOneCaseLowBranchAt","SelectedCallerLateOneCaseAt")+" ∧\n      columnSum x J 5≠13");
 const rhs=newDef.slice(newDef.indexOf(":=")+2).trim();
 add("history.expanded_body_literal_audit",TA.includes("SelectedCallerLateOneCaseAt t n d = ("+rhs+") := rfl"));
 const before=T.match(/rcases all with ⟨([\s\S]*?)⟩/),after=T.slice(T.lastIndexOf("  exact ⟨")).match(/exact ⟨([\s\S]*?)⟩/);
 add("history.constructor_keeps_every_named_field",before&&after&&c(after[1])===c(before[1])+",notThirteen");
 add("history.original_parent_call",T.includes("actual_sixteen_eight_four_zero_late_one_case t n d late can head"));
 add("history.exact_public_scope",c(header(T,"actual_selected_caller_late_one_case"))===c(I.expected_actual_type));
 add("history.independently_extracted_base_same_target",T.includes("previous_sixteen_eight_four_zero t n d can head"));
 add("history.exact_canonical_clock_join",T.includes("Canonical (orbit 196 (t-4)) r4 n")&&T.includes("Nat.sub_sub,Nat.reduceAdd] using can4")&&T.includes("canonical_unique can4' canU"));
 add("history.column_equality_both_indices",T.includes("rw [digits i fit,digits (n-1-i) (by omega)]")&&T.includes("unfold columnSum reflected"));
 add("history.map_join_correct_orientation",T.includes("(mapsV i fit).trans (columnsSame i fit).symm"));
 add("history.fifth_head_transported",T.includes("sameFive.trans headU5"));
 add("history.two_width_equalities",T.includes("have widthRJ : R=J+1 := by omega")&&T.includes("have widthNJ : n=J+2 := by omega"));
 add("history.same_x_sixth_append",T.includes("wordPrefix (columnSum x J) 5 ++ [columnSum x J 5]")&&T.includes("rw [xFive,thirteen]"));
 add("history.no_unrestricted_false",!header(T,"actual_selected_caller_late_one_case").endsWith(": False")&&T.includes("(selected : (4≤columnSum d n 4"));
 add("history.no_first_hit_premise",!/Palindrome|FirstHit|first_hit/.test(header(T,"actual_selected_caller_late_one_case")));
 add("history.exact109clock",T.includes("(late : 109≤t)")&&(header(T,"actual_selected_caller_late_one_case").match(/\b(?:109|100|102)≤t/g)||[]).length===1);
 add("history.exclusion_inside_same_x",T.includes("b1,e0,h0,notThirteen⟩"));
 return {schema:"p196.selected-caller-x13.independent-whole-source-checks.v1",qualification:"Static whole-source/API/full-type/graph checks and fixed low-carry evaluation; no finite-profile enumeration, native action or accepted proof replay.",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
if(typeof module!=="undefined")module.exports={review};
return review;
