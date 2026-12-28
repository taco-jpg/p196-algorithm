function checkQ14NineExclusionSource(input,U) {
  const observations=[];
  function ck(label,ok,detail=null){observations.push({label,pass:!!ok,detail});}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function rid(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
  const P=input.pool;
  for(const [pin,x] of Object.entries(P)){
    ck("Whole pooled body "+pin,typeof x.body==="string" && eq(rid(x.body),{bytes:x.record.bytes,computed_git_blob:x.record.computed_git_blob,sha256:x.record.sha256}) && x.record.computed_git_blob===pin);
  }
  for(const [role,pin] of Object.entries(input.refs))ck("Required complete role "+role,!!P[pin],pin);
  const S=P[input.refs.source].body,A=P[input.refs.audit].body;
  const M=JSON.parse(P[input.refs.map].body),I=JSON.parse(P[input.refs.inverse].body);
  const declaration=Function(P[input.refs.declaration_parser].body+";return declaration;")();
  const D=declaration(S,input.endpoint),B=declaration(P[input.refs.parent_source].body,input.parent_endpoint);
  const E=declaration(A.replace(/^example$/m,"theorem audit_full60"),"audit_full60");
  ck("Frozen source selected",input.refs.source==="26f27d1720f158f958d742faeaef5e37a084d188");
  ck("Frozen audit selected",input.refs.audit==="90204dcbb9c5f0aa0c88675d8ec71b53e6ce5cf5");
  ck("Exact parent60 formal header",D.header===B.header && D.header===M.literal_header);
  ck("All60 ordered parent arguments",D.args.length===60 && eq(D.args,B.args) && eq(D.args,M.ordered_arguments));
  ck("Entire original parent result",M.whole_parent_result===B.result && D.result==="("+B.result+") ∧\n    q (i+4)≠9");
  ck("Complete selected result in map",D.result===M.complete_result);
  ck("Direct qH exclusion, no DH caller assumption",M.new_conclusion==="q (i+4)≠9" && M.new_assumptions.length===0);
  ck("Complete public proof in map",D.proof===M.complete_public_proof.trim());
  ck("Single parent application",D.proof.split(input.parent_module+"."+input.parent_endpoint).length===2);
  ck("Literal all60 parent operand block",D.proof.includes(input.parent_module+"."+input.parent_endpoint+"\n"+M.exact_parent_operand_block));
  ck("Whole parent constructor retained",D.proof.includes("refine ⟨hWhole,?_⟩"));
  ck("Assumption is introduced internally",D.proof.includes("intro hQH"));
  ck("Single selected public theorem",[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]).join()===input.endpoint);
  ck("Only intended parent import",[...S.matchAll(/^import (.*)$/gm)].map(x=>x[1]).join()===input.parent_module);
  ck("Audit imports selected module",[...A.matchAll(/^import (.*)$/gm)].map(x=>x[1]).join()===input.module);
  ck("Audit literal full60 type",E.header===D.header && E.result===D.result);
  ck("Audit all60 application",E.proof.replace(/\s+/g," ").trim()==="exact "+input.module+"."+input.endpoint+" "+D.args.join(" "));
  ck("Audit exact axioms endpoint",A.includes("#print axioms "+input.module+"."+input.endpoint));
  ck("Source exact axioms endpoint",S.includes("#print axioms "+input.endpoint));
  ck("No public broad solver",!/\b(?:omega|simp_all|aesop|linarith|nlinarith|unfold|native_decide)\b/.test(D.proof));
  ck("No incomplete proof or new axiom",!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b/m.test(S));
  ck("Current observations remain absent",input.native_result===null && input.object===null && input.observed_axioms===null);
  ck("Operations remain source-only",Object.values(input.operations).every(x=>x===0));
  ck("15 new small helpers",M.new_scalar_helpers.length===15 && M.new_scalar_helper_count===15);
  ck("11 literal declarations",M.copied_declarations.length===11);
  for(const c of M.copied_declarations){
    const donor=P[c.donor.computed_git_blob]?.body;
    ck("Literal copied declaration "+c.name,typeof donor==="string" && donor.includes(c.body) && S.includes(c.body));
  }
  for(const h of M.new_scalar_helpers){
    const d=declaration(S,h.name);
    const n=d.header.match(/^\(([^)]*) : Nat\)/);
    const nn=n?n[1].trim().split(/\s+/).length:0;
    ck("Complete helper body "+h.name,S.includes(h.body) && eq(rid(h.body),h.record));
    ck("Bounded Nat helper "+h.name,nn===h.nat_value_arguments && nn>0 && nn<=3);
    ck("Manual symbolic assessment "+h.name,typeof h.manual_assessment==="string" && h.manual_assessment.length>0 && h.verification==="MANUAL_SYMBOLIC_SOURCE_IMPLICATION_ONLY_NO_LEAN_OR_ENUMERATION");
  }
  ck("Max new scalar Nat arity3",M.max_new_scalar_nat_values===3 && Math.max(...M.new_scalar_helpers.map(x=>x.nat_value_arguments))===3);
  const seams=[
    ["Q_T14 selector",["h10.2.2.1.symm.trans hQAtT","h11.2.2.1.symm.trans hQAtT","h15.2.2.1.symm.trans hQAtT"]],
    ["Parent six groups",["⟨hBase,_hNoBackSixteen,_hUUpper,hRUpper,_hQUpper,_hSUpper⟩"]],
    ["Corrected D16 nine groups",["⟨_hOld,hHRoom,hATET,_hFT,_hAH,_hFH,hLow,hRows,_hQMapH⟩"]],
    ["Q14 thirteen-field projection",["⟨_hUT,_hRT,_hQT,_hST,hBDH,hBUH,hBRH,hDE,hULower,","_hUHi,_hRHi,_hSLo,_hSHi⟩"]],
    ["H low/reflect tuples",["[hLDH,hBDH,Nat.add_assoc]","[hLUH,hBUH,Nat.add_assoc]","[hLRH,hBRH,Nat.add_assoc]"]],
    ["R_H bound retained",["hRcH hRUpper"]],
    ["Q_H9 forces R_H4",["small_q_nine_r_four (r (i+4))","hRMapH with ⟨hRH,hBRK⟩"]],
    ["R_H4 forces U_H11",["small_r_four_u_eleven (u (i+4))","[hRH] using hUMapH"]],
    ["U_H11 forces D_H15",["small_u_eleven_d_fifteen (d (i+4))","[hUH] using hDMapH"]],
    ["E_H9 selected after D_H15",["hFourteen.1.symm.trans hDH","exact hHigh.2"]],
    ["E_T6 used literally",["hHPrev,hDH,hEH,hATET.2,hLEH,hLEK"]],
    ["E reflected upper at H",["hEcH.2.2.2.2.2.2.2.2"]],
    ["E reflected upper at K",["hEcK.2.2.2.2.2.2.2.2"]],
    ["E ordinary lower at K",["hEcK.2.2.2.2.2.1"]],
    ["D reflected upper at K",["hDcK.2.2.2.2.2.2.2.2"]],
    ["K SAME E map",["growing_balance e (L+2) (i+5) he hKPos hEKR hEG","rw [hED (i+5) hEKR] at h"]],
    ["K SAME D map",["nongrowing_balance d (L+3) (i+5) hd hDKR hDNG","rw [hDU (i+5) hDKR] at h"]],
    ["K SAME U map",["nongrowing_balance u (L+3) (i+5) hu hDKR hUNG","rw [hUR (i+5) hDKR] at h"]],
    ["Final reflected R contradiction",["hRcK.2.2.2.2.1","hRcK.2.2.2.2.2.2.2.1","small_reflected_one_not_zero (r (i+5))"]]
  ];
  for(const [label,spans] of seams)ck(label,spans.every(x=>D.proof.includes(x)));
  const idx=declaration(S,"exclusion_indices");
  ck("Only inherited H room drives indices",idx.header==="(L i : Nat) (_h : i+4<L)" && !idx.result.includes("i+5<L ∧"));
  ck("No direct ray or leading supplier added",!S.includes("GrowingMatchedNineFiniteRay.") && !S.includes("GrowingLeadingColumns.") && !S.includes("previous_nine_zero_low_one_back_impossible"));
  ck("New index and stage counts",I.pair_count===2 && I.stage_count===2 && I.position_count===2 && I.pairs.length===2 && I.stages.length===2 && I.dependency_edits.length===0);
  for(let k=0;k<I.pairs.length;k++){
    const p=I.pairs[k],st=I.stages.filter(s=>s.pair===k),before=I.pool[p.before.computed_git_blob]?.body,after=I.pool[p.after.computed_git_blob]?.body;
    let forward=before;
    for(const t of st){ck("Forward preimage "+k,forward.slice(t.start_utf16,t.start_utf16+t.before_text.length)===t.before_text);forward=forward.slice(0,t.start_utf16)+t.after_text+forward.slice(t.start_utf16+t.before_text.length);}
    ck("Whole forward pair "+k,forward===after && eq(rid(after),p.after));
    let reverse=after;
    for(const t of [...st].reverse()){ck("Reverse preimage "+k,reverse.slice(t.start_utf16,t.start_utf16+t.after_text.length)===t.after_text);reverse=reverse.slice(0,t.start_utf16)+t.before_text+reverse.slice(t.start_utf16+t.after_text.length);}
    ck("Whole reverse pair "+k,reverse===before && eq(rid(before),p.before));
    ck("Selected whole pair "+k,after===(k===0?S:A) && before==="");
  }
  ck("Twelve manual topics",M.manual_review_topics.length===12);
  ck("Parent peer joined literally",input.refs.parent_peer_index==="886a133fe6d837f3244a708cbd758db6249e495a" && input.refs.parent_peer_review==="b6a2e4e9c2175e73be85bfc84c768926b77b1129");
  ck("Scoped ownership",input.ownership.root_claim==="p196-r179-b16-q14-dH15-qH9-exclusion60" && input.ownership.event===13348);
  return {schema:"p196-root179-b16-q14-nine-exclusion60-source-checks-v1",status:observations.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISON",check_count:observations.length,failed:observations.filter(x=>!x.pass),observations,selected:input.selected,full_arity:60,new_helper_count:15,copied_declarations:11,inverse_counts:{pairs:2,stages:2,positions:2},manual_topics:12,qualification:"This compares source, interfaces and byte recovery. It does not execute Lean, a proof helper, an old gate, a finite search or a native process.",operations:input.operations};
}
