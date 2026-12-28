function verifyZeroTenSevenMidpointSource437(I,U,P,AP){
 "use strict";
 const observations=[];
 const add=(name,ok,detail=null)=>observations.push({name,pass:!!ok,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const recEq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const norm=s=>s.replace(/\s+/g," ").trim();
 const get=r=>I.pool[I.roles[r]];
 const J=r=>JSON.parse(get(r).body);
 for(const [key,w] of Object.entries(I.pool)){const actual=id(w);add("whole-body:"+key,actual.computed_git_blob===key&&recEq(actual,w.record));}
 for(const [r,key] of Object.entries(I.roles))add("role:"+r,!!I.pool[key]);
 const M=J("map"),S=get("source").body,A=get("audit").body, D=P(S,M.endpoint),parent=P(get("parent_source").body,M.parent.endpoint),aud=AP(A),iv=J("inverse");
 add("selected-source",I.roles.source==="b7444618fa2cb2dcdd828c64f67d4364fd47b044");
 add("selected-audit",I.roles.audit==="257e7821cab3a599f70b9fd5518ddf78d8effb82");
 add("original-eight-header",D.header===parent.header&&eq(D.args,M.original_arguments)&&D.args.length===8);
 add("whole-parent-result-literal",D.result.includes(parent.result)&&D.result.indexOf(parent.result)<5);
 add("complete-public-result",D.result===M.public_result.trim());
 add("old-same-witness-tail",D.result.includes(M.old_tail.trim()));
 add("added-implication-literal",D.result.includes(M.added_result.trim()));
 add("only-two-returned-conditions",eq(M.returned_conditions,["columnSum p L j=7","L=2*j+3"])&&M.new_caller_arguments.length===0);
 add("parent-called-once",(D.proof.match(/global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile/g)||[]).length===1&&D.proof.includes(M.parent_operands));
 add("same-selected-operands",D.proof.includes("hParent.2 "+M.selected_operands));
 add("generic-prefix-literal",D.proof.startsWith(M.generic_common_prefix));
 add("no-eight-specific-call",!D.proof.includes("global_not_nine_three_nongrowing_zero_ten_eight"));
 add("one-parent-import",S.split("\n").filter(x=>x.startsWith("import ")).length===1&&S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile\n"));
 add("two-full-audits",aud.length===2&&eq(aud.map(x=>x.args.length),[8,17]));
 add("audit-full8-type",norm(aud[0].result)===norm(D.result)&&eq(aud[0].args,M.original_arguments));
 add("audit-full8-application",norm(aud[0].proof)===M.endpoint+" "+M.parent_operands);
 const tail=M.old_tail.slice(M.old_tail.indexOf("∃"));
 add("audit-full17-type",norm(aud[1].result)===norm(tail+" ∧\n"+M.added_result));
 add("audit-full17-arguments",eq(aud[1].args,[...M.original_arguments,...M.consequent_arguments]));
 add("audit-full17-application",norm(aud[1].proof)==="("+M.endpoint+" "+M.parent_operands+").2 "+M.selected_operands);
 add("source-and-audit-axiom-queries",S.includes("#print axioms "+M.endpoint)&&A.includes("#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointProfile."+M.endpoint));
 add("public-solver-free",!/\b(omega|simp_all|aesop|decide|native_decide|exact_mod_cast|linarith)\b/.test(D.proof));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no-proof-placeholders",!/\b(sorry|admit|axiom|unsafe|partial)\b/.test(code));
 add("no-new-induction-or-find",!/\b(induction|strongRecOn|Nat\.find)\b/.test(S));
 add("copy-count",M.copied_declarations.length===12);
 for(const c of M.copied_declarations){
  const chosen=P(S,c.name).declaration,donor=P(get("eight_source").body,c.name).declaration;
  add("literal-copy:"+c.name,chosen===donor&&chosen===c.body);
 }
 add("new-helper-count",M.new_helpers.length===10);
 for(const h of M.new_helpers)add("helper-complete:"+h.name,P(S,h.name).declaration===h.body);
 const manual=J("manual");
 add("ten-manual-helper-assessments",manual.helper_assessments.length===10&&eq(manual.helper_assessments.map(x=>x.name),M.new_helpers.map(x=>x.name)));
 add("fifteen-manual-topics",manual.topics.length===15);
 add("inverse-counts",eq(iv.counts,{pairs:2,stages:3,positions:3,bodies:4}));
 for(const [key,w] of Object.entries(iv.bodies))add("inverse-body:"+key,id(w).computed_git_blob===key&&recEq(id(w),w.record));
 let stages=0,positions=0;
 for(const pair of iv.pairs){
  let current=iv.bodies[pair.before.computed_git_blob].body;
  const originals=[];
  for(const st of pair.stages){
   stages++;const before=current;add("stage-before:"+st.before,U.rawIdentity(U.utf8Encode(before,33554432)).computed_git_blob===st.before);
   for(const sp of st.spans){
    positions++;add("position-before:"+pair.path+":"+positions,current.slice(sp.offset_utf16,sp.offset_utf16+sp.before.length)===sp.before);
    current=current.slice(0,sp.offset_utf16)+sp.after+current.slice(sp.offset_utf16+sp.before.length);
   }
   add("stage-after:"+st.after,current===iv.bodies[st.after].body);
   originals.push({stage:st,before,after:current});
  }
  add("pair-after:"+pair.path,current===iv.bodies[pair.after.computed_git_blob].body);
  for(const x of originals.reverse())for(const sp of [...x.stage.spans].reverse())current=current.slice(0,sp.offset_utf16)+sp.before+current.slice(sp.offset_utf16+sp.after.length);
  add("pair-inverse:"+pair.path,current===iv.bodies[pair.before.computed_git_blob].body);
 }
 add("inverse-observed-counts",stages===3&&positions===3);
 const correction=J("correction"),span=correction.span,before=get("pre_alias_draft").body;
 add("alias-correction-complete",before.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before&&before.slice(0,span.offset_utf16)+span.after+before.slice(span.offset_utf16+span.before.length)===S);
 add("public-type-preserved-by-correction",P(before,M.endpoint).type===D.type);
 add("proof-locals-preserved-by-correction",before.slice(before.indexOf("    intro hSeven hMid"))===S.slice(S.indexOf("    intro hSeven hMid")));
 add("local-type-no-forward-alias",!/\b[GVE]\s/.test(span.after));
 const needles=[
 ["A-current-from-parent","simpa only [hSeven] using hAValue"],
 ["A-center-from-parent-mirror","rw [eight_a_mirror L j hMid] at hs"],
 ["A-current-next-back","rw [eight_a_back N L j hWidthA hMid]"],
 ["A-after-back-zero","rw [seven_a_after_index N j hNMid]"],
 ["u-center-from-SAME-map","simpa only [hSeven,hAOutput,hABNext] using hIncoming"],
 ["U-back-center","(eight_center_back u L j hMid).trans hUOut"],
 ["T-center-emission","eight_center_emission u L j hu hMid hcU"],
 ["R-center-emission","eight_center_emission (T u L) L j hT hMid hcT"],
 ["G-center-SAME-map","rw [hQMap (j+1) hNextL,hRNext,hRLow] at he"],
 ["E-growing-join","exit_growing_balance G L (j+1) hG"],
 ["E-current-growing-exit","seven_exit_six"],
 ["actual-E-time","NormalizationBridge.canonical_admissible (orbit 196 (t-3+1)) e ell hProfile.run.start"],
 ["E-nongrowth-from-original","hLater (t-3+1) (Nat.lt_succ_self (t-3)) (eight_e_clock t hCommon.1)"],
 ["V-current-full-emission","rw [eight_e_previous_mirror ell j hEllMid,hEj,hEL,hELThird] at he"],
 ["V-center-full-emission","rw [eight_e_center_mirror ell j hEllMid,hENext,hELNext,hELSecond] at he"],
 ["guard-from-original-profile","(hProfile.three (by rfl) (j+1) hERoom.2.1).1"],
 ["permitted-guard","have hGuardValue : DoubleLowGuard 11 2 1"],
 ["old-A-prefix-projection","exact (hPrefix k hk hjk).2.2.2.2"],
 ["nine-interval-call","seven_nine_interval A N j hA hNMid hj4 hAThree hAPrefix"],
 ["same-final-witness","exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree"]
 ];
 for(const [name,needle] of needles)add("proof-interface:"+name,D.proof.includes(needle));
 add("manual-no-fringe-claim",manual.topics.find(x=>x.name==="nine_interval").assessment.includes("initial fringe"));
 add("parent-peer-whole",I.roles.parent_peer_index==="b498878116eefa4db76199978f7fc8df23d5430c"&&I.roles.parent_peer_review==="6ec645c23e7a069f24f89d15d0b1134b59277e0e");
 add("source-only-operations",I.qualification.native===0&&I.qualification.finite_search===0&&I.qualification.old_gates_reused_without_invocation===true);
 return {schema:"p196.seven-midpoint.source-comparison.v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",check_count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,qualification:"Literal source, identity, interface and inverse checks; manual proof review is separate. No Lean/native evaluation, enumeration, or ancestor comparison."};
}