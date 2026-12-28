function compareG1NineMatchedFirstExitSource437(I,U){
 const checks=[],norm=s=>String(s).replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
 const id=w=>w.record??w;
 const rid=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const sameId=(a,b)=>["bytes","computed_git_blob","sha256"].every(k=>id(a)[k]===id(b)[k]);
 try{
  const role=n=>I.pool[I.roles[n]],source=role("source").body,audit=role("audit").body;
  const P=Function(I.source_parser.body+";return parseDH16Declaration;")();
  const X=Function(I.lexical.body+";return q14ThreeLexical437;")()();
  const M=JSON.parse(role("operand_map").body),V=JSON.parse(role("creation_inverse").body);
  const F=JSON.parse(role("first_complete").body),L=JSON.parse(role("manual_ledger").body),H=JSON.parse(role("prepublication_history").body);
  C("bounded-direct-input",Object.keys(I.pool).length===37&&I.inventory.whole_bodies===37,"Thirty-seven complete bodies including both exposure history and the missing-private-helper correction.");
  for(const[key,w]of Object.entries(I.pool))C("identity:"+key,sameId(rid(w),w)&&key===w.record.computed_git_blob,"Exact whole UTF-8/Git/SHA identity.");
  for(const name of ["source_parser","lexical","utility"])C("utility:"+name,sameId(rid(I[name]),I[name]),"Held source helper identity.");
  C("selected-source",I.roles.source==="6241d4e9107914b3404c9c1aed721238c9a16a6d","Frozen first complete selected source.");
  C("selected-audit",I.roles.audit==="d7becac440d36e798dc8559763ccde8ee29951ac","Frozen full imported audit.");
  C("first-source",F.source.body===source&&sameId(F.source,role("source")),"Complete selected source in FirstComplete.");
  C("first-audit",F.audit.body===audit&&sameId(F.audit,role("audit")),"Complete selected audit in FirstComplete.");
  C("single-public",(source.match(/^theorem /gm)||[]).length===2,"Old original8 endpoint retained; a stronger original8 endpoint is added.");
  C("source-scope",source.includes("SOURCE_ONLY_UNCOMPILED")&&source.includes("not a global exclusion"),"Finite entry only; no admission claim.");
  C("import",source.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineFourPrefix\n"),"Exact prefix dependency.");
  C("no-placeholder",!/^\s*(?:private\s+)?(?:axiom|unsafe|opaque)\b/m.test(source)&&!/(?:^|\s)(?:sorry|admit|native_decide)(?:\s|$)/m.test(source),"No placeholder or native tactic.");
  const D=P(source,I.matched_endpoint),Old=P(role("prefix_source").body,"global_not_nine_three_nongrowing_nine_four_prefix");
  C("original8",norm(D.header)===norm(Old.header)&&eq(D.args,M.original_public_arguments)&&D.args.length===8,"All original caller binders retained.");
  C("whole-parent",norm(X.strip(X.split(D.result,"∧")[0]))===norm(Old.result),"Whole previous original8 prefix result remains first.");
  C("mapped-type",norm(D.type)===norm(M.public_type),"Whole public type in the operand map.");
  C("parent-call",D.proof.includes("have hOld := global_not_nine_three_nongrowing_nine_four_prefix t ell W d e g hCommon hK3\n  refine ⟨hOld,?_⟩"),"Single direct parent call, no inherited proof reimplementation.");
  C("same-history",D.proof.includes("have hPrefix := hOld.2 p L hHistory hEleven hcU hcT hcR hGNine hUFour"),"Same nine consequent operands.");
  C("only-existing-conditions",norm(D.result).endsWith(norm(M.matched_result))&&!D.header.includes("guard"),"All new finite result stays under the original returned conditions.");
  let n=0;const renamed=audit.replace(/^example\b/gm,()=>"theorem audit_"+n++);
  const A0=P(renamed,"audit_2"),A1=P(renamed,"audit_3");
  C("audit-count",n===4,"Old full8/17 and stronger full8/17 imported terms.");
  C("audit8-type",norm(A0.type)===norm(D.type)&&eq(A0.args,D.args),"Exact whole original8 imported type.");
  C("audit8-call",norm(A0.proof)===norm(I.matched_endpoint+" "+D.args.join(" ")),"Complete direct original8 application.");
  C("audit17-args",eq(A1.args,M.original_public_arguments.concat(M.consequent_arguments))&&A1.args.length===17,"Original8 plus unchanged nine consequent inputs.");
  C("audit17-result",norm(A1.result)===norm(M.matched_result),"Entire existential/interval/carry result retained.");
  C("audit17-call",norm(A1.proof)===norm("("+I.matched_endpoint+" "+D.args.join(" ")+").2 "+M.consequent_arguments.join(" ")),"Same caller and consequent operands.");
  C("queries",source.includes("#print axioms "+I.matched_endpoint)&&audit.includes("#print axioms "+I.namespace+"."+I.matched_endpoint),"Both exact axiom queries present and unrun.");
  C("seven-literal-helpers",M.literal_helpers.length===7,"Seven existing whole declarations reused, including the locally required private Support helper.");
  for(const h of M.literal_helpers){
   const selected=P(source,h.name).declaration,donor=P(role("prefix_source").body,h.name).declaration;
   C("literal-helper:"+h.name,selected===donor&&selected===h.declaration&&source.indexOf(selected)===h.selected_offset&&role("prefix_source").body.indexOf(donor)===h.donor_offset,"Whole literal declaration and both positions.");
  }
  C("three-literal-spans",M.literal_spans.length===3,"Existing width/map, incoming canonical map, and Support proof spans.");
  for(const s of M.literal_spans)C("literal-span:"+s.name,source.slice(s.selected_offset,s.selected_offset+s.body.length)===s.body&&role("prefix_source").body.slice(s.donor_offset,s.donor_offset+s.body.length)===s.body&&sameId(rid(s),s),"Whole source bytes and exact selected/donor offsets.");
  C("new-small-helper-arities",eq(M.small_arithmetic.map(x=>x.Nat_arguments),[5,3,2]),"Three new arithmetic implications, at most5 natural variables.");
  for(const h of M.small_arithmetic)C("small-helper:"+h.name,P(source,h.name).declaration===h.declaration&&L.small_arithmetic.some(x=>x.name===h.name&&x.declaration===h.declaration),"Complete manually assessed arithmetic declaration.");
  for(const a of M.adapters)C("adapter:"+a.name,P(source,a.name).declaration===a.declaration,"Exact new Foundation interface adapter.");
  for(const a of M.assemblies)C("assembly:"+a.name,norm(P(source,a.name).type)===norm(a.type),"Complete proof assembly interface.");
  const Offset=P(role("offset_source").body,"physical_matched_growing_offset");
  C("offset14-interface",Offset.args.length===14&&I.roles.offset_source==="915632d984e9d9d1b0cc9ec3d93acb56a58064be","Fixed accepted offset source; no gate replay.");
  const fq="P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset";
  const Init=P(source,"incoming_one_four_match");
  const call0=X.call(Init.proof,fq,"\n  exact");
  C("initial-offset14",call0.length===14&&eq(call0.slice(0,6),["a","N","1","1","3","1"]),"Initial matched c3 specialization.");
  C("initial-no-growth-exclusion",Init.proof.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two a N ha hZero")&&Init.proof.includes("exact ⟨hGrow,hMatched.1,hMatched.2⟩"),"Existing outer lower bound supplies growth and matched1 ports.");
  const Adv=P(source,"advance_inlet"),chunks=Adv.proof.split(fq).slice(1);
  C("two-propagation-offset-calls",chunks.length===2,"Exactly c6 and c3 advance cases.");
  chunks.forEach((chunk,i)=>{
   const args=X.atoms(chunk.slice(0,chunk.indexOf("\n      exact")));
   C("advance-offset14:"+i,args.length===14&&eq(args.slice(0,6),i===0?["a","N","k","3","6","(backCarry a N (k-1))"]:["a","N","k","6","3","(backCarry a N (k-1))"]),"Same preceding reflected bit and correct3/6 alternation.");
   C("advance-inlets:"+i,args.slice(6).map(norm).join("|")===["ha","⟨hk0,hk⟩","hGrow",i===0?"hThree":"hSix","hLowA","rfl","((hMap k (by omega)).trans hNine)","⟨by decide,by decide⟩"].map(norm).join("|"),"All eight proposition operands preserve the same row and index.");
  });
  C("triple-port-step",Adv.proof.includes("nongrowing_nine_step u L k hu")&&Adv.proof.includes("nongrowing_nine_step (T u L) L k hT")&&Adv.proof.includes("nongrowing_nine_step (R u L) L k hR"),"Each same nongrowth row advances exactly once.");
  const Step=P(source,"nongrowing_nine_step");
  C("nine-port-bounds",Step.proof.includes("backCarry_bounded q L (k+1) hq.2.2.1")&&Step.proof.includes("rw [hBack,hNine] at hRef")&&Step.proof.includes("rw [hNine,hLow,hNextBack] at hMap"),"Reflected bit, ordinary carry and exact emission all retained.");
  const Exit=P(source,"first_exit_profile");
  C("exit-profile-inlets",Exit.proof.includes("scalar_emission_upper (u j) (T u L j)")&&Exit.proof.includes("scalar_nine_step (T u L j) (R u L j)")&&Exit.proof.includes("hTUpper hBT hBR hET hMT hER"),"U upper feeds T/R nine implication with complete reflected inlets.");
  C("exit-not-nine",Exit.proof.includes("hUpper hBU hNot hEU")&&Exit.proof.includes("(by simpa only [hTNine] using hMU)"),"The first non-nine condition is used only at the exact U-to-T equation.");
  C("exit-low-ports",Exit.proof.includes("rw [hFourteen,hULow]")&&Exit.proof.includes("rw [hTNine,hTLow]")&&Exit.proof.includes("rw [hRNine,hRLow]"),"Low-next100 follows ordinary recursion, not inferred from reflected bits.");
  const Fin=P(source,"uniform_first_exit");
  C("finite-witness",Fin.proof.includes("hu.2.2.2.1 1 (by omega)")&&Fin.proof.includes("∃ j, 2≤j ∧ j<N ∧ u j≠9")&&Fin.proof.includes("⟨L-2,by omega,by omega,by omega⟩"),"Same symmetry provides the bounded non-nine witness.");
  C("minimal-exit",Fin.proof.includes("let j := Nat.find hExists")&&Fin.proof.includes("Nat.find_min' hExists ⟨hk,by omega,hNot⟩"),"Least index gives the entire earlier nine interval.");
  C("exclude-index-two",Fin.proof.includes("rw [hjTwo,hUTwo] at hNot"),"The existing U2nine prefix forces j≥3.");
  C("bounded-prefix-induction",Fin.proof.includes("induction k using Nat.strongRecOn with\n    | ind k ih =>")&&Fin.proof.includes("hInlets : ∀ k, 2≤k → k≤j → JointInlet a u N L k"),"One explicit new induction over the finite prefix.");
  C("induction-base",Fin.proof.includes("by_cases hTwo : k=2\n      · subst k\n        exact hInitial"),"Uses the established offset/three-row initial inlet.");
  C("induction-step",Fin.proof.includes("ih (k-1) (by omega) (by omega) (by omega)")&&Fin.proof.includes("hPrefix (k-1) (by omega) (by omega)")&&Fin.proof.includes("simpa only [hi] using hAdvance.1"),"Step stays strictly before the selected exit and inside the incoming width.");
  C("same-upper-window",Fin.proof.includes("rw [hMap j (by omega),hLow] at hBalance")&&Fin.proof.includes("rw [hLow] at hHigh"),"The identical preceding reflected bit appears in both equations.");
  C("two-upper-cases",Fin.proof.includes("scalar_offset_three_upper (u j)")&&Fin.proof.includes("scalar_offset_six_upper (u j)"),"Both matched bases retained; no phase discarded.");
  C("finite-profile-call",Fin.proof.includes("first_exit_profile u L j hu hT hR (by omega) hcU hcT hcR hIn.2 hUpper.1 hj.2.2"),"Complete exit-profile application.");
  C("prefix-results",Fin.proof.includes("exact ⟨hNine,hAdvance.2.1,hAdvance.2.2.1,hAdvance.2.2.2⟩"),"All U/T/R/Q earlier coefficients retained.");
  C("actual-growth-width",D.proof.includes("have hWidthGrow : L=N+1 := by simpa [nextWidth,hGrow] using hNL.symm"),"Physical incoming width is derived from the same growth.");
  C("actual-initial-ports",D.proof.includes("⟨⟨Or.inl hA1,hALow2⟩,hULow2,hTLow2,hRLow2,hBU,hBT,hBR⟩"),"Initial matched and triple ports all supplied.");
  C("actual-core-call",D.proof.includes("uniform_first_exit A u N L hA hu hT hR hWidthGrow hGrow hActualMap\n      hcU hcT hcR (by omega) hUFour hUTwo hInitial"),"Same canonical predecessor and child across all core operands.");
  C("global-exit-orientation",D.proof.includes("(hQMap j (by omega)).symm.trans hQN"),"Qj=Gj converted in the correct direction.");
  C("global-prefix-orientation",D.proof.includes("(hQMap k (by omega)).symm.trans hQ9"),"Every earlier Qk=Gk converted only inside the active width.");
  C("no-lower-mismatch-substitution",!source.includes("same_lower_nine_has_finite_matched_exit")&&!source.includes("LowerMismatch"),"The unrelated generic27 API is not applied.");
  C("manual-topics",L.topics.length===20&&L.topics.every(x=>x.status==="MANUAL_SOURCE_ASSESSMENT_PASS"),"Twenty completed mathematical/interface assessments.");
  C("history-before",H.before.body===role("draft_source").body&&sameId(H.before,role("draft_source")),"Complete original construction draft retained.");
  C("history-after",H.after.body===role("unexposed_source").body&&sameId(H.after,role("unexposed_source"))&&H.spans.length===2,"Exact two prepublication construction repairs retained.");
  C("history-unrun",H.source_comparison_entries===0&&H.lean===0&&H.native===0,"Draft repairs preceded every source/Lean invocation.");
  let stages=0,positions=0;
  for(const pair of V.pairs){
   let current=V.pool[pair.before].body;
   C("inverse-pair:"+pair.id,sameId(rid(V.pool[pair.before]),V.pool[pair.before])&&sameId(rid(V.pool[pair.after]),V.pool[pair.after]),"Whole before and after identities.");
   for(const st of pair.stages){
    stages++;const before=current;
    if(U.rawIdentity(U.utf8Encode(current,33554432)).computed_git_blob!==st.before)throw Error("stage-before identity");
    for(const s of st.spans){positions++;if(current.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("span remove mismatch");current=current.slice(0,s.position)+s.insert+current.slice(s.position+s.remove.length);}
    C("inverse-forward:"+pair.id+":"+st.ordinal,sameId(U.rawIdentity(U.utf8Encode(current,33554432)),V.pool[st.after]),"Full forward stage reproduces the stored body.");
    let back=current;for(const s of [...st.spans].reverse()){if(back.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("span insert mismatch");back=back.slice(0,s.position)+s.remove+back.slice(s.position+s.insert.length);}
    C("inverse-reverse:"+pair.id+":"+st.ordinal,back===before,"Full reverse stage restores the predecessor body.");
   }
   C("inverse-absence:"+pair.id,!pair.before_exists&&pair.after_exists&&V.pool[pair.before].body===""&&pair.inverse.restore_absence===true,"Original file absence retained.");
  }
  C("inverse-counts",V.pairs.length===2&&stages===6&&positions===7&&Object.keys(V.pool).length===7,"Exact2 pairs/6 stages/7 positions/7 complete bodies.");

  const Compatible=P(source,I.endpoint),B0=P(renamed,"audit_0"),B1=P(renamed,"audit_1");
  const PriorCompatible=P(role("unexposed_source").body,I.endpoint);
  C("compatible-old-public-type",Compatible.type===PriorCompatible.type&&Compatible.type===M.old_public_type,"Original first-exit public type remains byte-exact.");
  C("compatible-audit8",norm(B0.type)===norm(Compatible.type)&&norm(B0.proof)===norm(I.endpoint+" "+Compatible.args.join(" ")),"Old full8 audit type/application preserved.");
  C("compatible-audit17",eq(B1.args,M.original_public_arguments.concat(M.consequent_arguments))&&norm(B1.result)===norm(M.new_result),"Old full17 result remains exact.");
  C("compatible-audit-prefix",audit.startsWith(role("unexposed_audit").body.slice(0,role("unexposed_audit").body.indexOf("#print axioms"))),"Both original audit terms retained literally.");
  C("compatible-projection",Compatible.proof===M.public_projection&&Compatible.proof.includes("exact ⟨j,hProfile⟩"),"Old proof is a projection from the same stronger witness.");
  C("same-canonical-witness",D.result.includes("Canonical (orbit 196 (t-7)) a N")&&D.result.includes("L=N+1")&&D.result.includes("nextColumns (columnSum a N) N k=columnSum p L k"),"Same actual incoming witness, width and finite map exposed.");
  C("same-witness-construction",D.proof.includes("refine ⟨a,N,ha,hWidthGrow,hGrow,hActualMap,j,?_,hMatched⟩"),"The public witness is the one already used by the actual transport and private proof.");
  C("four-matched-ports",norm(M.matched_result).includes(norm("columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1)"))&&norm(M.matched_result).includes(norm("carry (columnSum a N) j=backCarry (columnSum a N) N (j-1)"))&&norm(M.matched_result).includes(norm("columnSum a N j=8+9*backCarry (columnSum a N) N j"))&&norm(M.matched_result).includes(norm("carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j")),"All four preceding/current matched equalities retained.");
  C("phase3-excluded",Fin.proof.includes("have hAtMost := hUpper.2 hPrevThree")&&Fin.proof.includes("have hPreviousSix : a (j-1)=6+9*backCarry a N (j-1)"),"The old upper13 and Uj14 select base6 without another induction.");
  const exitCall=X.call(Fin.proof,fq,"\n  refine");
  C("exit-offset14",exitCall.length===14&&eq(exitCall.slice(0,6),["a","N","j","6","8","(backCarry a N (j-1))"]),"Exact admitted matched-offset call with base6/c8.");
  C("exit-offset-inlets",exitCall.slice(6).map(norm).join("|")===["ha","⟨by omega,hj.2.1⟩","hGrow","hPreviousSix","hIn.1.2","rfl","((hMap j (by omega)).trans hU)","⟨by decide,by decide⟩"].map(norm).join("|"),"Same preceding bit, current low, actual Uj14 and exact room.");
  C("exit-matched-return",Fin.proof.includes("refine ⟨j,?_,hPreviousSix,hIn.1.2,hMatched.1,hMatched.2⟩"),"The exact c8 result is returned with the same j.");
  const PriorFin=P(role("unexposed_source").body,"uniform_first_exit");
  const block=s=>s.slice(s.indexOf("  have hInlets :"),s.indexOf("  have hIn : JointInlet"));
  C("one-unchanged-induction",source.split("induction k using Nat.strongRecOn").length-1===1&&block(Fin.proof)===block(PriorFin.proof),"One entire unchanged prefix induction; no second induction.");
  const Exposure=JSON.parse(role("matched_exposure_history").body),ExposureFirst=JSON.parse(role("matched_exposure_initial_history").body);
  C("exposure-whole-before",Exposure.before_source.body===role("unexposed_source").body&&Exposure.before_audit.body===role("unexposed_audit").body,"Complete prior selected source/audit preserved.");
  C("exposure-whole-after",Exposure.after_source.body===role("before_private_helper_source").body&&Exposure.after_audit.body===audit,"Complete stronger precursor source and unchanged audit preserved before the private-helper correction.");
  C("metadata-false-flag-retained",ExposureFirst.single_induction_retained===false&&Exposure.single_induction_retained===true&&Exposure.induction_occurrences===1&&Exposure.metadata_correction.selected_source_unchanged===true,"Initial construction-count false flag and exact correction retained; no source change.");
  C("uninvoked-preparation",I.qualification.prior_preparation.invocations===0&&I.qualification.prior_preparation.intent_status==="aborted before dispatch","Prior whole prepared checker/input were not executed.");

  const Private=JSON.parse(role("private_helper_history").body);
  C("private-helper-whole-before",Private.before_source.body===role("before_private_helper_source").body&&sameId(Private.before_source,role("before_private_helper_source")),"Complete stronger precursor preserved.");
  C("private-helper-whole-after",Private.after_source.body===source&&sameId(Private.after_source,role("source")),"Complete selected correction preserved.");
  C("private-helper-literal",P(source,"scalar_support_four").declaration===P(role("prefix_source").body,"scalar_support_four").declaration&&P(source,"scalar_support_four").declaration===Private.declaration,"The complete private donor declaration is locally available.");
  C("private-helper-only-insertion",Private.span.remove===""&&Private.span.insert===Private.declaration+"\n\n"&&Private.before_source.body.slice(0,Private.span.position)+Private.span.insert+Private.before_source.body.slice(Private.span.position)===source,"One exact insertion and no other source change.");
  C("private-helper-public-unchanged",Private.public_types_unchanged===true&&Private.all_public_proofs_unchanged===true&&Private.unchanged_audit.body===audit,"Both public types and proofs and complete audit unchanged.");
  C("private-helper-before-comparison",Private.source_comparison_entries===0&&Private.lean===0&&Private.native===0&&Private.prior_prepared_checker_invocations===0&&I.qualification.private_helper_correction.prior_checker_invocations===0,"The correction preceded the first source comparison; no gate replay.");
  C("source-status",I.qualification.native==="UNRUN"&&I.actions.lean===0&&I.actions.native===0&&I.actions.ancestor_replay===0&&I.actions.finite_enumeration===0,"Source-only with no inherited or native execution.");
  return{schema:"p196-root179-437-g1-nine-matched-first-exit-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",source:role("source").record,audit:role("audit").record,checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),lean_invocations:0,native_invocations:0,ancestor_replays:0,finite_enumerations:0};
 }catch(e){return{schema:"p196-root179-437-g1-nine-matched-first-exit-source-checks-v1",status:"ERROR_SOURCE_ONLY",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,error:String(e),lean_invocations:0,native_invocations:0,ancestor_replays:0,finite_enumerations:0};}
}
