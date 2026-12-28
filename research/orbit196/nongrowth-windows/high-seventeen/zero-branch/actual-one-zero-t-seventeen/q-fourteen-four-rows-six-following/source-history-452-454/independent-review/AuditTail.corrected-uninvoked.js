function completeActualFourRowsSixAuditTail436(focused,U){
 const checks=[];let phase="input-custody",error=null;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const req=(name,pass,detail)=>{const x={name,pass:!!pass};if(!pass&&detail!==undefined)x.detail=detail;checks.push(x);};
 const rid=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const recordSame=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const wrap=(name,w)=>{req("whole:"+name,!!w&&typeof w.body==="string"&&recordSame(rid(w.body),w.record));return JSON.parse(w.body);};
 const brief=x=>typeof x==="string"?x.slice(0,280):x;
 const equal=(name,a,b)=>req(name,same(a,b),{actual:brief(a),expected:brief(b)});
 let derived={};
 try{
  phase="audit-tail-custody";
  req("audit-completion:whole-original-input",recordSame(rid(focused.original_input.body),focused.original_input.record)&&focused.original_input.record.computed_git_blob==="8127195684ca3d1a09b9120a039941da25e69cd3");
  req("audit-completion:whole-first-error",recordSame(rid(focused.first_result.body),focused.first_result.record)&&focused.first_result.record.computed_git_blob==="29e7beda7359d01e08d4148059cc2a6bc873616a");
  req("audit-completion:whole-first-tail-error",recordSame(rid(focused.previous_tail.body),focused.previous_tail.record)&&focused.previous_tail.record.computed_git_blob==="331ac613186ab1e20ce98782ff1d353a7423309d");
  const first=JSON.parse(focused.first_result.body),previous=JSON.parse(focused.previous_tail.body);
  req("audit-completion:retain387-original-passes",first.status==="ERROR"&&first.check_count===284&&first.passed===284&&previous.status==="ERROR"&&previous.check_count===109&&previous.passed===109&&previous.checks.filter(x=>!x.name.startsWith("completion:")).length===103&&previous.checks.at(-1).name==="one-qualified-axiom-query");
  req("audit-completion:corrected-whole-still-uninvoked",recordSame(rid(focused.corrected_checker.body),focused.corrected_checker.record)&&focused.corrected_checker.record.computed_git_blob==="5792d9c65193f41cce5b19248a352197cb1fd2ad"&&focused.corrected_whole_invocations===0);
  req("audit-completion:exact-two-span-parser-delta",recordSame(rid(focused.correction.body),focused.correction.record)&&focused.correction.record.computed_git_blob==="bbb568a89d08f3803f4cd11176cb678cd5155d24");
  const input=JSON.parse(focused.original_input.body);
  const I=JSON.parse(input.documents.author_input.body),AI=JSON.parse(input.documents.author_index.body),AR=JSON.parse(input.documents.author_review.body);
  const H=JSON.parse(input.documents.author_history.body),L=JSON.parse(input.documents.late_closures.body),HC=JSON.parse(input.documents.author_checker_correction.body),FI=JSON.parse(input.documents.author_focused_input.body),MAN=JSON.parse(input.documents.manual_receipt.body);
  const B=r=>I.pool[I.roles[r]].body,Rec=r=>I.pool[I.roles[r]].record;
  const dec=Function(B("declaration_parser")+";return declaration;")();
  const raw=Function(B("raw_parser")+";return parseDH16Declaration;")();
  const X=Function(B("lexical")+";return q14ThreeLexical437;")()();
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const norm=s=>X.norm(s),ns=s=>norm(X.strip(s));
  const eqn=(name,a,b)=>equal(name,ns(a),ns(b));
  const named=(r)=>[...B(r).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
  const D=r=>dec(B(r),named(r).at(-1));
  const S=D("source"),P=D("parent_source"),D1=D("actual_d1_source"),Second=D("actual_second_source"),Third=D("actual_third_source");
  const RR=raw(B("raw_r_source"),named("raw_r_source").at(-1)),RS=raw(B("raw_six_source"),named("raw_six_source").at(-1));
  const M=JSON.parse(B("operand_map"));
  const payload=s=>{const marker="v 11=9 → q 14=9 →",at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+marker.length)>=0)throw Error("Actual payload boundary is not unique");return{prefix:s.slice(0,at+marker.length),body:s.slice(at+marker.length).trim()};};
  const clauses=s=>X.split(s,"∧"),arrows=s=>X.split(s,"→");
  const sp=payload(S.result),pp=payload(P.result),top=clauses(sp.body),newBranch=arrows(top[1]),newResult=clauses(newBranch.at(-1)),sixArrow=arrows(newResult[1]),sixActual=clauses(sixArrow.at(-1));
  const rawActual=s=>s.replace(/\(i\+(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\+(\d+)/g,(_,n)=>String(10+Number(n))).replace(/\(L\+3\)/g,"N").replace(/\(L\+4\)/g,"(N+1)").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10").replace(/\bf\b/g,"ff");
  const rBranch=arrows(clauses(RR.result)[1]),sBranch=arrows(clauses(RS.result)[1]);

  const expectedNames=["f","a","e","d","L","i","hf","ha","he","hi","hRoom","hFG","hAG","hEG","hFA","hAE","hED","hFPrev","hAPrev","hEPrev","hFLow","hALow","hELow","hFi","hDi","hSmall","hZero","u","r","q","s","hd","hu","hr","hq","hDNG","hUNG","hRNG","hQG","hDU","hUR","hRQ","hQS","hQPrev","hFutureLow","hFutureBack","hResidue","v","hs","hv","hSNG","hSV","hSPrev","hExtraLow","hGuardPrev","hNextResidue","hVNine","hFollowingGuard","hSuccessorGuard","hQExceptional","hNextGuard","hSHOne","hSKZero"];
  const expectedOperands=X.atoms("ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small hF11 u r q s hD hU hR hQ hDNG hUNG hRNG hQG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hQ10 ⟨hDLow11,hULow11,hRLow11,hQLow11⟩ ⟨hUBack11,hRBack11⟩ hResidue11 v hS hV hSNG (fun _ _ => rfl) hS10 ⟨hSLow11,hSLow10,hVLow10⟩ hPreviousGuard hNextResidue hVNine hFollowingGuard hGuardH hQExceptional hGuardI hSHOne hSKZero");
  const call0=X.call(S.proof,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenRNotNine."+RR.name,"  have hSix :=");
  const call1=X.call(S.proof,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing."+RS.name,"  intro hDT hRT hQX");
  const selectedConditions=["s 14=1","s 15=0","d 17=17","r 17=8","q 18=14"];
  const ag=clauses(sixActual[1]),selected=clauses(sixActual[2]),actualR=clauses(newResult[0]),rNested=clauses(actualR[1]),rows=X.split(rNested[0],"∨");
  phase="full-imported-audit";
  const audit=B("audit"),am=[...audit.matchAll(/^example\b/gm)],fq=I.module+"."+S.name;
  const originalNames=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
  const added=["hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT","hQX","hKSix"];
  for(let j=0;j<am.length;j++){
   let end=j+1<am.length?am[j+1].index:audit.indexOf("#print",am[j].index);if(end<0)end=audit.length;
   const b=audit.slice(am[j].index,end).replace(/^example/,"theorem peer_audit_"+j),ad=dec(b,"peer_audit_"+j),ap=payload(ad.result);
   equal("audit-header:"+String(13+j),ad.header,S.header);equal("audit-prefix:"+String(13+j),ap.prefix,sp.prefix);
   if(j<3)eqn("audit-result:"+String(13+j),ad.result,S.result);
   else if(j<8)eqn("audit-result:"+String(13+j),ap.body,top[1]);
   else{
    const aa=arrows(ap.body);equal("audit21-returned-inlets",aa.slice(0,-1).map(ns),selectedConditions.concat("s 21=6"));
    eqn("audit21-full-three-groups",aa.at(-1),sixArrow.at(-1));
   }
   let expected="by intro hPal hF7 hF8 hF9 hF10 hF11 ";
   if(j>0)expected+="dsimp only intro "+added.slice(0,j).join(" ")+" ";
   if(j<3)expected+="exact "+fq+" "+originalNames.concat(added.slice(0,j)).join(" ");
   else{
    expected+="have hActual := "+fq+" "+originalNames.concat(added.slice(0,2)).join(" ")+" ";
    expected+=j<8?"exact hActual.2 "+added.slice(2,j).join(" "):"exact (hActual.2 hSHOne hSKZero hDT hRT hQX).2 hKSix";
   }
   eqn("audit-proof:"+String(13+j),"by "+clean(ad.proof),expected);
  }
  req("audit-no-admission-shortcut",!/\b(sorry|admit|native_decide|axiom)\b/.test(clean(audit).replace(/^#print axioms.*$/gm,"")));
  equal("metadata-audit-arities",M.audit_arities,[13,14,15,16,17,18,19,20,21]);
  phase="complete-inverses";
  function verifyInverse(label,V,expectedPairs,expectedStages,expectedPositions,expectedBodies){
   equal(label+":pair-count",V.pairs.length,expectedPairs);
   equal(label+":pool-count",Object.keys(V.pool).length,expectedBodies);
   for(const [pin,w]of Object.entries(V.pool))req(label+":body:"+pin,recordSame(rid(w.body),w.record)&&w.record.computed_git_blob===pin);
   let stages=0,positions=0;
   for(const pair of V.pairs){
    let current=V.pool[pair.before].body;
    for(const st of pair.stages){
     stages++;equal(label+":"+pair.id+":stage-before",current,V.pool[st.before].body);
     let after=current;
     for(const span of st.spans.slice().sort((a,b)=>b.position-a.position)){
      positions++;equal(label+":"+pair.id+":removed:"+span.position,after.slice(span.position,span.position+span.remove.length),span.remove);
      after=after.slice(0,span.position)+span.insert+after.slice(span.position+span.remove.length);
     }
     equal(label+":"+pair.id+":stage-after",after,V.pool[st.after].body);
     let reverse=after;
     for(const span of st.spans.slice().sort((a,b)=>b.position-a.position)){
      equal(label+":"+pair.id+":inverse-insert:"+span.position,reverse.slice(span.position,span.position+span.insert.length),span.insert);
      reverse=reverse.slice(0,span.position)+span.remove+reverse.slice(span.position+span.insert.length);
     }
     equal(label+":"+pair.id+":inverse-before",reverse,current);
     current=after;
    }
    equal(label+":"+pair.id+":final",current,V.pool[pair.after].body);
   }
   equal(label+":stage-count",stages,expectedStages);equal(label+":position-count",positions,expectedPositions);
  }
  const C=JSON.parse(B("creation_inverse")),DN=JSON.parse(B("donor_inverse"));
  verifyInverse("creation",C,2,2,2,3);verifyInverse("donor",DN,2,2,2,4);
  equal("creation-selected",C.pairs.map(x=>x.after),[I.roles.source,I.roles.audit]);
  equal("donor-preimages",DN.pairs.map(x=>x.before),[I.roles.parent_source,I.roles.parent_audit]);
  equal("donor-selected",DN.pairs.map(x=>x.after),[I.roles.source,I.roles.audit]);
  equal("creation-empty-preimages",C.pairs.map(x=>x.before),["e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"]);
  phase="author-history-and-late-closures";
  equal("author-first-status",H.first.status,"FAIL_SOURCE_ONLY");equal("author-first-counts",[H.first.total,H.first.passed,H.first.failed],[770,769,1]);
  equal("author-first-failed-name",H.first.failed_names,["mirror-helper-omega"]);
  equal("author-focused-counts",[H.focused.observations,H.focused.passed,H.focused.failed],[3,3,0]);
  equal("author-corrected-main-uninvoked",H.corrected_main.invocations,0);
  equal("author-effective-passes",H.effective.passed,770);
  equal("author-not-first-full-pass",H.effective.first_full_pass_claim,false);
  const HCfirst=wrap("author-first-result",H.first_checks),HCfocus=wrap("author-focused-result",H.focused_checks);
  wrap("author-first-intent",H.first_intent);wrap("author-focused-intent",H.focused_intent);
  equal("focused-closes-exact-predicate",HCfocus.closes_original_observation,"mirror-helper-omega");
  verifyInverse("author-checker-only-delta",HC,1,1,1,2);
  equal("author-delta-only-one-predicate",HC.pairs[0].stages[0].spans[0].remove,'req("mirror-helper-omega",mirror.proof==="omega");');
  req("author-focused-source-unchanged",recordSame(FI.source.record,Rec("source"))||recordSame(FI.source,Rec("source")));
  req("author-focused-audit-unchanged",recordSame(FI.audit.record,Rec("audit"))||recordSame(FI.audit,Rec("audit")));
  equal("author-review-status",AR.status,"PASS_EFFECTIVE770_SOURCE_ONLY_AFTER_FOCUSED3");
  equal("author-index-qualified-total",AI.source_comparison.effective_original_passed,770);
  equal("author-index-corrected-main0",AI.source_comparison.corrected_main_invocations,0);
  const LF=L.files.map((w,j)=>wrap("late-file:"+j,w));
  equal("late-file-count",LF.length,4);
  req("late-actual-index-selected",recordSame(LF[0].selected.source,Rec("parent_source"))&&recordSame(LF[0].selected.audit,Rec("parent_audit")));
  req("late-actual-review-selected",recordSame(LF[1].selected.source,Rec("parent_source"))&&recordSame(LF[1].selected.audit,Rec("parent_audit")));
  req("late-S6-index-selected",recordSame(LF[2].selected.source,Rec("raw_six_source"))&&recordSame(LF[2].selected.audit,Rec("raw_six_audit")));
  req("late-S6-review-selected",recordSame(LF[3].selected.source,Rec("raw_six_source"))&&recordSame(LF[3].selected.audit,Rec("raw_six_audit")));
  equal("late-parent505",L.actual_peer.comparison.effective_original_observations,505);
  equal("late-parent-qualified-first",L.actual_peer.comparison.first_full_pass_claim,false);
  equal("late-S6-454",L.raw_six_peer.comparison.effective_observations,454);
  equal("late-S6-original-error",L.raw_six_peer.comparison.first.status,"ERROR");
  equal("late-S6-returned-prefix",L.raw_six_peer.comparison.first.returned,166);
  equal("late-S6-focused291",L.raw_six_peer.comparison.focused.passed,291);
  equal("late-S6-corrected-whole0",L.raw_six_peer.comparison.corrected_whole_invocations,0);
  req("freeze-pending-label-retained",B("source").includes("Raw S6 and the latest actual parent have pending independent source reviews"));
  equal("selected-source-no-change",H.source_corrections,0);equal("selected-audit-no-change",H.audit_corrections,0);
  equal("manual-topics",MAN.topics.length,18);
  req("manual-discloses-adjacent-authorship",MAN.independence_disclosure.some(x=>x.includes("authored the adjacent actualNoFourteen")));
  req("manual-source-only",MAN.limitations.source_only===true&&MAN.limitations.lean_or_native_invocations===0&&MAN.limitations.author_or_ancestor_gate_invocations===0);
  derived={selected:{source:Rec("source"),audit:Rec("audit")},original_named_args:S.args,original13_prefix:sp.prefix,
   retained_parent:Rec("parent_source"),raw_calls:[{record:Rec("raw_r_source"),args:call0},{record:Rec("raw_six_source"),args:call1}],
   returned_conditions:newBranch.slice(0,-1),four_rows:rows.map(ns),six_groups:ag,selected_phase:selected.map(ns),audit_arities:[13,14,15,16,17,18,19,20,21],manual_topics:18,
   source_only:true,native_result:null,observed_axioms:null};
  phase="complete";
 }catch(e){error={name:e.name||"Error",message:String(e.message||e),stack:e.stack||null};}
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-actual13-four-rows-six-independent436-audit-tail-v1",status:error?"ERROR":failed.length?"FAIL":"PASS",
  phase,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,failed_names:failed.map(x=>x.name),checks,error,derived,
  invocation_kind:"BOUNDED_AUDIT_INVERSE_HISTORY_TAIL_AFTER_TWO_PRESERVED_ERRORS",author_or_ancestor_gate_invocations:0,native_invocations:0,finite_search:0,actual_or_decoder_invocations:0,provider_originals:0,ref_mutations:0};
}
