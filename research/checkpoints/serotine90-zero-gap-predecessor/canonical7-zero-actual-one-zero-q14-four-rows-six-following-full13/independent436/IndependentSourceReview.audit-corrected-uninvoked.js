function independentlyReviewActualFourRowsSix436(input,U){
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
  equal("input-schema",input.schema,"p196-actual13-four-rows-six-independent436-complete-input-v1");
  equal("task",input.ownership.task,"p196-r179-436-actual13-q14-four-rows-six-independent");
  equal("scope-event",input.ownership.scope_event,13864);
  equal("scope-fence",input.ownership.fence,1);
  const I=wrap("author-input",input.documents.author_input);
  const AI=wrap("author-index",input.documents.author_index),AR=wrap("author-review",input.documents.author_review);
  const H=wrap("author-history",input.documents.author_history),L=wrap("late-closures",input.documents.late_closures);
  const HC=wrap("author-checker-correction",input.documents.author_checker_correction);
  const FI=wrap("author-focused-input",input.documents.author_focused_input);
  const MAN=wrap("manual-receipt",input.documents.manual_receipt);
  equal("selected-source-pin",I.roles.source,"b585a3b66c3eff8e0a1bdaa6cd37b9273363ece7");
  equal("selected-audit-pin",I.roles.audit,"6e95936e6124609714012b4f7b4730ae3022ae37");
  equal("whole-direct-body-count",Object.keys(I.pool).length,42);
  for(const [pin,w] of Object.entries(I.pool)){
   req("body:"+pin,typeof w.body==="string"&&recordSame(rid(w.body),w.record)&&w.record.computed_git_blob===pin);
  }
  for(const [role,pin] of Object.entries(I.roles))req("role:"+role,!!I.pool[pin]);
  const B=r=>I.pool[I.roles[r]].body,Rec=r=>I.pool[I.roles[r]].record;
  equal("parser-pin",I.roles.declaration_parser,"ffe634677926ac12ccb77c1fbb295388affd187e");
  equal("raw-parser-pin",I.roles.raw_parser,"b0fd4806d162a471dda75f282e739c6cc24b5cb8");
  equal("lexical-pin",I.roles.lexical,"251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
  equal("utility-pin",I.roles.utility,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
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
  phase="literal-caller-and-parent";
  equal("public-endpoint",S.name,"actual_high_seventeen_zero_a9_v_nine_exceptional_one_zero_t_seventeen_q_fourteen_four_rows_six_following");
  equal("named-original-seven",S.args,["t","W","f","ht","hf","hRoom","hPrefix"]);
  equal("original-named-header",S.header,P.header);
  equal("original13-and-SAME-let-prefix",sp.prefix,pp.prefix);
  equal("top-pair-count",top.length,2);
  eqn("whole-parent-first-conjunct",top[0],pp.body);
  equal("new-five-returned-conditions",newBranch.slice(0,-1).map(ns),["s 14=1","s 15=0","d 17=17","r 17=8","q 18=14"]);
  equal("new-result-pair",newResult.length,2);
  equal("S6-returned-inlet",ns(sixArrow[0]),"s 21=6");
  equal("S6-actual-result-triple",sixActual.length,3);
  equal("imports",B("source").split("\n").filter(x=>/^import /.test(x)),[
   "import P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenNoFourteen",
   "import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenRNotNine",
   "import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing"]);
  equal("one-public-theorem",named("source").length,1);
  req("no-new-axiom-or-admission-token",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(B("source"))));
  req("no-wide-public-solver",!/\b(omega|simp_all|aesop)\b/.test(clean(S.proof)));
  const helpers=["scalar_actual_zero_room","scalar_guard_sixteen","scalar_guard_low_one","scalar_actual_guard_thirteen","scalar_actual_guards_fourteen_fifteen","scalar_nine_ten_eleven_low","scalar_actual_guard_seventeen","scalar_actual_guard_twenty_one"];
  equal("private-inventory",[...B("source").matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),helpers.concat("scalar_actual_guard_twenty_two"));
  for(const name of helpers){
   const current=raw(B("source"),name).declaration,old=raw(B("parent_source"),name).declaration;
   equal("literal-helper:"+name,current,old);
   const ledger=M.copied_helpers.find(x=>x.name===name);
   req("helper-donor:"+name,!!ledger&&recordSame(ledger.donor,Rec("parent_source")));
   equal("helper-ledger:"+name,current,ledger.body.trim());
  }
  const helper=raw(B("source"),"scalar_actual_guard_twenty_two");
  equal("new-helper-arguments",helper.args,["W","hRoom"]);
  eqn("new-helper-header",helper.header,"(W : Nat) (hRoom : 18<W)");
  eqn("new-helper-type",helper.result,"22<W+4 ∧ W+4-1-22=W+4-23");
  eqn("new-helper-proof-excludes-doc-comment",clean(helper.proof),"by omega");
  const frame=s=>s.slice(0,s.indexOf("  have hWholeActual :="));
  equal("literal-complete-frame",frame(S.proof),frame(P.proof));
  equal("frame-map-body",frame(S.proof),M.copied_frame.body);
  req("frame-map-record",recordSame(rid(M.copied_frame.body),M.copied_frame.record)&&recordSame(M.copied_frame.donor,Rec("parent_source")));
  const parentFQ="P196.Direct196Nongrowth.HighSeventeenZeroActualA9VNineExceptionalOneZeroTSeventeenQFourteenNoFourteen."+P.name;
  equal("parent15-ordered-arguments",X.call(S.proof,parentFQ,"  refine ⟨hWholeActual"),["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"]);
  phase="two-raw63-interfaces";
  const expectedNames=["f","a","e","d","L","i","hf","ha","he","hi","hRoom","hFG","hAG","hEG","hFA","hAE","hED","hFPrev","hAPrev","hEPrev","hFLow","hALow","hELow","hFi","hDi","hSmall","hZero","u","r","q","s","hd","hu","hr","hq","hDNG","hUNG","hRNG","hQG","hDU","hUR","hRQ","hQS","hQPrev","hFutureLow","hFutureBack","hResidue","v","hs","hv","hSNG","hSV","hSPrev","hExtraLow","hGuardPrev","hNextResidue","hVNine","hFollowingGuard","hSuccessorGuard","hQExceptional","hNextGuard","hSHOne","hSKZero"];
  const expectedOperands=X.atoms("ff a e d W 10 hAdm hA hE (by decide) hOriginalRoom hFG hAG hEG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hF9 hA9 hE9 hFLow10 hALow10 hELow10 hF10 hD10 hD11Small hF11 u r q s hD hU hR hQ hDNG hUNG hRNG hQG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hQ10 ⟨hDLow11,hULow11,hRLow11,hQLow11⟩ ⟨hUBack11,hRBack11⟩ hResidue11 v hS hV hSNG (fun _ _ => rfl) hS10 ⟨hSLow11,hSLow10,hVLow10⟩ hPreviousGuard hNextResidue hVNine hFollowingGuard hGuardH hQExceptional hGuardI hSHOne hSKZero");
  equal("both-raw63-headers",RR.header,RS.header);
  equal("raw-r-original63-names",RR.args,expectedNames);equal("raw-six-original63-names",RS.args,expectedNames);
  equal("independent-operand-count",expectedOperands.length,63);
  const call0=X.call(S.proof,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenRNotNine."+RR.name,"  have hSix :=");
  const call1=X.call(S.proof,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing."+RS.name,"  intro hDT hRT hQX");
  equal("raw-r-call-count",call0.length,63);equal("raw-six-call-count",call1.length,63);
  for(let j=0;j<63;j++){
   eqn("R63:"+String(j+1)+":"+expectedNames[j],call0[j],expectedOperands[j]);
   eqn("S63:"+String(j+1)+":"+expectedNames[j],call1[j],expectedOperands[j]);
  }
  equal("two-call-map-count",M.raw_calls.length,2);
  for(let j=0;j<2;j++){
   const z=M.raw_calls[j],r=j?"raw_six_source":"raw_r_source";
   req("raw-map-pin:"+j,recordSame(z.source,Rec(r)));
   equal("raw-map-operands:"+j,z.operands.map(x=>norm(x.term)),expectedOperands.map(norm));
   equal("raw-map-arity:"+j,z.arity,63);
  }
  equal("R-returned-six-count",rBranch.length-1,6);equal("S-returned-seven-count",sBranch.length-1,7);
  for(let j=0;j<6;j++)eqn("same-returned-premise:"+j,rawActual(rBranch[j]),rawActual(sBranch[j]));
  equal("R-map-inlet-order",M.raw_calls[0].returned_inlets,["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK"]);
  equal("S-map-inlet-order",M.raw_calls[1].returned_inlets,["hDT","hRT","hGuardT","hQX","hGuardZ","hGuardK","hKSix"]);
  req("R-returned-call",norm(S.proof).includes("hRNotNine.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
  req("S-returned-call",norm(S.proof).includes("hSix.2 hDT hRT hGuardT hQX hGuardZ hGuardK hKSix"));
  phase="parent-projections-and-guard22";
  const d1p=payload(D1.result),thirdp=payload(Third.result),secondp=payload(Second.result);
  eqn("parent.1-is-D1",clauses(pp.body)[0],d1p.body);
  eqn("D1.1-is-third",clauses(d1p.body)[0],thirdp.body);
  eqn("third.1-is-second",clauses(thirdp.body)[0],secondp.body);
  const secondCond=arrows(clauses(secondp.body)[1]),thirdCond=arrows(clauses(thirdp.body)[1]);
  const selectedConditions=["s 14=1","s 15=0","d 17=17","r 17=8","q 18=14"];
  equal("second-conditional-witnesses",secondCond.slice(0,-1).map(ns),selectedConditions);
  equal("third-conditional-witnesses",thirdCond.slice(0,-1).map(ns),selectedConditions);
  const secondGroups=clauses(secondCond.at(-1)),thirdGroups=clauses(thirdCond.at(-1));
  const guard=n=>"_root_.Direct196Nongrowth.DoubleLowGuard (s "+n+") (carry s "+n+"+backCarry s (N+1) "+(n+1)+") (carry v "+n+"+backCarry v (N+1) "+(n+1)+")";
  eqn("second.1-guard20",secondGroups[0],guard(20));
  eqn("third.1-guard21",thirdGroups[0],guard(21));
  eqn("second.2.1-room20",clauses(secondGroups[1])[0],"20<W");
  for(const fragment of [
   "have hD1Actual := hWholeActual.1",
   "have hSecond := hD1Actual.1.1.2 hSHOne hSKZero hDT hRT hQX",
   "have hThird := hD1Actual.1.2 hSHOne hSKZero hDT hRT hQX",
   "have hRoom20 : 20<W := hSecond.2.1",
   "rcases scalar_actual_guard_twenty_one W hRoom20 with ⟨hRoom18,_hGuardRoom21,_hMirror21⟩",
   "rcases scalar_actual_guard_twenty_two W hRoom18 with ⟨hGuardRoom22,hMirror22⟩",
   "have hGuardM := hGuards 22 hGuardRoom22","rw [hMirror22] at hGuardM",
   "change "+guard(22)+" at hGuardM"
  ])req("projection-or-guard:"+fragment.slice(0,75),norm(S.proof).includes(norm(fragment)));
  const guardDecl=dec(B("actual_guard_source"),"actual_seven_step_guards_public");
  equal("guard-exporter-ordered-arguments",guardDecl.args,["t","W","f","v","ht","hf","hSame","hvZero","hvOneZero","hvTwoZero","hPal"]);
  req("guard-exporter-domain",norm(guardDecl.result).includes("∀ i, i<W+4 →"));
  req("guard-exporter-current-and-mirror",norm(guardDecl.result).includes("(carry v i+carry v (W+4-1-i))"));
  req("guard-exporter-next-row",norm(guardDecl.result).includes("(carry (nextColumns v (W+4)) i+ carry (nextColumns v (W+4)) (W+4-1-i))")||norm(guardDecl.result).includes("(carry (nextColumns v (W+4)) i+carry (nextColumns v (W+4)) (W+4-1-i))"));
  req("same-guard-exporter-instance",norm(S.proof).includes("actual_seven_step_guards_public t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
  req("backCarry-definition",norm(B("foundation")).includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
  eqn("actual-guard22-result",sixActual[0],guard(22));
  eqn("metadata-guard22",M.guard22.body,guard(22));equal("metadata-guard22-domain",M.guard22.domain,"22<W+4");
  equal("metadata-guard22-room-inlet",M.guard22.domain_input,"18<W");
  equal("metadata-mirror",M.guard22.mirror,"W+4-1-22=W+4-23");
  phase="full-raw-results-and-selected-phase";
  eqn("whole-R-consequence",newResult[0],rawActual(rBranch.at(-1)));
  eqn("whole-S6-profile",sixActual[1],rawActual(sBranch.at(-1)));
  const sg=clauses(sBranch.at(-1)),ag=clauses(sixActual[1]);
  equal("S6-fourteen-groups",sg.length,14);equal("actual-fourteen-groups",ag.length,14);
  for(let j=0;j<14;j++)eqn("S6-group:"+j,ag[j],rawActual(sg[j]));
  const actualR=clauses(newResult[0]),rNested=clauses(actualR[1]),rows=X.split(rNested[0],"∨");
  equal("four-row-count",rows.length,4);
  ["d 21=0 ∧ u 21=2 ∧ r 21=4 ∧ q 21=9 ∧ s 21=6","d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=11 ∧ s 21=9","d 21=0 ∧ u 21=2 ∧ r 21=5 ∧ q 21=12 ∧ s 21=10","d 21=1 ∧ u 21=3 ∧ r 21=6 ∧ q 21=13 ∧ s 21=11"].forEach((r,j)=>eqn("row21:"+j,rows[j],r));
  eqn("R-not-nine",actualR[0],"r 21≠9");
  eqn("S6-boundary",ag[0],"22≤W");
  const phases=X.split(ag[10],"∨"),zero=clauses(phases[0]),one=clauses(phases[1]);
  equal("S6-two-phases",phases.length,2);
  eqn("zero-phase-nextS",zero[1],"backCarry s (N+1) 23=0");
  eqn("zero-phase-V18",zero[2],"v 22=18");
  eqn("one-phase-V9",one[2],"v 22=9");
  eqn("guardS-iff",ag[11],"("+guard(22)+") ↔ backCarry s (N+1) 23=1");
  eqn("guardV-iff",ag[12],"("+guard(22)+") ↔ v 22=9");
  const selected=clauses(sixActual[2]);
  equal("selected-phase-six-conjuncts",selected.length,6);
  const selectedExpected=["v 22=9","backCarry s (N+1) 22=1","backCarry s (N+1) 23=1","backCarry v (N+1) 22=0","backCarry v (N+1) 23=0","v 21=14"];
  selectedExpected.forEach((z,j)=>eqn("selected-phase:"+j,selected[j],z));
  const phaseIndices=[2,0,1,3,4,5];
  for(let j=0;j<6;j++)eqn("one-phase-projection:"+j,one[phaseIndices[j]],selected[j]);
  for(const frag of ["have hRetained := hSixProfile","hGuardVIff.mp hGuardM","hGuardIff.mp hGuardM","Nat.noConfusion (hZero.2.1.symm.trans hSNext)","⟨hVNine22,hOne.1,hOne.2.1,hOne.2.2.2.1, hOne.2.2.2.2.1,hOne.2.2.2.2.2⟩","exact ⟨hGuardM,hRetained,hSelected⟩"])
   req("phase-proof:"+frag.slice(0,60),norm(S.proof).includes(norm(frag)));
  eqn("free-E23-bound",clauses(ag[7])[0],"backCarry e (W+2) 23≤1");
  req("no-new-strict22-room",!/\b22\s*<\s*W\b/.test(top[1]));
  req("no-following-guard23",!norm(top[1]).includes("DoubleLowGuard (s 23)"));
  req("no-F-column22",!/\bff\s+22\b/.test(top[1]));
  equal("seven-raw-balances",clauses(ag[13]).length,7);
  phase="full-imported-audit";
  const audit=B("audit"),am=[...audit.matchAll(/^example\b/gm)],fq=I.module+"."+S.name;
  equal("audit-import",audit.split("\n").filter(x=>/^import /.test(x)),["import "+I.module]);
  equal("nine-full-examples",am.length,9);
  equal("one-qualified-axiom-query",audit.split("\n").filter(x=>/^#print axioms /.test(x)),["#print axioms "+fq]);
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
 return{schema:"p196-actual13-four-rows-six-independent436-source-comparison-v1",status:error?"ERROR":failed.length?"FAIL":"PASS",
  phase,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,failed_names:failed.map(x=>x.name),checks,error,derived,
  invocation_kind:"ONE_NEW_SOURCE_INTERFACE_COMPARISON_ONLY",author_or_ancestor_gate_invocations:0,native_invocations:0,finite_search:0,actual_or_decoder_invocations:0,provider_originals:0,ref_mutations:0};
}
