function validate(s,parent,support,tuples,H){
  const checks=[], c=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
  const I=H.inspectLeanSource, si=I(s), pi=I(parent);
  const oldName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_phase12_fourth";
  const newName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_exclusion";
  const corName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_phase7_fourth_ne_fourteen";
  c("current-source-sha",H.sha256(s)==="57ddf54de857432648f1c8efb45749b1f72367ae3880e50b0c826fdfd8b335b3");
  c("current-source-10615-bytes",H.utf8(s).length===10615);
  c("three-complete-declarations",Object.keys(si.declarations).length===3);
  c("two-public-endpoint-audits",JSON.stringify(si.audits)===JSON.stringify([newName,corName]));
  c("exact-two-imports",JSON.stringify(si.imports)===JSON.stringify([
    "P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenPhaseTwelveFourth",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenLargeFourth"]));
  c("phase12-current-source",H.sha256(parent)==="b7f999b6af7b37fa04bce08df809ab8cd846c1f429fe453dd3b99648a7e57461");
  c("phase14-current-source",H.sha256(support["support/RootEightPhaseFourteenLargeFourth.lean"])==="f023b2f68e24a92726673041343038fa1b4e1e2877acef366e6101b6e6dbeff7");
  const oldHeader=pi.declarations[oldName].header.replace("returning_phase10_twelve_one_fourteen_phase12_fourth","returning_phase10_twelve_one_fourteen_exclusion").replace(/\s*:=\s*$/,"");
  c("literal-complete73-field-prefix",si.declarations[newName].header.startsWith(oldHeader));
  c("only-F14-exclusion-appended",si.declarations[newName].header.slice(oldHeader.length)===" ∧\n          F.headD 0≠14 :=");
  function tuple(text,offset,marker){const a=text.indexOf(marker,offset),b=text.indexOf("⟩",a);if(a<0||b<0)throw Error(marker);return text.slice(a+marker.length,b).replace(/\s/g,"").split(",");}
  const pRet=tuple(parent,parent.lastIndexOf("  exact ⟨"),"  exact ⟨");
  const mStart=s.indexOf("theorem returning_phase10_twelve_one_fourteen_exclusion");
  const cStart=s.indexOf("theorem returning_phase10_twelve_one_phase7_fourth_ne_fourteen");
  const got=tuple(s,mStart,"  obtain ⟨"),ret=tuple(s,mStart,"  exact ⟨"),corGot=tuple(s,cStart,"  obtain ⟨");
  c("parent73-actual-return-names",pRet.length===73);
  c("same73-original-obtain",JSON.stringify(got)===JSON.stringify(pRet));
  c("same73-prefix-returned",ret.length===74&&JSON.stringify(ret.slice(0,73))===JSON.stringify(pRet)&&ret[73]==="hnot");
  c("corollary-same74-witnesses",JSON.stringify(corGot)===JSON.stringify(ret));
  c("accepted-source-count",tuples.length===6);
  for(const t of tuples){
    const key="support/"+t.module.split(".").at(-1)+".lean", src=support[key];
    c("accepted-source:"+t.module,H.sha256(src)===t.source_sha256,t.object_sha256);
    c("accepted-imports:"+t.module,JSON.stringify(I(src).imports)===JSON.stringify(t.imports));
  }
  c("phase12-peer-adopted",H.sha256(support["adopted_reviews/phase12_fourth_cap_review.json"])==="13882484ac250cd624fd91c843c0cdad3fcb8854b9c31f28dd208b42401f9bf9");
  c("phase14-peer-adopted",H.sha256(support["adopted_reviews/phase14_large_fourth_root_review.json"])==="b454e51bba418e93120fbd81a287d30607edf9f0876f42b421062bcbca33c9ba");
  const trace=support["support/RootEightPhaseTenTwelveOneTwoFour.lean"];
  c("original-trace-fields",trace.includes("PhaseFifteenNineteenHeadTrace Q V B ∧\n    PhaseFifteenTwelveOneSecondTrace Q B ∧\n    PhaseFifteenHeadTwelveSecond Q V ∧\n    PhaseFifteenHeadTwoThirdTrace Q B ∧\n    (Q 13).headD 0=2 ∧ (Q 13).tail.headD 0=4"));
  const head=support["support/RootEightPhaseFourteenHeadTwoThird.lean"];
  c("actual-third8-row",head.includes("(x=8 ∧ c=0 ∧ r=16 ∧ q=1 ∧ b=15)"));
  const later=support["support/RootEightPhaseFifteenTwelveOneSecondPhysical.lean"];
  c("actual-B-carry-slot",later.includes("TwelveOneSourceSecondState (B.tail.headD 0)\n      (exitCarry B.tail.tail.reverse 1)"));
  c("same-B-later-projection",s.includes("have hs := hlater.2.2.2.1"));
  const headPhysical=support["support/RootEightPhaseFifteenHeadTwoThirdPhysical.lean"];
  const mapLines="have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by\n    simpa only [hrow14,hrow15] using hmap14";
  c("accepted-full-phase14-map-transport",headPhysical.includes(mapLines)&&s.includes(mapLines));
  c("bounded-B-from-same-trace",s.includes("rcases h16 with ⟨hB,_,hrow15,_⟩"));
  c("accepted-Q14-bound-transport",s.includes("change Accept (leftFrame (tableFrame 14) 0 8 16)\n    (Q 14++[8,8]) (Q 15++[16,16]) at h14"));
  c("actual-Q13-aligned-identity",s.includes("simpa only [hrow13] using hrow14"));
  c("same-Q13-prefix-exists",s.includes("∃ f H, Q 13=2::4::8::f::H ∧ 7≤f"));
  for(const bad of ["(0:Nat)=2","(0:Nat)=4","(0:Nat)=8","7≤(0:Nat)"])c("explicit-short-boundary:"+bad,s.includes("have hbad : "+bad));
  c("same-Q13-reverse-zero",s.includes("simpa only [hVword,List.tail_cons] using hVreverse"));
  c("exact-raw-transport-call",s.includes("PhaseFourteenLargeFourth.aligned_two_four_eight_large_fourth\n      (Q 13) (Q 14) B f H hU hB hVword hf hr hUform hmap"));
  c("same-B-two-outlets",s.includes("exact (by decide : (0:Nat)≠1) (hBzero.symm.trans hlarge.2)"));
  c("same-hold-no-new-witness",s.includes("Q h V B hold hs.2.2.2.2.2.1 (hfourth hF14) hs.2.2.2.2.2.2"));
  c("physical-Q7-tail3-transport",s.includes("simpa only [h7word,hUword,List.tail_cons] using hbad"));
  c("Accounting-scope",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  c("accepted-state-scopes",s.includes("open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond"));
  c("fixed-resource-limits",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000"));
  c("no-proof-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/#print axioms/g,"")));
  c("no-unknown-reduction-names",!/\bNat\.reduceEq\b|\bby_contra\b/.test(s));
  c("no-reduction-procedure-in-rw",!/\brw\s*\[[^\]]*Nat\.reduce/.test(s));
  return {status:checks.every(x=>x.pass)?"PASS_V8_TEXT_HASH_API":"FAIL",check_count:checks.length,checks,compiler_calls:0,proof_calls:0,intake_calls:0,accepted_replays:0,numerical_queries:0};
}