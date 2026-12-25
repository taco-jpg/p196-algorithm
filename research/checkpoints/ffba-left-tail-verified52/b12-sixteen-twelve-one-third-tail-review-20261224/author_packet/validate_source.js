function validateThirdOnePacket(P,H) {
  const C=[]; const ck=(name,ok,detail=null)=>C.push({name,pass:!!ok,...(detail===null?{}:{detail})});
  const main="RootEightThirteenTwelveSixteenTwelveOneThird.lean",s=P[main];
  const D=JSON.parse(P["dependency_bindings.json"]),I=JSON.parse(P["complete_headers.json"]),core=JSON.parse(P["evidence/accepted514_core.json"]);
  const ins=H.inspectLeanSource(s),n=x=>x.replace(/\s+/g,"");
  ck("source exact frozen SHA",H.sha256(s)==="7412fd1c0c4a1e0cef8b925ee54543d15b4898b37c0e11fa1bbdc2b37df80bc3");
  ck("source exact UTF8 bytes",H.utf8(s).length===27930);
  ck("one direct source-only import",ins.imports.length===1&&ins.imports[0]==="P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneLater");
  ck("three endpoint audits",JSON.stringify(ins.audits)===JSON.stringify(I.audits)&&ins.audits.length===3);
  ck("six complete theorem headers",Object.keys(ins.declarations).length===6);
  for(const [k,v] of Object.entries(ins.declarations))ck("header exact "+k,v.header===I.all_headers[k]);
  ck("Accounting namespace explicitly open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  ck("fixed resource options",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000"));
  ck("no proof shortcut or executable tactic",!/\b(sorry|admit|unsafe|native_decide|run_tac|evalTactic|set_option\s+debug)\b/.test(s));
  ck("accepted metadata exact514",core.pairs.length===514&&H.sha256(P["evidence/accepted514_core.json"])===D.accepted_api_boundary.sha256);
  for(const a of D.source_snapshots){
    const t=P[a.path];
    ck("snapshot SHA "+a.module,H.sha256(t)===a.source_sha256);
    ck("snapshot UTF8 "+a.module,H.utf8(t).length===a.utf8_bytes);
    if(a.accepted_tuple){
      const q=core.pairs.find(x=>x.module===a.module);
      ck("accepted full tuple "+a.module,JSON.stringify(q)===JSON.stringify(a.accepted_tuple)&&q.source_sha256===a.source_sha256);
    }
  }
  ck("15 exact accepted API snapshots",D.exact_accepted_api_tuples.length===15);
  ck("Later exact review adopted",H.sha256(P["adopted_reviews/twelve_one_later_tail_review.json"])==="6797faa425d701be52c1c246bdeab739cb90f9461dd866d6f4e138ff9344c1fc");
  ck("TwelveOne exact review adopted",H.sha256(P["adopted_reviews/twelve_one_tail_review.json"])==="0c4c907f6a681bd7f06cb48668ed16c01d4ea271d3f0fee62b81d3289af76f14");
  ck("current carry review adopted",H.sha256(P["adopted_reviews/current_carry_successors_root_review.json"])==="4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d");
  const parent=H.inspectLeanSource(P["support/RootEightThirteenTwelveSixteenTwelveOneLater.lean"]).declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_later"].header;
  ck("parent header exact",parent===I.parent_header);
  const cur=ins.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_third"].header;
  ck("literal76-result preservation",cur.replace("theorem returning_phase10_twelve_one_sixteen_twelve_one_third","theorem returning_phase10_twelve_one_sixteen_twelve_one_later")===parent.slice(0,-3)+" ∧\n          "+I.append_only_conditional+" :=");
  ck("76 to77 witness list",I.parent_witness_names.length===76&&I.current_witness_names.length===77&&JSON.stringify(I.current_witness_names.slice(0,76))===JSON.stringify(I.parent_witness_names));
  ck("exact original constructor input",s.includes("obtain ⟨"+I.parent_witness_names.join(",")+"⟩ :="));
  ck("exact original constructor output",s.includes("exact ⟨"+I.current_witness_names.join(",")+"⟩"));
  ck("one parent invocation",s.split("returning_phase10_twelve_one_sixteen_twelve_one_later\n      Q h R z hz hrow10 V B htrace").length===2);
  ck("new third2or3 conditional",n(I.append_only_conditional)===n("(F.headD 0=16 → D.tail.headD 0=12 → exitCarry D.tail.tail.reverse 1=1 → B.tail.tail.headD 0=2 ∨ B.tail.tail.headD 0=3)"));
  for(const [name,frag] of [
    ["actual B prefix","have hBprefix : ∃ J, B=12::10::1::J"],
    ["same J phase16 invocation","J (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)\n    (Q 17) (Q 18) (Q 19) hJ hDb hEb hUb"],
    ["actual phase16 D","have hDword : D=6::1::d::K"],
    ["actual phase16 E","have hEword : E=9::7::e::G"],
    ["actual phase18 U","have hUword : U=9::15::u::H"],
    ["true third quotient","have hrq : r=(u+cH)/10"],
    ["phase18 exact third","have hthirdEq : (u+1)%10+(5+r)=A.tail.tail.headD 0"],
    ["phase18 true terminal","(hmap18 : phase18Prefix U=A++[4])"],
    ["third actual target projection","have hApr : (A++[4]).tail.tail.headD 0=A.tail.tail.headD 0"],
    ["bounded scalar u8","have hu8 : u=8 := by omega"],
    ["complete phase14 target","(hmap : phase14Prefix U=(11::12::10::1::J)++[16])"],
    ["phase14 third index","have hthird : (j+1)%10+(1+r)=1"],
    ["phase14 residual full factor","have hfactor : phase14Prefix U=11::12::10::1::phase14NineResidual Z"],
    ["same residual target","have hres : phase14NineResidual Z=J++[16]"],
    ["true neutral low1","(digits Z 1++[8+exitCarry Z 1])"],
    ["true neutral reverse0","(9::(digits Z.reverse 0).reverse)"],
    ["finite source induction","induction Z generalizing J"],
    ["source quotient","have hsource : (x+exitCarry K.reverse 0)/10=0"],
    ["target quotient","have htarget : (b+exitCarry L.reverse 1)/10=0"],
    ["neutral target head","have hhead : (x+1)%10+9=b"],
    ["neutral exact step","have hstep : phase14NineResidual (9::K)=9::phase14NineResidual K"],
    ["same shorter induction","exact ih L hKr htail hLr"],
    ["base terminal contradiction","have hx : (18:Nat)=16"],
    ["empty-target length","rw [phase14_nine_residual_length] at hlen"],
    ["same J contradiction","f H (Q 14) J hH hU14 hf hfr hUexact hm14 hJzero"],
    ["phase19 field6","have h19lo : 9≤(Q 19).tail.tail.headD 0 := hlate.2.2.2.2.2.1"],
    ["existing actual third5","hVbound hlate10.2.2 hfourth h13r hB10 h19lo"],
    ["dependent cases reflexive Q13 witness","exact ⟨f,H,rfl,hf⟩"],
    ["dependent cases reflexive B witness","exact ⟨J,rfl⟩"]
  ])ck(name,n(s).includes(n(frag)));
  ck("all private macro dependencies present",D.inherited_private_terms.every(x=>P["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"].includes(x)));
  ck("underlying private reverse digit theorem present",P["support/RootEightThirteenTwelveSixteenNineExclusion.lean"].includes("private theorem reverse_digits_cons"));
  const p16=n(P["support/RootEightPhaseSixteenPrefix.lean"]),p18=n(P["support/RootEightPhaseEighteenPrefix.lean"]),p14=n(P["support/RootEightPhaseFourteenPrefix.lean"]);
  ck("exact phase16 definition",p16.includes(n("List.zipWith (·+·) (digits D 0++[4+exitCarry D 0]) ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)")));
  ck("exact phase18 definition",p18.includes(n("List.zipWith (·+·) (digits U 0++[2+exitCarry U 0]) ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)")));
  ck("exact phase14 definition",p14.includes(n("List.zipWith (·+·) (digits U 0++[8+exitCarry U 0]) ((7+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)")));
  ck("PhaseNineteen actual first trace",n(P["support/RootEightPhaseNineteenHeadPhysical.lean"]).includes(n("PhaseEighteenTwentyTrace Q U ∧")));
  ck("actual full phase18 trace map",n(P["support/RootEightPhaseEighteenPhysical.lean"]).includes(n("phase18Prefix U=Q 19++[4]")));
  ck("no new selected witness or table census",!/\b(interval_cases|fin_cases)\b/.test(s));
  ck("execution all zero",Object.values(D.execution).every(x=>x===0));
  return {schema:"p196-source-data-validation/v1",status:C.every(x=>x.pass)?"PASS_TEXT_HASH_API_ONLY":"FAIL_TEXT_HASH_API_ONLY",checks:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),results:C,execution:D.execution};
}
