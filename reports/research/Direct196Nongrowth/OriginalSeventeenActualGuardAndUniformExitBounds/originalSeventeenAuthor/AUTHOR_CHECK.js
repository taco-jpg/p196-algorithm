return function check(input,H,U) {
  const checks=[]; const ok=(name,pass)=>checks.push({name,pass:!!pass});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const b=input.bodies,s=b.source,a=b.audit;
  for(const [k,v] of Object.entries(b)) ok("exact body "+k,JSON.stringify(H.textPin(v))===JSON.stringify(input.pins[k]));
  const endpoint="global_not_nine_fifteen_seventeen_next_ne_nine";
  const sig=U.signature(s,endpoint);
  const asig=U.signature(a.replace(/\bexample\b/,"theorem imported_adapter"),"imported_adapter");
  const parent=U.signature(b.parentFourth,"global_not_nine_fifteen_eleven_fourth");
  const core=U.signature(b.obstruction,"growing_seventeen_nine_future_guard_impossible");
  ok("public full8",sig.names.length===8&&sig.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
  ok("entire imported public type",norm(sig.source_type)===norm(asig.source_type));
  ok("imported audit all eight operands",a.includes(endpoint+" t ell W d e g hCommon hK3"));
  ok("whole same-witness parent retained",norm(sig.returnType).startsWith(norm(parent.returnType)+" ∧"));
  ok("parent full8",parent.names.length===8);
  ok("obstruction full9",core.names.length===9);
  ok("only two direct imports",JSON.stringify([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.K3NotNineFifteenElevenFourth","P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction"]));
  ok("one public theorem",([...s.matchAll(/^theorem /gm)]).length===1);
  ok("no holes or custom axioms",!/(?:^|\s)(sorry|admit|axiom)(?:\s|$)/m.test(s+"\n"+a));
  ok("same existential fields preserved",s.includes("⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, ?_⟩"));
  ok("actual predecessor row retained",s.includes("rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩"));
  ok("prefix from same hTail",s.includes("(hTail hEleven hcU hcT hcR).2.1 hTwo"));
  ok("same three-zero iterPairs map",s.includes("simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm"));
  ok("same actual G17 and G9",s.includes("(hQMap 3 (by omega)).symm.trans hSeventeen")&&s.includes("(hQMap 4 (by omega)).symm.trans hNine"));
  ok("actual incoming width",s.includes("hfull.previous.original.entry.incoming_width"));
  ok("actual incoming map bounded by ell",s.includes("have hEMap : ∀ i, i < ell → a i = columnSum e ell i"));
  ok("same actual profile",s.includes("hfull.previous.original.entry.full.profiled"));
  ok("terminal zero supplied by actual run",s.includes("(hProfiled.run.literal_carries t ell 3 d e).1"));
  ok("literal profile at four",s.includes("hProfiled.three (by rfl) 4 (by omega)"));
  for(const name of ["carry_congr_upto","output_congr_upto"]){
    const x=U.signature(b.foundation,name);
    ok(name+" explicit prefix4",x.names.join(",")==="q,r,L,h");
    ok(name+" dependent index and proof",norm(x.returnType).startsWith(name==="carry_congr_upto"?"∀ i, i ≤ L →":"∀ i, i < L →"));
  }
  ok("carry terminal uses boundary ell",s.includes("(hCarryMap ell (Nat.le_refl ell)).trans hCE"));
  ok("next map restricted to ell",s.includes("have hNextMap : ∀ i, i < ell →"));
  ok("both result digits transported",s.includes("output_congr_upto a (columnSum e ell) ell hEMap i hi")&&s.includes("output_congr_upto a (columnSum e ell) ell hEMap (ell - 1 - i) hReflected"));
  ok("reflected result index separately bounded",s.includes("have hReflected : ell - 1 - i < ell := by omega"));
  ok("second carry map from bounded successor equality",s.includes("(nextColumns a ell) (nextColumns (columnSum e ell) ell) ell hNextMap"));
  ok("four plus ell-minus-five exact indices",s.includes("have hIndex4 : ell - 1 - 4 = ell - 5 := by omega"));
  ok("all four carry sums transported",["hCarryMap 4 (by omega)","hCarryMap (ell - 5) (by omega)","hQCarryMap 4 (by omega)","hQCarryMap (ell - 5) (by omega)"].every(x=>s.includes(x)));
  ok("actual width rewritten only at final guard",s.includes("simpa only [a, hIncomingWidth] using hGuardA"));
  ok("full9 actual application",s.includes("(columnSum g W) W hAdmG (by omega) hgrow\n    ⟨hEleven, hTwo, hG2⟩ hG17 hG9 hGuard"));
  ok("new premise does not require U3eleven",!sig.returnType.slice(parent.returnType.length).includes("columnSum p L 3 = 11"));
  ok("no total function extensionality",!s.includes("funext")&&!s.includes("a = columnSum e ell"));
  const findings=[
    {topic:"scope",statement:"Exactly the original eight public inputs remain. Every existing parent conjunct and the SAME p,L history are retained."},
    {topic:"prefix",statement:"ThreeZeroPrefix on that history and U2fifteen choose Q2seven; no U3eleven condition is needed."},
    {topic:"width",statement:"Three supplied nongrowth clocks simplify the actual iterPairs width to L, giving W=L; the original canonical width lower bound supplies indices2,3,4."},
    {topic:"mapping",statement:"The actual bounded iterPairs map transfers Q3seventeen and Q4nine to the canonical growing G, without changing the row or time."},
    {topic:"first_carry",statement:"The actual incoming map holds below ell=W+1. carry_congr_upto therefore transfers all carries through ell, including the actual terminal zero."},
    {topic:"successor",statement:"Both rows have terminal carry zero, so their nextColumns rows are equal below ell by transporting the two output digits at i and ell-1-i. No outside-width identity is asserted."},
    {topic:"second_carry",statement:"A second bounded carry congruence transfers the literal Q carry terms. Both guard indices4 and ell-5 are at most ell."},
    {topic:"guard",statement:"The original profiled run supplies its actual DoubleLowGuard at index4; only ell-1-4=ell-5 and ell=W+1 are rewritten."},
    {topic:"contradiction",statement:"The full9 G17/G4nine theorem receives the SAME canonical G, its real growth carry, the actual prefix and transported guard. The new result is G3seventeen implies G4 not nine."},
    {topic:"qualification",statement:"This is a new source-level original-history implication, not native compilation, an Original24 r6 selection, or a closure of any of the seven global obligations."}
  ];
  return {schema:"root370-original-seventeen-actual-guard-author-report-v1",status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_PASS_UNCOMPILED":"AUTHOR_SOURCE_FAIL",checks,findings,source:input.pins.source,audit:input.pins.audit,constructionCount:1,sourceEdits:0,comparisons:1,failedComparisons:checks.every(x=>x.pass)?0:1,nativeInvocations:0};
}