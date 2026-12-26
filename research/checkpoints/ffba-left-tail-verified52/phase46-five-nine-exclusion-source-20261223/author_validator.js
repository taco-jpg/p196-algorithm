function validateFiveNineSource(input,H) {
 const {source,bank,apis,core}=input,checks=[],check=(name,passed)=>checks.push({name,passed:!!passed}),ins=H.inspectLeanSource(source);
 check("current source SHA",H.sha256(source)==="c5badcc0b81065f76e55c727deb591541cab6332e9abcde9f0e123b35b65a42d");
 check("current source bytes",H.utf8(source).length===7186);
 check("sole accepted import",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"]));
 check("three full theorem bodies/headers",Object.keys(ins.declarations).length===3);
 check("two public audit declarations",ins.audits.length===2&&ins.audits.every(n=>!!ins.declarations[n]));
 check("LiteralBridge namespace explicit",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
 check("Accounting namespace explicit",source.includes("open N76UniformCapAccounting\n"));
 check("standard options",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(t=>source.includes("set_option "+t)));
 check("no placeholder/induction/unsafe tactic",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|induction)\b/.test(source));
 for(const [module,r] of Object.entries(bank)){
  check("full retained source SHA "+module,H.sha256(r.text)===r.sha256);
  check("full retained source bytes "+module,H.utf8(r.text).length===r.utf8_bytes);
  check("exact accepted583 tuple "+module,JSON.stringify(core.pairs[r.ordered_index])===JSON.stringify(r.accepted_tuple));
  check("actual supplier direct imports "+module,JSON.stringify(H.inspectLeanSource(r.text).imports)===JSON.stringify(r.accepted_tuple.imports));
 }
 for(const a of apis){
  check("complete defining API "+a.name,bank[a.module].text.includes(a.text));
  check("exact API source identity "+a.name,bank[a.module].sha256===a.source_sha256&&bank[a.module].git_blob===a.source_git_blob);
  check("full API digest "+a.name,H.sha256(a.text)===a.sha256);
 }
 const obligations=[
 ["actual low inlet1 and terminal4","(digits N 1++[4+exitCarry N 1])"],
 ["actual residual reverse inlet1","(((9+exitCarry N.reverse 1)%10)::(digits N.reverse 1).reverse)"],
 ["complete factor source","phase46Prefix (11::9::N)="],
 ["actual second coefficient carry","9::(1+exitCarry (9::N).reverse 1)::elevenNineResidual N"],
 ["staged literal outer digit identity","have hd11 : digits (11::9::N).reverse 1="],
 ["outer quotient rewrite before inner expansion","rw [List.reverse_cons,digits_append]\n    change digits (9::N).reverse 1++[(11+exitCarry (9::N).reverse 1)%10]="],
 ["bounded actual residual inherited from target","have hR : bounded R := by"],
 ["actual following reverse bit","have hr : exitCarry R.reverse 1≤1 :="],
 ["small second-cell quotient zero","have hq : (1+c+exitCarry R.reverse 1)/10=0 :="],
 ["neutral9 real inlet1 receives proven zero","have hq9 : (9+exitCarry ((1+c)::R).reverse 1)/10=0 := by rw [htail]"],
 ["actual phase46/50 supplier extraction","have h4650 := hkeep.2.2.2.2.2.1"],
 ["same U literal Q45 equality","have hsame : V=U := (List.cons.inj (h45V.symm.trans h45)).2"],
 ["actual head5 following port reused","simpa only [List.tail_cons] using hU5 (by rfl)"],
 ["real next carry derived from actual quotient","have h9q : (9+exitCarry T.reverse 1)/10=1 := by"],
 ["aligned tail remains inlet0/reverse1","let N := N152CarrySeparation.NeutralRunInverse.aligned T 0 1"],
 ["complete actual aligned prefix","11::9::N := by"],
 ["bounded N from original full Q46 word","rw [h46p,hVword]"],
 ["full inner Q47 equality","have hactual : Q 47=phase46Prefix (11::9::N) := by"],
 ["unchanged old predicate prefix","Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧\n      FortyFiveFiveNineTrace Q"],
 ["unchanged old constructor prefix","exact ⟨hprior.1,hprior.2.1,hprior.2.2,hnew⟩"]
 ];
 for(const [name,t] of obligations)check(name,source.includes(t));
 check("no N nonempty premise",!ins.declarations["UniformCapLeftTailDynamics.PhaseFortySixFiveNineExclusion.phase46_eleven_nine_reverse_zero"].header.includes("N≠[]"));
 check("physical requires only original cap",ins.declarations["UniformCapLeftTailDynamics.PhaseFortySixFiveNineExclusion.returning_phase45_five_nine_exclusion"].header.includes("(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :"));
 check("no pending K3/K5 or upper proof dependency",!ins.imports.some(m=>/ThreeSources|FiveOne|FiveZero|TailUpper/.test(m)));
 return {schema:"p196-author-source-data-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",check_count:checks.length,checks,scope:"Text/hash/exact source/API and accepted583 metadata only; no numerical census or native verification.",compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,numerical_census_calls:0};
}
