function validateFiveOneSource(input,H) {
 const {source,bank,apis,core}=input,checks=[],check=(name,passed)=>checks.push({name,passed:!!passed}),ins=H.inspectLeanSource(source);
 check("current fixed source SHA",H.sha256(source)==="1ea4c9605c99fea852386d3205d4c3ba2eef5b66971025ffb20c8bd0833be848");
 check("current fixed source bytes",H.utf8(source).length===13796);
 check("two accepted direct imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"]));
 check("seven full theorem headers",Object.keys(ins.declarations).length===7);
 check("two exact public audits",ins.audits.length===2&&ins.audits.every(x=>!!ins.declarations[x]));
 check("LiteralBridge namespace explicit",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
 check("Accounting namespace explicit",source.includes("open N76UniformCapAccounting\n"));
 check("standard unchanged options",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)));
 check("no proof placeholder or new induction",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|induction)\b/.test(source));
 for(const [module,r] of Object.entries(bank)){
  check("full supplier source SHA "+module,H.sha256(r.text)===r.sha256);
  check("full supplier source bytes "+module,H.utf8(r.text).length===r.utf8_bytes);
  check("exact accepted583 tuple "+module,JSON.stringify(core.pairs[r.ordered_index])===JSON.stringify(r.accepted_tuple));
  check("actual supplier direct imports "+module,JSON.stringify(H.inspectLeanSource(r.text).imports)===JSON.stringify(r.accepted_tuple.imports));
 }
 for(const a of apis){
  check("full defining API "+a.name,bank[a.module].text.includes(a.text));
  check("defining API source pin "+a.name,bank[a.module].sha256===a.source_sha256&&bank[a.module].git_blob===a.source_git_blob);
  check("full API digest "+a.name,H.sha256(a.text)===a.sha256);
 }
 const obligations=[
 ["full factor at actual source coefficient11","phase44AfterTwelve (11::N)=5::fiveOneResidual N"],
 ["actual residual low inlet1","(digits N 1++[8+exitCarry N 1])"],
 ["actual residual high pad","((1+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)"],
 ["full residual terminal16","fiveOneResidual N=W++[16]"],
 ["L actual reverse0 outlet1","(hLr : exitCarry L.reverse 0=1)"],
 ["actual U-head5 supplier port","(hport : U.headD 0=5 → exitCarry U.tail.reverse 1=1)"],
 ["same W true forward outlet","simpa only [exitCarry,hu5,Nat.reduceAdd,Nat.reduceDiv] using hUf"],
 ["W empty uses forward0 not reverse1","change (0:Nat)=1 at hWf"],
 ["complete residual length","N.length+1=W.length+1"],
 ["N empty contradicts actual W","exact hWne (List.length_eq_zero.mp hWlen)"],
 ["L empty retained","have hnil : N=[] := by rfl"],
 ["actual L following carry","let c := exitCarry P.reverse 0"],
 ["actual aligned tail inlet before rows","let D := N152CarrySeparation.NeutralRunInverse.aligned P (l/10) 0"],
 ["actual following quotient after rows","have hld : l/10=1 := by omega"],
 ["actual P forward inlet1","have hPf : exitCarry P 1=0 := by"],
 ["full P forward transport","simpa only [exitCarry,Nat.add_zero,hld] using hLf"],
 ["explicit first membership alias","change n∈N"],
 ["explicit second membership alias","change x∈N"],
 ["head9 following reverse1 outlet1","(W.headD 0=9 → exitCarry W.tail.reverse 1=1)"],
 ["same U literal word identity","have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2"],
 ["same literal Q43 suffix","simpa only [hK,List.tail_cons] using hone"],
 ["unchanged four predicate prefix","Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧\n      FortyThreeSixSourceTrace Q ∧ FortyThreeFiveOneTrace Q"],
 ["unchanged four constructor prefix","exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩"],
 ["no consumed u substitution",null],
 ["low exact reverse quotient","have hq : (n+d)/10=0 := Nat.div_eq_of_lt (by omega)"],
 ["high exact reverse quotient","have hq : (n+d)/10=1 := by omega"],
 ["l9 neutral boundary remains explicit","have hn9 : n=9 := by"],
 ["n9 neutral boundary remains explicit","by_cases h : n=9"],
 ["true aligned head preimage","(hn : n=l%10+(l+c)%10)"],
 ["full coefficient relation","have hnlin : n+20=2*l+c := by"]
 ];
 for(const [name,t] of obligations)check(name,t===null?!source.includes("subst u"):source.includes(t));
 const raw=ins.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeFiveOneSources.phase44_five_one_sources"].header;
 check("no new L nonempty premise",!raw.includes("L≠[]"));
 check("physical endpoint needs only actual Q/cap",ins.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeFiveOneSources.returning_phase43_five_one_sources"].header.includes("(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :"));
 const rows=[[13,1,7,0,9],[14,0,8,0,10],[18,0,16,1,9],[18,1,17,1,10]];
 for(const row of rows){const[l,c,n,r,w]=row;check("exact stated necessary row "+row.join(","),source.includes("(l="+l+" ∧ c="+c+" ∧ n="+n+" ∧ r="+r+" ∧ w="+w+")"));}
 return {schema:"p196-author-source-data-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",check_count:checks.length,checks,scope:"Text/hash/exact accepted source/API checks only; no native verification or numerical census.",compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,numerical_census_calls:0};
}
