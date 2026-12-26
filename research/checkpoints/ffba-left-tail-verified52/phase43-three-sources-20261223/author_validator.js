function validateThreeSource(input,H,decl) {
 const {source,bank,apis,core}=input,checks=[],check=(name,passed)=>checks.push({name,passed:!!passed}),ins=H.inspectLeanSource(source);
 check("fixed current source SHA",H.sha256(source)==="719857c675c22310fe4ff16060f3867423cff04a48f776c4e1c6e99087e84da8");
 check("fixed current source bytes",H.utf8(source).length===13050);
 check("two accepted direct imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"]));
 check("seven complete theorem headers",Object.keys(ins.declarations).length===7);
 check("two complete public audits",ins.audits.length===2&&ins.audits.every(x=>!!ins.declarations[x]));
 check("bounded namespace is explicitly open",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
 check("ReturningLeftCap namespace explicitly open",source.includes("open N76UniformCapAccounting\n"));
 check("standard option settings",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)));
 check("no new induction or proof shortcut",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|induction)\b/.test(source));
 for(const [module,r] of Object.entries(bank)){
  const pair=core.pairs[r.ordered_index];
  check("full retained source SHA "+module,H.sha256(r.text)===r.sha256);
  check("full retained source bytes "+module,H.utf8(r.text).length===r.utf8_bytes);
  check("exact accepted583 source/object/import tuple "+module,JSON.stringify(pair)===JSON.stringify(r.accepted_tuple));
  check("actual complete supplier imports "+module,JSON.stringify(H.inspectLeanSource(r.text).imports)===JSON.stringify(r.accepted_tuple.imports));
 }
 for(const a of apis){check("complete defining API "+a.name,bank[a.module].text.includes(a.text));check("API source pin "+a.name,bank[a.module].sha256===a.source_sha256&&bank[a.module].git_blob===a.source_git_blob);check("API full text digest "+a.name,H.sha256(a.text)===a.sha256);}
 const obligations=[
 ["actual head6 residual factor","phase44AfterTwelve (6::N)=9::threeResidual N"],
 ["full unchanged terminal16","threeResidual N=W++[16]"],
 ["explicit source low inlet0","(digits N 0++[8+exitCarry N 0])"],
 ["actual residual high pad","((6+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)"],
 ["actual W reverse port","have hWr : exitCarry W.reverse 1=0 := by"],
 ["actual W forward port","simpa only [exitCarry,hu9,Nat.reduceAdd,Nat.reduceDiv] using hUf"],
 ["no symbolic U head substitution","(by simp only [hu9]),hW,hWne,hWf,hWr,hrowsN"],
 ["actual original following carry","let c := exitCarry P.reverse 0"],
 ["source head linear identity","have hNshape : N=(2*l+c)::"],
 ["true aligned following quotient normalized","change N=(l%10+(l+c)%10)::"],
 ["actual aligned reverse quotient","(2*l+c+exitCarry D.reverse 0)/10"],
 ["explicit known-alias first membership","change (2*l+c)∈N"],
 ["explicit known-alias second membership","change x∈N"],
 ["native-empty N boundary","have hnil : N=[] := by rfl"],
 ["actual W nil outlet contradiction","change (1:Nat)=0 at hWr"],
 ["complete length retained","N.length+1=W.length+1"],
 ["head9 following port","(W.headD 0=9 → exitCarry W.tail.reverse 1=0)"],
 ["same U supplier identity","have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2"],
 ["accepted K3 port reused","have hLr : exitCarry L.reverse 0=0 := hc3 rfl"],
 ["same literal Q43 following word","simpa only [hK,List.tail_cons] using hthree"],
 ["full old predicate prefix","Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧\n      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q"],
 ["complete old constructor prefix","exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩"],
 ["low branch quotient fixed","have hq : (n+d)/10=0 := Nat.div_eq_of_lt (by omega)"],
 ["high branch quotient fixed","have hq : (n+d)/10=1 := by omega"]
 ];
 for(const [name,text] of obligations)check(name,source.includes(text));
 check("no consumed u substitution",!source.includes("subst u"));
 check("physical theorem has no additional head hypothesis",ins.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeThreeSources.returning_phase43_three_sources"].header.includes("(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :"));
 check("raw theorem adds no nonempty L premise",!ins.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeThreeSources.phase44_three_sources"].header.includes("L≠[]"));
 const rows=[[0,0,0,0,6],[0,1,1,0,7],[1,0,2,0,8],[1,1,3,0,9],[5,0,10,1,7],[5,1,11,1,8],[6,0,12,1,9]];
 for(const row of rows){const [l,c,n,r,w]=row;check("exact stated row "+row.join(","),source.includes("(l="+l+" ∧ c="+c+" ∧ n="+n+" ∧ r="+r+" ∧ w="+w+")"));}
 return {schema:"p196-author-source-data-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",check_count:checks.length,checks,scope:"Text/hash/exact API and frozen accepted metadata checks; not native verification or a numerical census.",compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,numerical_census_calls:0};
}
