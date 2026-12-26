function validateFourFollowing(input,H,decl){
const checks=[];const check=(name,ok,detail=null)=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
const {source,bank,apis,context,core,review,receipt}=input;
check("fixed source SHA",H.sha256(source)==="8a4db0f29ea93c5d1ebfd5f1a94240f2643e251c78591a709a03a2329e0d6424");
check("fixed UTF8 size",H.utf8(source).length===15354);
const ins=H.inspectLeanSource(source), expectedImports=["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts","P196.UniformCapLeftTailDynamics.ShiftedNinePrefix"];
check("three direct accepted imports",JSON.stringify(ins.imports)===JSON.stringify(expectedImports));
check("two exact audited public endpoints",JSON.stringify(ins.audits)===JSON.stringify(["UniformCapLeftTailDynamics.PhaseFortyThreeFourFollowingSources.phase44_four_following_sources","UniformCapLeftTailDynamics.PhaseFortyThreeFourFollowingSources.returning_phase43_four_following_sources"]));
check("eleven full own declaration headers",Object.keys(ins.declarations).length===11);
check("no proof shortcut/new induction/enumeration",!(/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|induction|Fin)\b/.test(source)));
check("no unsupported by_contra",!source.includes("by_contra"));
check("actual Accounting namespace available",source.includes("open N76UniformCapAccounting"));
check("source options retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
for(const [m,b] of Object.entries(bank)){
 check("full source hash "+m,H.sha256(b.text)===b.sha256);
 check("full source size "+m,H.utf8(b.text).length===b.utf8_bytes);
 const p=core.pairs[b.ordered_index];
 check("accepted source tuple "+m,p.module===m&&p.source_sha256===b.sha256);
 check("accepted imports "+m,JSON.stringify(H.inspectLeanSource(b.text).imports)===JSON.stringify(p.imports));
 check("selected complete tuple "+m,JSON.stringify(p)===JSON.stringify(b.accepted_tuple));
}
for(const a of apis){
 const b=bank[a.module];check("API source pin "+a.name,b.sha256===a.source_sha256&&b.git_blob===a.source_git_blob);
 let text=decl(b.text,a.name);
 if(a.kind==="supplier_header"){const ds=H.inspectLeanSource(b.text).declarations;const keys=Object.keys(ds).filter(k=>k.endsWith("."+a.name));check("unique header "+a.name,keys.length===1);text=ds[keys[0]].header;}
 check("complete API text "+a.name,text===a.text&&H.sha256(text)===a.sha256);
}
check("full context583 selected",core.accepted_count===583&&core.pairs.length===583&&context.accepted_count===583);
check("exact context583 SHA",context.core_sha256==="71b11dca5d7968a27d092aa8cd5ab9d004a94555f30573c626f36d5bbf5416ed");
check("accepted578 source/object",receipt.passed===true&&receipt.source_sha256===bank[expectedImports[1]].sha256&&receipt.olean_sha256===bank[expectedImports[1]].accepted_tuple.object_sha256);
check("accepted578 standard audit record",receipt.axiom_audit_passed===true&&receipt.source_unchanged===true);
const tokens=[
"have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2",
"have hLr : exitCarry L.reverse 0=1 := hc4 rfl",
"have hfour := phase44_four_following_sources L U",
"ShiftedNinePrefix.source_zero_target_one N.reverse",
"have hlow := terminal_sixteen_head_lower W hW hWr",
"have hN17 : N.headD 0≤17 := reverse_one_aligned_head L hL hLr",
"have hq : (n+exitCarry P.reverse 0)/10=1",
"have hm : (n+1)%10=n-9 := by omega",
"have hfour : fourResidual N=W++[16]",
"exitCarry W 0=1 ∧ exitCarry W.reverse 1=1",
"9≤L.headD 0 ∧ L.headD 0≤14",
"Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧",
"FortyThreeSixSourceTrace Q ∧ FortyThreeFourFollowingTrace Q",
"exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩",
"rw [List.reverse_zipWith hlen]","rw [List.zipWith_comm]",
"change exitCarry W.reverse 1=1 at hone",
"have hWne : W≠[] := by","have hNne : N≠[] := by"
];
for(const t of tokens)check("bound source obligation "+t,source.includes(t));
check("terminal target-empty boundary explicit",decl(source,"terminal_sixteen_head_lower").includes("| nil => decide"));
check("source-empty boundary uses actual outlet1",decl(source,"reverse_one_aligned_head").includes("change (0:Nat)=1 at hLr"));
check("new conditional uses literal Q43 tail",(decl(source,"FortyThreeFourFollowingTrace")).includes("(Q 43).tail.headD 0=4"));
check("no pending six-row supplier imported",!source.includes("PhaseThirtyNineFiveSixSources"));
check("no zero-arm unpublished supplier imported",!source.includes("PhaseFortyThreeZeroFollowingSources"));
return {schema:"p196-author-source-data-validation/v1",status:"PASS",check_count:checks.length,checks,scope:"Source text/hash/API/context checks only; not Lean compilation or semantic proof execution.",compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,numerical_census_calls:0};
}