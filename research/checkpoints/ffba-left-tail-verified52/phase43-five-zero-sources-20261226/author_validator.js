function validateFiveZero(input,H,decl){
const checks=[];const check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
const {source,bank,apis,core}=input,ins=H.inspectLeanSource(source);
check("fixed source SHA",H.sha256(source)==="a84b7a557db7bf9177385aff102bff23702efa5d321586f5500138a2d00942af");
check("fixed UTF8 bytes",H.utf8(source).length===9553);
check("two accepted imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"]));
check("six complete headers",Object.keys(ins.declarations).length===6);
check("two exact audited endpoints",JSON.stringify(ins.audits)===JSON.stringify(["UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSources.phase44_five_zero_sources","UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSources.returning_phase43_five_zero_sources"]));
check("Accounting namespace available",source.includes("open N76UniformCapAccounting"));
check("no new induction or proof shortcut",!(/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|induction|Fin|by_contra)\b/.test(source)));
check("guard options retained",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option Elab.async false")&&source.includes("set_option autoImplicit false"));
for(const[m,b]of Object.entries(bank)){
 check("full retained source hash "+m,H.sha256(b.text)===b.sha256);
 check("full retained source size "+m,H.utf8(b.text).length===b.utf8_bytes);
 const t=core.pairs[b.ordered_index];check("exact accepted583 pair "+m,JSON.stringify(t)===JSON.stringify(b.accepted_tuple));
 check("exact source/import identity "+m,t.source_sha256===b.sha256&&JSON.stringify(t.imports)===JSON.stringify(H.inspectLeanSource(b.text).imports));
}
for(const a of apis){
 const b=bank[a.module];let t=decl(b.text,a.name);
 if(a.kind==="supplier_header"){const ds=H.inspectLeanSource(b.text).declarations;const k=Object.keys(ds).filter(k=>k.endsWith("."+a.name));check("unique retained header "+a.name,k.length===1);t=ds[k[0]].header;}
 check("full API text "+a.name,t===a.text&&H.sha256(t)===a.sha256);
 check("full API source pin "+a.name,b.sha256===a.source_sha256&&b.git_blob===a.source_git_blob);
}
const tokens=["have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2","intro hK5 hnext0","simpa only [hK,List.tail_cons] using hnext0","have hzero := phase44_five_zero_sources L U","have hq : (18+exitCarry P.reverse 0)/10=1 := by omega","have he : 10=(W++[16]).headD 0 := by","have hRr : exitCarry R.reverse 0=0 := by omega","have hWf : exitCarry W 0=1 := by","simpa only [exitCarry,hu4,Nat.reduceAdd,Nat.reduceDiv] using hUf","(by simp only [hu4]),hW,hWne,hWf,hWr,hfull","fiveResidual N=W++[16]","N.headD 0≤17","bounded L ∧ L.headD 0≤8","exitCarry W 0=1 ∧ exitCarry W.reverse 1=0","Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧","FortyThreeSixSourceTrace Q ∧ FortyThreeFiveZeroTrace Q","exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩"];
for(const t of tokens)check("source obligation "+t,source.includes(t));
check("empty output explicitly contradicted by real inlet1",decl(source,"terminal_sixteen_head_upper").includes("change (1:Nat)=0 at hWr"));
check("source nil allowed in upper bound",decl(source,"aligned_zero_source_upper").includes("| nil => decide"));
check("full retained residual length",source.includes("have hlength : N.length+1=W.length+1"));
check("no symbolic u substitution",!source.includes("subst u"));
check("actual forward word retained",source.includes("exitCarry L 0=0 ∧ exitCarry L.reverse 0=0"));
check("unconditional source does not assume upstream six-row result",!source.includes("PhaseThirtyNineFiveSixSources"));
return {schema:"p196-source-author-data-checks/v1",status:"PASS",check_count:checks.length,checks,scope:"Text/hash/API/context validation only; no Lean compilation or kernel verification.",compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,numerical_census_calls:0};
}
