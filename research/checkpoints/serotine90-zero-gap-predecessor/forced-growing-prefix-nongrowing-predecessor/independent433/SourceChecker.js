function runForcedGrowingCPredecessorPeer433(I,U) {
 const out=[],norm=s=>s.replace(/\s+/g," ").trim(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const obs=(name,f)=>{try{out.push({name,pass:f()===true});}catch(e){out.push({name,pass:false,error:String(e)});}};
 const auth=(r,k)=>U.assertIdentity(U.rawIdentity(U.utf8Encode(r.body)),r.record,k);
 try {
  const A=JSON.parse(I.author_input.body),P=A.pool,R=A.roles,get=r=>P[R[r]].body,E=I.expected;
  const D=Function(get("declaration_parser")+";return parseDH16Declaration;")();
  const Aud=Function(get("audit_parser")+";return parseZeroSixteenAudits437;")();
  const s=get("source"),a=get("audit"),c=get("certificate"),ca=get("certificate_audit"),p=D(s,E.endpoint),as=Aud(a),cas=Aud(ca);
  const F=JSON.parse(get("first")),V=JSON.parse(get("inverse")),Pr=JSON.parse(get("projection")),H=JSON.parse(get("history"));
  const AR=JSON.parse(I.supplements.author_review.body),AI=JSON.parse(I.supplements.author_index.body),AC=JSON.parse(I.supplements.author_checks.body),AT=JSON.parse(I.supplements.author_intent.body);
  const pins={certificate:"5b9a0b99afe2ab192434b334f098d5b73cc31829",certificate_audit:"69453a7575ea047ef0368cee281463cfc2941cc1",source:"1ab3c3de5782a951132412fda820a4c7fcbc26f4",audit:"61eeda8c068981e0e0e6f9f247eb3acd476ed855"};
  obs("Whole frozen input and complete direct-body custody",()=>{
   auth(I.author_input,"author input");for(const[k,r]of Object.entries(I.supplements))auth(r,k);
   for(const[k,r]of Object.entries(P)){auth(r,k);if(k!==r.record.computed_git_blob)return false;}
   return Object.keys(P).length===A.body_count&&Object.values(R).every(k=>P[k]);
  });
  obs("Four fixed selections and immutable FirstComplete",()=>{
   for(const[r,h]of Object.entries(pins)){
    if(R[r]!==h||I.selected[r].computed_git_blob!==h||AI.selected[r].computed_git_blob!==h||F.selected[r].computed_git_blob!==h)return false;
    auth(F.bodies[r],r);if(F.bodies[r].body!==get(r))return false;
   }
   return F.preparation.source_edits_after_first_complete===0&&H.selected_edits_after_first_complete===0;
  });
  obs("Full12 exact public contract and ordered imported application",()=>{
   return same(p.args,E.args)&&norm(p.header)===norm(E.header)&&norm(p.result)===norm(E.result)&&as.length===1&&same(as[0].args,E.args)&&norm(as[0].header)===norm(E.header)&&norm(as[0].result)===norm(E.result)&&norm(as[0].proof)===E.module+"."+E.endpoint+" "+E.args.join(" ");
  });
  obs("Five complete zero-argument certificate interfaces and axiom queries",()=>{
   if(cas.length!==5)return false;const tidy=x=>norm(x.replaceAll("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.","EarlierFiveAncestryCuts."));
   return E.certificate_exports.every(([n,t],i)=>{const d=D(c,n);return d.args.length===0&&cas[i].args.length===0&&tidy(d.result)===tidy(t)&&tidy(cas[i].result)===tidy(t)&&cas[i].proof===n&&c.includes("#print axioms "+n)&&ca.includes("#print axioms "+E.certificate_module+"."+n);})&&s.includes("#print axioms "+E.endpoint)&&a.includes("#print axioms "+E.module+"."+E.endpoint);
  });
  obs("Saved target and finite rank rows transcribed without recalculation",()=>{
   if(Pr.targets.length!==2||Pr.finite_nodes.length!==5)return false;
   for(const r of E.target_rows){const x=Pr.targets.find(x=>same(x.target,r.target));if(!x||!same(x.predecessors,r.predecessors)||x.overflow.length)return false;}
   for(const r of E.finite_rows){const x=Pr.finite_nodes.find(x=>same(x.word,r.word)),k=H.encoding_only.find(x=>same(x.word,r.word));if(!x||x.rank!==r.rank||!same(x.row.predecessors,r.parents)||!k||k.key!==r.pivot||k.rank!==r.rank)return false;}
   return norm(c).includes(norm("def rankTree : RankTree := "+E.tree))&&Pr.inverse_calls===0&&Pr.rank_recomputations===0;
  });
  obs("Canonical provider import closure and exact existing API",()=>{
   return get("rank_transport").includes("import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts")&&get("grandparent_import_bridge").includes("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction")&&get("canonical_provider").includes("namespace DecimalPrefixObstruction")&&norm(D(get("canonical_provider"),"canonical_columns_agree").header)===norm("(n : Nat) (d e : Nat → Nat) (L W : Nat) (hd : Canonical n d L) (he : Canonical n e W)")&&norm(D(get("canonical_provider"),"canonical_columns_agree").result)===norm("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i")&&s.includes("import P196.Foundations.LychrelDigitSums");
  });
  obs("SAME canonical successor clock map and finite-prefix membership",()=>{
   const x=norm(p.proof);return x.includes(norm("have hcStep : Canonical (step (orbit n (t - 1))) c M := hcBefore"))&&x.includes(norm("representation_next (orbit n (t - 1)) d q L hd (fun _ _ => rfl)"))&&x.includes(norm("DecimalPrefixObstruction.canonical_columns_agree (step (orbit n (t - 1))) f c (nextWidth q L) M hf hcStep"))&&x.includes(norm("have hMap (i : Nat) (hi : i < M) : nextColumns q L i = k i := (hrep i (by rw [hw]; exact hi)).symm.trans (hcols i (by rw [hw]; exact hi))"))&&x.includes("actual_mem_prefixPredecessors q L 5 hq (by decide) hL5")&&norm(D(s,"clock_succ").result)==="t - 1 + 1 = t";
  });
  obs("Rank2 exclusions use the SAME actual t-1 witness at the t4 boundary",()=>{
   const x=norm(s),y=norm(p.proof);return norm(D(s,"age_not_two").header)===norm("(t : Nat) (ht : 4 ≤ t) (h : t - 1 ≤ 2)")&&x.includes(norm("age_not_two t ht (EarlierFiveAncestryCuts.numeric_time_le_rank tree hrows hwidths n hn (t - 1) d L 2 hd hL hr)"))&&(y.match(/n t hn ht d L hd hL5 hr/g)||[]).length===2&&y.includes("ForcedGrowingPrefixPredecessorCertificate.finite_ranks.1")&&y.includes("ForcedGrowingPrefixPredecessorCertificate.finite_ranks.2")&&get("rank_transport").includes("t ≤ r := by");
  });
  obs("Derived terminal0 and equal width with exact five-column domains",()=>{
   const x=norm(p.proof);if(!x.includes(norm("NormalizationBridge.outer_small_no_overflow q L hq (by rw [hq0]; decide)"))||!x.includes(norm("have hWidth : M = L := hw.symm.trans (by simp [nextWidth,hZero])")))return false;
   for(let i=0;i<5;i++)if(!s.includes(`have h${i}L : ${i} < L`)||!s.includes(`have h${i}M : ${i} < M`)||!s.includes(`nongrowing_balance q L ${i} hq h${i}L hZero`)||!s.includes(`hMap ${i} h${i}M`))return false;
   return norm(D(get("foundation"),"outer_small_no_overflow").header)===norm("(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hsmall : q 0 ≤ 8)");
  });
  obs("Three literal adapters and two new cancellation helpers",()=>{
   for(const[n,r]of[["next_width_room","core_template"],["prefix_five_fields","core_template"],["nongrowing_balance","carry_template"]])if(D(s,n).declaration!==D(get(r),n).declaration)return false;
   return norm(D(s,"scalar_zero").header)===norm("(x b : Nat) (h : x = x + b)")&&norm(D(s,"scalar_zero").result)==="b = 0"&&norm(D(s,"scalar_one").header)===norm("(x b : Nat) (h : x + 1 = x + b)")&&norm(D(s,"scalar_one").result)==="b = 1";
  });
  obs("Current-carry balance and common ordinary/reflected carry sequence",()=>{
   const x=norm(p.proof);return norm(D(s,"nongrowing_balance").result)===norm("nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) = 2 * q i + carry q i + backCarry q L (i + 1)")&&[1,2,3,4].every(i=>x.includes(`have hLow${i} : carry q ${i} = 0`))&&x.includes("scalar_zero 14 (backCarry q L 1) he0")&&x.includes("scalar_zero 2 (backCarry q L 2) he1")&&x.includes("scalar_one 8 (backCarry q L 3) he2")&&x.includes("scalar_one 18 (backCarry q L 4) he3");
  });
  obs("All three final correlated low5/back5 results retained",()=>{
   const x=norm(p.proof);return x.includes(norm("Or.inl ⟨hk4,hq4,hLow5,scalar_zero 34 (backCarry q L 5) he4⟩"))&&x.includes(norm("Or.inr (Or.inl ⟨hk4,hq4,hLow5,scalar_one 18 (backCarry q L 5) he4⟩)"))&&x.includes(norm("Or.inr (Or.inr ⟨hk4,hq4,hLow5,scalar_one 28 (backCarry q L 5) he4⟩)"))&&x.includes("hBack1,hBack2,hBack3,hBack4,hLastPorts");
  });
  obs("Public solver boundary and ordinary uncompiled certificate declarations",()=>{
   const clean=x=>x.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""),x=clean(s+"\n"+a+"\n"+c+"\n"+ca);
   return !/\b(?:omega|aesop|native_decide)\b/.test(clean(p.proof))&&!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(x)&&E.certificate_exports.every(([n])=>/\bdecide\b/.test(D(c,n).proof))&&s.includes("SOURCE_ONLY_UNCOMPILED")&&c.includes("SOURCE_ONLY_UNCOMPILED");
  });
  obs("Complete four-file text creation inverse in both directions",()=>{
   if(!same(V.counts,{pairs:4,stages:4,positions:4,complete_bodies:5})||V.pairs.length!==4||Object.keys(V.bodies).length!==5)return false;
   for(const[k,r]of Object.entries(V.bodies)){auth(r,k);if(k!==r.record.computed_git_blob)return false;}
   return V.pairs.every(p=>{const b=V.bodies[p.before.computed_git_blob],a=V.bodies[p.after.computed_git_blob];return b&&a&&b.body===""&&a.body===get(p.role)&&p.stages.length===1&&p.stages[0].before===p.before.computed_git_blob&&p.stages[0].after===p.after.computed_git_blob&&b.body+a.body===a.body&&a.body.slice(a.body.length)===b.body;});
  });
  obs("Original author47 and closed parent receipts preserved without replay",()=>{
   return AC.status==="PASS"&&AC.passed===47&&AC.total===47&&AC.invocations.this_source_comparison===1&&AC.binding.intent.computed_git_blob===I.supplements.author_intent.record.computed_git_blob&&AC.binding.checker.computed_git_blob===I.supplements.author_checker.record.computed_git_blob&&AT.status_before_dispatch==="NOT_INVOKED"&&AR.source_comparison.whole_replays===0&&H.precomparison_errors.length===0&&H.aborted_cells.length===0&&R.closed_core_peer_index==="a5e0722571652ccc7d60bdad6cd2c9998fbec6d3"&&R.closed_carry_peer_index==="43ef423a7d784714c25ba18a1f71b36e03ea0bf4"&&I.history.comparison_invocations===0;
  });
 }catch(e){out.push({name:"Unexecuted-tail exception",pass:false,error:String(e)});}
 const passed=out.filter(x=>x.pass).length;
 return {schema:"p196-forced-growing-C-predecessor-independent433-checks-v1",status:passed===out.length?"PASS":"QUALIFIED",observations:out,passed,total:out.length,invocations:{this_independent_source_comparison:1,author_replay:0,ancestor_replay:0,Lean:0,native:0,decide:0,prefix_inverse:0,rank:0,finite_model:0},qualification:"Grouped text/interface/custody observations accompany the independent manual proof read. No saved inverse or rank computation, Lean proof, or prior checker is executed."};
}
