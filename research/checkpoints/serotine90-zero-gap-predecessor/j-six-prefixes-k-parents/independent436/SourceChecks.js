function reviewJSixK436(input,U) {
 const obs=[],body=r=>input.pool[input.roles[r]].body,doc=r=>JSON.parse(body(r));
 const norm=s=>s.replace(/\s+/g," ").trim(),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const need=(b,m)=>{if(!b)throw Error(m);};
 const group=(name,f)=>{try{obs.push({name,pass:true,evidence:f()});}catch(e){obs.push({name,pass:false,error:String(e.message||e)});}};
 function decl(s,name,prefix="private theorem "){
  const marker=prefix+name,start=s.indexOf(marker);need(start>=0,"missing "+marker);
  const tail=s.slice(start),m=/\n(?:private theorem |theorem |#print axioms |end )/.exec(tail.slice(marker.length));
  return tail.slice(0,m?marker.length+m.index:tail.length).trim();
 }
 function type(s,marker){const p=s.indexOf(marker);need(p>=0,"type marker");const q=s.indexOf(" := by",p);need(q>p,"type proof boundary");return s.slice(p+marker.length,q).trim();}
 const s=body("source"),old=body("original_source"),a=body("audit"),d=body("literal_donor"),F=body("foundation"),P=body("prefix_obstruction");
 const name="j_six_prefixes_nongrowing_k_parents";
 const scalarNames=["scalar_growing_sixteen","scalar_sixteen_outer","scalar_seventeen_after_eight","scalar_fifteen_after_eight","scalar_zero_after_seventeen","scalar_nine_after_seventeen","scalar_four_low_tails","scalar_two_high_tails"];
 const copyNames=["fringe_carry_equations","fringe_nongrowing_equation","canonical_next_map","bit_one","one_step_clock"];
 const pairs=[
 {J:[16,17,15,0,2],K:[8,8,17,9,10]},
 {J:[16,17,15,0,11],K:[8,8,17,9,15]},
 {J:[16,17,15,0,7],K:[8,8,17,9,13]},
 {J:[16,17,15,0,16],K:[8,8,17,9,17]},
 {J:[16,17,15,9,11],K:[8,8,17,14,5]},
 {J:[16,17,15,9,16],K:[8,8,17,14,7]}];
 group("01 whole source and direct API identities",()=>{
  for(const [sha,w] of Object.entries(input.pool)){
   const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
   need(r.computed_git_blob===sha,"pool key");
   for(const k of ["bytes","computed_git_blob","sha256"])need(r[k]===w.record[k],"identity "+sha+" "+k);
  }
  need(input.roles.source==="5f41a9a8990c67ee8197a02ef8b7c513897917eb","selected repair");
  need(input.roles.original_source==="bff69a337a4ab2a374b8657d0496a8355c5fb8ae","original false helper source");
  need(input.roles.audit==="cb269459352bb20ef1b7b076390a75e0ebe008cb","unchanged audit");
  return {whole_bodies:Object.keys(input.pool).length,selected_repair:true};
 });
 group("02 exact two-span repair and literal public declaration",()=>{
  const r=doc("repair_inverse");
  need(r.edits.length===2&&r.before_body===old&&r.after_body===s&&r.audit_body===a,"complete repair bodies");
  need(r.edits[0].after===r.edits[0].before.replace("(_hb : b ≤ 1)","(_hx : x ≤ 18) (_hb : b ≤ 1)"),"only extra coefficient inlet");
  need(r.edits[1].after.includes("(hq.2.2.1 3 (hIndex 3 (by decide)))"),"actual column bound");
  let forward=old;
  for(const e of r.edits){need(forward.split(e.before).length===2,"unique forward edit");forward=forward.replace(e.before,e.after);}
  need(forward===s,"complete forward text inverse");
  let backward=s;
  for(const e of [...r.edits].reverse()){need(backward.split(e.after).length===2,"unique backward edit");backward=backward.replace(e.after,e.before);}
  need(backward===old,"complete backward text inverse");
  need(decl(s,name,"theorem ")===decl(old,name,"theorem "),"entire public type and proof unchanged");
  need(r.new_public_premises===0&&r.source_comparison_invocations===0,"repair metadata qualification");
  return {pairs:1,spans:2,public_and_audit_literal:true,universal_missing_bound_closed:true};
 });
 group("03 full12 audit and import namespace",()=>{
  need(type(s,"theorem "+name)===type(a,"example"),"whole full12 audit type");
  const header=norm(type(s,"theorem "+name));
  need(header.startsWith("(n t : Nat) (hn : 0 < n) (ht : 1 ≤ t) (k j : Nat → Nat) (Q J : Nat) (hk : Canonical (orbit n (t - 1)) k Q) (hj : Canonical (orbit n t) j J) (hJ : 5 ≤ J)"),"ordered supplied header");
  need(a.includes("exact "+name+" n t hn ht k j Q J hk hj hJ hWord"),"all12 audit operands");
  need(a.includes("#print axioms "+name),"public audit query");
  need(s.match(/^import .+$/gm).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","one selected import");
  need(P.startsWith("import P196.Foundations.LychrelDigitSums\n"),"canonical Foundation import");
  need(s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"backCarry namespace");
  need((s.match(/^private theorem /gm)||[]).length===15&&(s.match(/^theorem /gm)||[]).length===1,"15 private and one public");
  return {full_arity:12,t_boundary:1,imports:"PrefixObstruction to canonical Foundation",public:1,private:15};
 });
 group("04 five literal carry-map-clock donors",()=>{
  const copies=doc("author_input").literal_copies;
  need(same(copies.map(x=>x.name),copyNames),"five exact donor names");
  for(const c of copies){need(decl(s,c.name)===c.body.trim(),"selected copy "+c.name);need(decl(d,c.name)===c.body.trim(),"donor copy "+c.name);}
  need(F.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"),"reflected definition");
  need(norm(F).includes("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat) (hi : i < L)"),"actual carry domain");
  need(norm(F).includes("theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat) (hi : i < L)"),"actual nongrowing domain");
  need(norm(P).includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)"),"canonical equality provider");
  return {literal_copies:5,provider_bodies:2,no_prior_proof_execution:true};
 });
 group("05 eight universal scalar statements and repaired bound",()=>{
  const M=doc("manual");
  need(same(M.scalar_assessments.map(x=>x.name),scalarNames),"complete scalar assessment set");
  const arities=scalarNames.map(n=>{const line=decl(s,n).split("\n")[0];const m=line.match(/\(([^:]+) : Nat\)/);need(m,"scalar Nat binders "+n);return m[1].trim().split(/\s+/).length;});
  need(same(arities,[2,3,3,3,3,3,4,4]),"bounded scalar arities");
  for(const n of scalarNames.filter(n=>n!=="scalar_nine_after_seventeen"))need(decl(s,n)===decl(body("scalar_draft"),n),"unchanged scalar "+n);
  const nine=norm(decl(s,"scalar_nine_after_seventeen"));
  need(nine.includes("(_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)"),"complete repaired quotient premises");
  need(nine.includes("(_he : 9 + 10 * (c + 1) = 2 * x + 1 + b) : x = 14 ∧ c = 1 ∧ b = 0 := by omega"),"repaired arithmetic goal");
  need(norm(decl(s,"scalar_four_low_tails")).includes("rcases hu with rfl | rfl | rfl | rfl <;> rcases hBit with rfl | rfl <;> omega"),"four-output and bit split");
  need(norm(decl(s,"scalar_two_high_tails")).includes("rcases hu with rfl | rfl <;> rcases hBit with rfl | rfl <;> omega"),"two-output and bit split");
  return {scalar_assessments:8,max_Nat_arguments:4,missing_bound_repaired:true,arithmetic_executable_evaluation:0};
 });
 group("06 nongrowth and same canonical age-width transport",()=>{
  const t=norm(s);
  need(t.includes("next_column_overflow_outer q N hq.1 hGrow"),"exact growing outer supplier");
  need(t.includes("scalar_growing_sixteen (q 0) (carry q 1) hLow hEq"),"growing16 contradiction call");
  need(t.includes("canonical_next_map n (t - 1) k j Q J hk hjNext"),"same canonical map operands");
  need(t.includes("NormalizationBridge.canonical_admissible (orbit n (t - 1)) k Q hk"),"same row admissible");
  need(t.includes("have _positiveSeed : 0 < n := hn"),"explicit supplied positive-seed reference");
  need(t.includes("have hZero := sixteen_forces_nongrowing (columnSum k Q) Q hkA hOut0"),"same outer-value application");
  need(t.includes("have hQJ : Q = J := by simpa only [nextWidth,hZero,if_pos] using hWidth"),"nongrowth before equality");
  need(t.includes("have hQ5 : 5 ≤ Q := by rw [hQJ] exact hJ"),"derived input width");
  need(t.includes("exact ⟨hQ5,hZero,hQJ,hWidth,hMap,hPorts⟩"),"complete public assembly");
  return {same_witnesses:"k,j,Q,J,hk,hj",t1_retained:true,extra_caller_premises:0};
 });
 group("07 precise scalar inlets and finite column domains",()=>{
  const t=norm(decl(s,"nongrowing_j_six_ports"));
  const calls=[
   "scalar_sixteen_outer (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'",
   "scalar_seventeen_after_eight (q 1) (carry q 2) (backCarry q N 2) (hBit 2) hDiv1 hStep1 hEq1'",
   "scalar_fifteen_after_eight (q 2) (carry q 3) (backCarry q N 3) (hBit 3) hDiv2 hStep2 hEq2'",
   "scalar_zero_after_seventeen (q 3) (carry q 4) (backCarry q N 4) (hBit 4) hDiv3 hStep3 hEq3'",
   "scalar_nine_after_seventeen (q 3) (carry q 4) (backCarry q N 4) (hq.2.2.1 3 (hIndex 3 (by decide))) (hBit 4) hDiv3 hStep3 hEq3",
   "scalar_four_low_tails (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5) hOut4 (hBit 5) hDiv4 hStep4 hEq4",
   "scalar_two_high_tails (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5) hOut4 (hBit 5) hDiv4 hStep4 hEq4'"
  ];
  for(const c of calls)need(t.includes(c),"exact scalar inlet "+c.split(" ")[0]);
  need(t.includes("have hIndex (a : Nat) (ha : a < 5) : a < N := Nat.lt_of_lt_of_le ha hN"),"all i0..4 domain");
  need(t.includes("carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)"),"all reflected carry bounds");
  need(norm(F).includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)"),"actual repaired coefficient provider");
  return {assembly_scalar_calls:7,actual_bound_column:3,low_reflected_index5_boundary_retained:true};
 });
 group("08 six correlated coefficient and carry cases",()=>{
  const M=doc("manual"),AI=doc("author_input");
  need(same(AI.coefficient_pairs,pairs),"six author coefficient pairs");
  need(same(M.correlated_cases.map(x=>({J:x.J,K:x.K})),pairs),"six reviewed cases");
  const lows=[[0,0,1,1,1],[0,0,1,1,1],[0,0,1,1,1],[0,0,1,1,1],[0,0,1,1,0],[0,0,1,1,0]];
  const backs=[[0,1,1,1,1],[0,1,1,1,0],[0,1,1,1,0],[0,1,1,1,1],[0,1,1,0,0],[0,1,1,0,1]];
  need(same(M.correlated_cases.map(x=>x.low1_to5),lows)&&same(M.correlated_cases.map(x=>x.back1_to5),backs),"all low/back ports");
  const t=norm(s);
  need(t.includes("Or.inl ⟨hOut3,hQ3,hBack4,hLow5,hTail⟩"),"four low-tail constructor");
  need(t.includes("Or.inr ⟨hOut3,hQ3,hBack4,hLow5,hTail⟩"),"two high-tail constructor");
  need(t.includes("rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ), hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ)] at hPorts"),"actual output correlations");
  return {zero_fourth_cases:4,nine_fourth_cases:2,all_tails_and_carries_correlated:true};
 });
 group("09 original defect and manual-only author history",()=>{
  const A=doc("author_review"),AI=doc("author_input"),R=doc("repair_inverse"),D=doc("defect");
  need(A.automated_source_comparison_invocations===0&&AI.source_comparison_invocations===0&&R.source_comparison_invocations===0,"author automated0 preserved");
  need(D.exact_counterexample.x===19&&D.exact_counterexample.c===2&&D.exact_counterexample.b===0,"original concrete counterexample");
  need(D.history.earlier_commentary.includes("all eight scalar lemmas"),"premature reviewer summary retained");
  need(body("defect_witness").includes("h 19 2 0 (by decide)"),"uncompiled Lean defect archival");
  need(doc("first").source_body===old&&doc("first").audit_body===a,"original first pair retained");
  need(!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b|^\s*#eval\b/m.test(s),"no selected proof hole/native evaluator");
  need(input.original_obligations_closed===0&&input.native_execution===0,"source-only open status");
  return {author_automated_invocations:0,defect_preserved:true,original_obligations:"all seven OPEN",native:0};
 });
 return {schema:"p196-J-six-K-independent436-checks-v1",source_only:true,invocation:1,
  selected_source:input.roles.source,selected_audit:input.roles.audit,
  observations:obs,total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass),
  native_execution:0,lean_execution:0,author_replay:0,ancestor_replay:0,inverse_enumeration:0,rank_propagation:0};
}
