function compareTwoPrefixGrowth437(I,U,P,AP){
 const observations=[];
 const add=(name,ok,details=null)=>observations.push({name,status:ok?"PASS":"FAIL",details});
 const norm=s=>s.replace(/\s+/g,"");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const recEq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const valid=w=>w&&typeof w.body==="string"&&recEq(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record);
 const decl=(s,n)=>{
  const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);
  if(!m)throw Error("missing theorem "+n);
  const t=s.slice(m.index),end=/\n(?=(?:private )?theorem |def |#print |end )/.exec(t);
  return t.slice(0,end?end.index:t.length).trim();
 };
 const zero=(s,n)=>{
  const d=decl(s,n),head=d.replace(new RegExp("^theorem "+n+"\\s*"),""),split=head.indexOf(":=");
  if(!head.startsWith(":")||split<1)throw Error("zero-argument boundary "+n);
  return {type:head.slice(1,split).trim(),proof:head.slice(split+2).trim()};
 };
 const nodes=s=>[...s.matchAll(/RankTree\.node\s+(\d+)\s+(\[[\d,\s]*\])\s+(\d+)/g)].map(m=>({key:Number(m[1]),word:JSON.parse(m[2]),rank:Number(m[3])}));
 try{
 const C=JSON.parse(I.core.input.body),F4=JSON.parse(I.fourth.input.body),F5=JSON.parse(I.fifth.input.body);
 const get=r=>C.pool[C.roles[r]],s=get("source").body,a=get("audit").body;
 const fs=get("fourth_source").body,fa=get("fourth_audit").body,vs=get("fifth_source").body,va=get("fifth_audit").body;
 const coreReview=JSON.parse(I.core.review.body),fourthReview=JSON.parse(get("fourth_review").body),fifthReview=JSON.parse(get("fifth_review").body);
 const map=JSON.parse(get("operand_map").body),history=JSON.parse(get("history").body);
 const S=JSON.parse(F5.off_cycle_projection.body);
 add("complete frozen input wrappers",Object.values(I.core).every(valid)&&Object.values(I.fourth).every(valid)&&Object.values(I.fifth).every(valid)&&valid(I.manual)&&valid(I.import_bridge)&&valid(I.declaration_parser)&&valid(I.audit_parser));
 add("complete direct core pool byte identities",Object.entries(C.pool).every(([k,w])=>valid(w)&&w.record.computed_git_blob===k),{bodies:Object.keys(C.pool).length});
 add("complete side direct body identities",[F4,F5].every(v=>Object.values(v).filter(w=>w&&typeof w==="object"&&typeof w.body==="string").every(valid)));
 add("six selected source audit pins",eq(["fourth_source","fourth_audit","fifth_source","fifth_audit","source","audit"].map(r=>get(r).record.computed_git_blob),["3f26609826ad5c5f8e7479529a12a0c3eb631659","d7e1679a87bd938e124685c680c1e755aee9fb0e","a1f90ac302aba47fe0876070e5c1445910fc7f86","83ec725dff4f41ee6adf75d42572688f494200a3","4fd935c178b93b202c543ae17c65ea1bd73014d8","61c73dcf24ba19f3eb6e74afe594f1cebe31923a"]));
 add("side sources and indexes agree with core input",F4.source.body===fs&&F4.audit.body===fa&&F5.source.body===vs&&F5.audit.body===va&&get("fourth_index").body===I.fourth.index.body&&get("fifth_index").body===I.fifth.index.body);
 add("fourth exact root and complete saved side rows",F4.saved_rows.length===3&&eq(F4.saved_rows.map(r=>[r.target,r.predecessors]),[
  [[5,7,12,9,4],[[2,13,15,14,1],[14,2,9,9,14]]],
  [[2,13,15,14,1],[[1,6,17,16,10]]],
  [[1,6,17,16,10],[]]
 ]));
 add("fourth two-node labels and stored pivot literals",eq(nodes(fs),[{key:2831590,word:[2,13,15,14,1],rank:1},{key:2654025,word:[1,6,17,16,10],rank:0}]));
 add("fifth exact root saved predecessor list",eq(S.root_row.target,[5,7,12,9,9])&&eq(S.root_row.predecessors,[[2,13,15,14,4],[2,13,15,14,9],[14,2,9,9,9]]));
 const expectedFifth=[{word:[2,13,15,14,4],rank:1,parents:[[1,6,17,16,11]]},{word:[1,6,17,16,11],rank:0,parents:[]},{word:[2,13,15,14,9],rank:1,parents:[[1,6,17,16,14]]},{word:[1,6,17,16,14],rank:0,parents:[]}];
 add("fifth saved four-row finite closure labels",S.finite_exit_rows.length===4&&expectedFifth.every(e=>S.finite_exit_rows.some(r=>eq(r.word,e.word)&&r.rank===e.rank&&eq(r.complete_row.predecessors,e.parents))),{new_rank_computations:0,new_inverse_calls:0});
 add("fifth four-node labels and stored pivot literals",eq(nodes(vs),[{key:2831593,word:[2,13,15,14,4],rank:1},{key:2654029,word:[1,6,17,16,14],rank:0},{key:2654026,word:[1,6,17,16,11],rank:0},{key:2831598,word:[2,13,15,14,9],rank:1}]));
 add("side constants preserve all root branch correlations",norm(fs).includes("defroot:Word:=[5,7,12,9,4]")&&norm(fs).includes("deffiniteParent:Word:=[2,13,15,14,1]")&&norm(fs).includes("defgrowingParent:Word:=[14,2,9,9,14]")&&norm(vs).includes("defroot:Word:=[5,7,12,9,9]")&&norm(vs).includes("deffiniteParents:ListWord:=[[2,13,15,14,4],[2,13,15,14,9]]")&&norm(vs).includes("defgrowingParent:Word:=[14,2,9,9,9]"));
 const sides=[
  {label:"fourth",source:fs,audit:fa,names:["exact_root_predecessors","checked_rows","checked_widths","parent_rank"]},
  {label:"fifth",source:vs,audit:va,names:["exact_root_predecessors","checked_rows","checked_widths","parent_ranks"]}
 ];
 const canonical=t=>norm(t.replaceAll("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.","EarlierFiveAncestryCuts."));
 for(const side of sides){
  const audits=AP(side.audit);
  add(side.label+" four literal zero-argument audits",audits.length===4&&audits.every((q,i)=>q.args.length===0&&q.header===""&&canonical(q.result)===canonical(zero(side.source,side.names[i]).type)&&norm(q.proof)===side.names[i]));
  add(side.label+" ordinary-decide proof source and four queries",(side.source.match(/^theorem /gm)||[]).length===4&&side.names.every(n=>["bydecide","byunfoldCheckedRowsdecide"].includes(norm(zero(side.source,n).proof)))&&(side.audit.match(/^#print axioms /gm)||[]).length===4&&!/\b(?:native_decide|sorry|unsafe)\b/.test(side.source));
 }
 add("existing checked-row/lookup/width interfaces held",get("prefix_certificate").body.includes("tree.All (fun p r => checkRow tree pred p r = true)")&&get("prefix_certificate").body.includes("else if w = p then some r else none")&&get("rank_transport").body.includes("def shortWidthConflict"));
 add("saved computation references unchanged without rerun",F4.result==="acdf41c521d35a9915bd6fd1cbf74cb6f2fee4ff"&&F5.saved_result==="acdf41c521d35a9915bd6fd1cbf74cb6f2fee4ff"&&F4.new_inverse_entries===0&&F5.new_inverse_entries===0&&S.new_inverse_evaluations===0);
 const cp=P(s,"two_earlier_prefixes_forced_growing"),ca=AP(a);
 const args=["n","t","hn","ht","c","b","M","K","hc","hb","hM","hWord"];
 add("exact full12 caller and complete direct-term audit",eq(cp.args,args)&&ca.length===1&&eq(ca[0].args,args)&&norm(cp.header)===norm(ca[0].header)&&norm(cp.result)===norm(ca[0].result)&&norm(ca[0].proof)===norm("P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing.two_earlier_prefixes_forced_growing "+args.join(" ")));
 add("public header retains exact clock and numeric seed conditions",norm(cp.header)===norm("(n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (c b : Nat → Nat) (M K : Nat) (hc : Canonical (orbit n (t - 1)) c M) (hb : Canonical (orbit n t) b K) (hM : 6 ≤ M) (hWord : wordPrefix (columnSum b K) 5 = [5,7,12,9,4] ∨ wordPrefix (columnSum b K) 5 = [5,7,12,9,9])"));
 add("core operand map matches full selected type",map.full_arguments===12&&eq(map.ordered_arguments,args)&&norm(map.literal_header)===norm(cp.header)&&norm(map.literal_result)===norm(cp.result));
 add("exact natural clock helpers and orbit recursion",norm(P(s,"clock_succ").type)===norm("(t : Nat) (ht : 3 ≤ t) : t - 1 + 1 = t")&&norm(P(s,"age_not_one").type)===norm("(t : Nat) (ht : 3 ≤ t) (h : t - 1 ≤ 1) : False")&&get("foundation").body.includes("| k + 1 => step (orbit n k)"));
 add("SAME canonical predecessor and child retained",cp.proof.includes("let q : Nat → Nat := columnSum c M")&&cp.proof.includes("let k : Nat → Nat := columnSum b K")&&cp.proof.includes("canonical_admissible (orbit n (t - 1)) c M hc")&&cp.proof.includes("canonical_admissible (orbit n t) b K hb")&&cp.proof.includes("have hbStep : Canonical (step (orbit n (t - 1))) b K := hbBefore"));
 add("representation and canonical equality API inlets exact",norm(cp.proof).includes(norm("representation_next (orbit n (t - 1)) c q M hc (fun _ _ => rfl)"))&&norm(cp.proof).includes(norm("canonical_columns_agree (step (orbit n (t - 1))) f b (nextWidth q M) K hf hbStep"))&&norm(get("canonical_provider").body).includes(norm("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i")));
 add("transport composes in correct orientation for every i<K",norm(cp.proof).includes(norm("have hMap (i : Nat) (hi : i < K) : nextColumns q M i = k i := (hrep i (by rw [hw]; exact hi)).symm.trans (hcols i (by rw [hw]; exact hi))"))&&norm(cp.result).includes(norm("∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i")));
 add("five-coordinate prefix membership uses exact bounded provider",norm(cp.proof).includes(norm("actual_mem_prefixPredecessors q M 5 hq (by decide) hM5"))&&norm(get("actual_prefix").body).includes(norm("(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"))&&["hMap 0 h0K","hMap 1 h1K","hMap 2 h2K","hMap 3 h3K","hMap 4 h4K"].every(x=>cp.proof.includes(x)));
 add("exact two root list rewrites and three finite exclusions",cp.proof.includes("rw [FourthEarlierPrefixPhaseExitCertificate.exact_root_predecessors] at hMem")&&cp.proof.includes("rw [FiveEarlierCyclePhaseExitCertificate.exact_root_predecessors] at hMem")&&(cp.proof.match(/False\.elim \(rank_one_impossible/g)||[]).length===3&&(cp.proof.match(/n t hn ht c M hc hM5 hr/g)||[]).length===3);
 const rankHelper=decl(s,"rank_one_impossible");
 add("rank1 bound applied at exact predecessor age without induction",norm(rankHelper).includes(norm("numeric_time_le_rank tree hrows hwidths n hn (t - 1) c M 1 hc hM hr"))&&rankHelper.includes("age_not_one t ht")&&!/\binduction\b/.test(rankHelper));
 add("rank transport contract supplies actual time bound",norm(get("rank_transport").body).includes(norm("(n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r")));
 add("list membership equality orientation matches branch proofs",get("list_lemmas").body.includes("a ∈ (b :: l) ↔ a = b ∨ a ∈ l")&&get("list_lemmas").body.includes("a ∈ [b] ↔ a = b")&&cp.proof.includes("simpa only [List.mem_cons,List.mem_singleton] using hMem"));
 add("correlated fourth/fifth growing rows retained",norm(cp.result).includes(norm("(columnSum b K 4 = 4 ∧ columnSum c M 4 = 14) ∨ (columnSum b K 4 = 9 ∧ columnSum c M 4 = 9)"))&&norm(cp.proof).includes(norm("prefix_five_fields q 14 2 9 9 14 hC"))&&norm(cp.proof).includes(norm("prefix_five_fields q 14 2 9 9 9 hC")));
 add("growth and K=M+1 orientation exact",norm(cp.proof).includes(norm("outer_large_overflow q M hq (by rw [hc0]; decide)"))&&norm(cp.proof).includes(norm("have hK : K = M + 1 := hw.symm.trans (by simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])"))&&norm(cp.proof).includes(norm("have hkNext : Admissible (M + 1) k := by rw [← hK]; exact hk")));
 add("short map restricts full SAME map only for imported carry calls",norm(cp.proof).includes(norm("have hShort (i : Nat) (hi : i < M) : nextColumns q M i = k i := hMap i (Nat.lt_of_lt_of_le hi hMK)")));
 add("exact14 and16 carry-seam operand calls",norm(cp.proof).includes(norm("growing_fourteen_child_back_zero q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb1 hb2 hb3 hShort"))&&norm(cp.proof).includes(norm("repeated_cycle_seam_impossible q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 hShort hOutNext")));
 add("reflected carry and output width equalities oriented correctly",norm(cp.proof).includes(norm("(congrArg (fun w => backCarry k w 3) hK).trans hPhase.2.2.2"))&&norm(cp.proof).includes(norm("(congrArg (fun w => nextColumns k w 3) hK).symm.trans hOut")));
 add("final conjunction keeps every imported carry and common field",norm(cp.proof).endsWith(norm("exact ⟨hGrow,hK,hMap,hc0,hc1,hc2,hc3,hLast,hPhase.2.1,hPhase.2.2.1,hBack,hNoClosing⟩"))&&norm(cp.result).endsWith(norm("carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧ backCarry (columnSum b K) K 3 = 0 ∧ nextColumns (columnSum b K) K 3 ≠ 0")));
 add("canonical provider import bridge held",get("rank_transport").body.startsWith("import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts")&&I.import_bridge.record.computed_git_blob==="4ad181210a22a582df372aa97ce070e52e7c52a6"&&I.import_bridge.body.includes("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction")&&get("canonical_provider").record.computed_git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6"&&get("actual_prefix").body.startsWith("import P196.Foundations.LychrelDigitSums"));
 add("closed finite32 and carry38 reused without invoking them",valid(I.reused_finite32.index)&&valid(I.reused_finite32.review)&&I.reused_finite32.index.record.computed_git_blob==="4652020929da741f81040395457145631d6d5490"&&I.reused_finite32.invocations===0&&valid(I.reused_carry38.index)&&valid(I.reused_carry38.review)&&I.reused_carry38.index.record.computed_git_blob==="43ef423a7d784714c25ba18a1f71b36e03ea0bf4"&&I.reused_carry38.invocations===0);
 const ci=JSON.parse(get("inverse").body);
 add("core complete reversible two-file creation",ci.pairs===2&&ci.stages_count===2&&ci.positions===2&&ci.pooled_bodies===3&&ci.stages.every(st=>valid(ci.bodies[st.before])&&valid(ci.bodies[st.after])&&ci.bodies[st.before].body===""&&st.span.start===0&&st.span.from===""&&st.span.to===ci.bodies[st.after].body)&&eq(ci.stages.map(st=>st.after),[get("source").record.computed_git_blob,get("audit").record.computed_git_blob]));
 for(const side of ["fourth","fifth"]){
  const inv=JSON.parse(I[side].inverse.body);
  add(side+" complete reversible two-file creation",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.pairs.every(p=>valid(p.before)&&valid(p.after)&&p.before.body==="")&&eq(inv.pairs.map(p=>p.after.record.computed_git_blob),[get(side+"_source").record.computed_git_blob,get(side+"_audit").record.computed_git_blob]));
 }
 add("core footprint and native-pending source status", (s.match(/^private theorem /gm)||[]).length===5&&(s.match(/^theorem /gm)||[]).length===1&&!/\b(?:omega|induction|native_decide|sorry)\b/.test(cp.proof)&&s.includes("SOURCE_ONLY_UNCOMPILED"));
 add("original author and preparation histories retained",coreReview.comparison_summary.total===12&&coreReview.comparison_summary.passed===12&&coreReview.comparison_summary.whole_replays===0&&history.selected_changes===0&&history.preparation.length===4&&fourthReview.operations.new_inverse_entries===0&&fifthReview.operations.new_inverse===0&&typeof fifthReview.history==="string");
 const manual=JSON.parse(I.manual.body);
 add("independent manual scope and operations frozen",manual.topics.length===24&&manual.status==="MANUAL_SOURCE_DATA_API_REVIEW_COMPLETE_NO_CONCRETE_BLOCKER_UNCOMPILED"&&I.preparation.length===1&&Object.values(I.operations).every(v=>v===0));
 }catch(e){observations.push({name:"independent checker execution",status:"ERROR",details:String(e)});}
 const passed=observations.filter(x=>x.status==="PASS").length;
 return {schema:"p196.two-prefix-side-certificates-and-growth.independent437.checks.v1",status:passed===observations.length?"PASS":"FAIL_OR_ERROR",observations,counts:{total:observations.length,passed,failed:observations.filter(x=>x.status==="FAIL").length,errors:observations.filter(x=>x.status==="ERROR").length},operations:{author_replay:0,ancestor_replay:0,finite_inverse_replay:0,rank_replay:0,native:0,ref_changes:0},qualification:"Static new-source/data/API comparison; no target theorem, ordinary-decide certificate, inverse, rank propagation or native execution."};
}
