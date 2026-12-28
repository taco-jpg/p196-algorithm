function compareLocalCycleConsequences437(I,U,P,AP){
 const observations=[];
 const add=(name,ok,details=null)=>observations.push({name,status:ok?"PASS":"FAIL",details});
 const norm=s=>s.replace(/\s+/g,"");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const sameRecord=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const valid=w=>w&&typeof w.body==="string"&&sameRecord(id(w),w.record);
 const decl=(s,n)=>{
   const re=new RegExp("^(?:private )?theorem "+n+"\\b","m"),m=re.exec(s);
   if(!m)throw Error("missing declaration "+n);
   const tail=s.slice(m.index),end=/\n(?=(?:private )?theorem |def |#print |end )/.exec(tail);
   return tail.slice(0,end?end.index:tail.length).trim();
 };
 try{
 const A=JSON.parse(I.a.input.body),B=JSON.parse(I.b.input.body);
 const ar=JSON.parse(I.a.review.body),br=JSON.parse(I.b.review.body);
 const ah=JSON.parse(I.a.history.body),ai=JSON.parse(A.pool[A.roles.inverse].body),bi=JSON.parse(I.b.inverse.body);
 const as=A.pool[A.roles.source],aa=A.pool[A.roles.audit],bs=B.source,ba=B.audit;
 add("complete immutable independent input wrappers",Object.values(I.a).every(valid)&&Object.values(I.b).every(valid)&&valid(I.manual)&&valid(I.declaration_parser)&&valid(I.audit_parser));
 add("complete no-rank source pool identities",Object.entries(A.pool).every(([k,w])=>valid(w)&&w.record.computed_git_blob===k),{bodies:Object.keys(A.pool).length});
 const bw=Object.values(B).filter(x=>x&&typeof x==="object"&&typeof x.body==="string");
 add("complete carry direct body identities",bw.every(valid),{bodies:bw.length});
 add("four selected immutable source audit pins",eq([as.record.computed_git_blob,aa.record.computed_git_blob,bs.record.computed_git_blob,ba.record.computed_git_blob],["98905fa8222cf17ab621313342df277a77c2e3e9","2b4be529697547ca4db7cc8f55731c4ed8e66fca","140ab9c26e9015518d36de5504cf2dfed425585d","7cfaeff5fcd1af7149d54319858bb6e36bdab245"]));
 add("closed finite32 peer reused without replay",valid(I.reused_finite32.index)&&valid(I.reused_finite32.review)&&I.reused_finite32.index.record.computed_git_blob==="4652020929da741f81040395457145631d6d5490"&&I.reused_finite32.review.record.computed_git_blob==="1fb35afa99dbe00a95429f611a6a021ca92d739d"&&I.reused_finite32.invocations_in_this_task===0);
 const ap=P(as.body,"checked_local_cycle_no_rank"),axa=AP(aa.body);
 add("no-rank exact full2 public type",eq(ap.args,["tree","checked"])&&norm(ap.type)===norm("(tree : RankTree) (checked : CheckedRows tree prefixPredecessors) : lookup tree [5,7,12,9,9]=none"));
 add("no-rank full2 imported audit",axa.length===1&&norm(axa[0].header)===norm(ap.header)&&norm(axa[0].result)===norm(ap.result)&&norm(axa[0].proof)===norm("by exact P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank.checked_local_cycle_no_rank tree checked"));
 const positive=decl(as.body,"positive_closed_path_absent");
 add("generic positive-path argument reuses rank theorem",positive.includes("backPath_rank checked complete path hLookup")&&positive.includes("Option.some.inj (hs.symm.trans hLookup)")&&positive.includes("subst s")&&positive.includes("(hn : 0<n)")&&!/\binduction\b/.test(positive));
 add("saved edge theorem bridge preserves direction",norm(ap.proof).includes(norm("exact List.contains_iff.mp ((List.all_eq_true.mp checked_local_cycle_edges) (p,q) hEdge)"))&&norm(ap.proof).includes(norm("(fun p q : Word => (p,q) ∈ localCycleEdges) checked complete 17 [5,7,12,9,9] recorded_cycle_path (Nat.zero_lt_succ 16)")));
 const path=decl(as.body,"recorded_cycle_path");
 const steps=[...path.matchAll(/BackPath\.step\s+\(p\s*:=\s*(\[[\d,\s]*\])\)\s+\(q\s*:=\s*(\[[\d,\s]*\])\)\s+\(n\s*:=\s*(\d+)\)/g)].map(m=>({p:JSON.parse(m[1]),q:JSON.parse(m[2]),n:Number(m[3])}));
 const parent=A.pool[A.roles.parent_source].body;
 const edgeStart=parent.indexOf("def localCycleEdges"),edgeEnd=parent.indexOf("theorem checked_local_cycle_edges",edgeStart);
 if(edgeStart<0||edgeEnd<edgeStart)throw Error("saved edge declaration boundary");
 const edgeText=parent.slice(edgeStart,edgeEnd);
 const edges=[...edgeText.matchAll(/\(\s*(\[[\d,\s]*\])\s*,\s*(\[[\d,\s]*\])\s*\)/g)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
 const pathSegments=path.split("BackPath.step").slice(1);
 add("new17-constructor path uses literal saved edges and suffix lengths",steps.length===17&&edges.length===17&&steps.every((s,i)=>eq([s.p,s.q],edges[i])&&s.n===16-i),{new_path_steps:steps.length,saved_edges_read:edges.length,inverse_calls:0});
 add("structural list memberships select each saved edge once",pathSegments.length===17&&pathSegments.every((s,i)=>(s.match(/List\.Mem\.tail/g)||[]).length===i&&(s.match(/List\.Mem\.head/g)||[]).length===1));
 add("new path closes at exact root",path.includes("17 [5,7,12,9,9] [5,7,12,9,9]")&&path.includes("BackPath.refl [5,7,12,9,9]")&&eq(steps[0].p,steps[16].q));
 const pc=A.pool[A.roles.prefix_certificate].body,lb=A.pool[A.roles.lean_list_basic].body,ll=A.pool[A.roles.lean_list_lemmas].body;
 add("existing rank interface matches generic use",pc.includes("(path : BackPath R n p z)")&&pc.includes("∃ s, lookup tree z = some s ∧ n + s ≤ r")&&pc.includes("R p q → BackPath R n q z → BackPath R (n + 1) p z"));
 add("exact imported List constructor and Boolean bridge APIs",lb.includes("| head (as : List α)")&&lb.includes("| tail (b : α) {as : List α}")&&ll.includes("theorem all_eq_true")&&ll.includes("l.all p = true ↔ ∀ x, x ∈ l → p x")&&ll.includes("as.contains a = true ↔ a ∈ as"));
 add("no-rank scope and proof footprint",/^import P196\.Direct196Nongrowth\.FiveEarlierPrefixFreshCertificates\n/.test(as.body)&&(as.body.match(/^private theorem /gm)||[]).length===2&&(as.body.match(/^theorem /gm)||[]).length===1&&!/\b(?:native_decide|sorry|unsafe|partial)\b/.test(as.body)&&!/\b(?:omega|decide)\b/.test(ap.proof));
 const names=["pair_prefix_carry_profile","closing_zero_forces_reflected_ones","growing_fourteen_child_back_zero","repeated_cycle_seam_impossible"];
 const expectedArgs=[["q","N","hq","hN","h0","h1","h2","h3"],["q","N","hq","hN","h0","h1","h2","h3","h4","hOut"],["m","k","N","hm","hk","hN","hM0","hM1","hM2","hM3","hK1","hK2","hK3","hMap"],["m","k","N","hm","hk","hN","hM0","hM1","hM2","hM3","hK0","hK1","hK2","hK3","hMap","hOut"]];
 const bp=names.map(n=>P(bs.body,n)),bxa=AP(ba.body);
 add("carry exact four public declarations and audits",(bs.body.match(/^theorem /gm)||[]).length===4&&bxa.length===4&&eq(bp.map(d=>d.args.length),[8,10,14,16]));
 for(let j=0;j<4;j++){
  add("carry "+names[j]+" complete header/result/operand audit",eq(bp[j].args,expectedArgs[j])&&norm(bp[j].header)===norm(bxa[j].header)&&norm(bp[j].result)===norm(bxa[j].result)&&norm(bxa[j].proof)===norm("by exact P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase."+names[j]+" "+expectedArgs[j].join(" ")));
 }
 add("three admitted ray adapters copied literally",["back_bit","back_step","growing_balance"].every(n=>decl(bs.body,n)===decl(B.ray_source.body,n)));
 const ng=decl(bs.body,"nongrowing_balance");
 add("new nongrowing adapter preserves exact reflected indices",ng.includes("next_column_no_overflow q L i hi ha.2.2.2.1 hZero")&&ng.includes("L - (i + 1) = L - 1 - i")&&norm(ng).includes(norm("nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) = 2 * q i + carry q i + backCarry q L (i + 1)")));
 const helperTypes={
  nine_step:"(b : Nat) (hb : b ≤ 1) : (9+b)/10=b",
  four_step:"(b : Nat) (hb : b ≤ 1) : (4+b)/10=0",
  first_back:"(b : Nat) (h : 7+10*(0+1)=2+14+1+b) : b=0",
  second_back:"(b : Nat) (h : 12+10*(0+0)=9+2+0+b) : b=1",
  third_back:"(b : Nat) (h : 9+10*(0+1)=9+9+0+b) : b=1",
  bit_zero:"(b : Nat) (hb : b ≤ 1) (hne : b ≠ 1) : b=0",
  closing_bits:"(b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) (h : 0+10*(1+b)=2*9+1+c) : b=1 ∧ c=1",
  seam_false:"(b : Nat) (h : 0+10*(1+0)=2*9+1+b) : False"
 };
 add("eight scalar statements match independent manual assessments",Object.entries(helperTypes).every(([n,t])=>{const d=P(bs.body,n);return norm(d.type)===norm(t)&&norm(d.proof)==="byomega";}),{helpers:8,numeric_model_invocations:0});
 add("prefix result retains the free reflected bit for coefficient9",norm(bp[0].result).includes(norm("q 4=9 → carry q 5=1 ∧ backCarry q N 3=backCarry q N 4 ∧ backCarry q N 4=backCarry q N 5"))&&norm(bp[0].result).includes(norm("q 4=4 → carry q 5=0 ∧ backCarry q N 3=0 ∧ backCarry q N 4=0")));
 add("closing equation uses current lows and next reflected bit",norm(bp[1].proof).includes(norm("rw [hOut,h3,hp.1,hp.2.1] at he"))&&norm(bp[1].proof).includes(norm("closing_bits (backCarry q N 3) (backCarry q N 4) (back_bit q N 3 hq) (back_bit q N 4 hq) he"))&&bp[1].proof.includes("hb45.symm.trans hb4"));
 add("first-edge map domains and ordinary carry sequence explicit",["hMap 1 h1N","hMap 2 h2N","hMap 3 h3N","carry m 1=1","carry m 2=0","carry m 3=0","carry m 4=0"].every(x=>bp[2].proof.includes(x))&&bp[2].header.includes("(hN : 4≤N)"));
 const rp=P(B.ray_source.body,"growing_matched_nine_ray_impossible");
 const rayCall="m k N 3 hm hk hg hMap h3N hM3 hK3 hl3 hb3 hkOne";
 add("exact accepted full14 ray call and coefficient/carry inlets",rp.args.length===14&&norm(bp[2].proof).includes(norm("GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible "+rayCall))&&norm(rp.header).includes(norm("(hm : Admissible N m) (hk : Admissible (N + 1) k)"))&&norm(rp.header).includes(norm("(hMap : ∀ r, r < N → nextColumns m N r = k r)")));
 const adm=JSON.parse(B.ray_admission.body),ac=adm.accepted_context;
 add("accepted ray/source/audit/canonical-provider identity join",sameRecord(ac["P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.lean"],B.ray_source.record)&&sameRecord(ac["ImportedAudits/HighRay02.lean"],B.ray_audit.record)&&sameRecord(ac["P196/Foundations/LychrelDigitSums.lean"],B.foundation.record)&&adm.full_statements.some(x=>x.endpoint==="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible"&&x.explicit_arguments===14&&norm(x.public_header.replace(/^theorem\s+\S+\s*/,""))===norm(rp.type)));
 add("seam uses SAME k and exact output3 assumption",norm(bp[3].header).includes(norm("(hk : Admissible (N+1) k)"))&&norm(bp[3].header).includes(norm("(hMap : ∀ r, r<N → nextColumns m N r=k r) (hOut : nextColumns k (N+1) 3=0)"))&&norm(bp[3].proof).includes(norm("rw [hOut,hl4,hp.2.2.2,hK3,hl3] at he"))&&norm(bp[3].proof).includes(norm("exact seam_false (backCarry k (N+1) 4) he")));
 add("carry source retains only stated domain bounds",bp[0].header.includes("(hN : 5≤N)")&&bp[1].header.includes("(hN : 5≤N)")&&bp[2].header.includes("(hN : 4≤N)")&&bp[3].header.includes("(hN : 4≤N)")&&!bp[3].header.includes("k 4")&&bp[3].proof.includes("Nat.lt_trans h3N (Nat.lt_succ_self N)"));
 add("carry no new induction or public omega",bp.every(d=>!/\b(?:omega|induction|native_decide|sorry)\b/.test(d.proof))&&(bs.body.match(/^private theorem /gm)||[]).length===12&&/^import P196\.Direct196Nongrowth\.GrowingMatchedNineFiniteRay\n/.test(bs.body));
 const f=B.foundation.body;
 add("exact canonical outer and reflected API contracts held",f.includes("(hsmall : q 0 ≤ 8) : carry q L=0")&&f.includes("(hlarge : 10 ≤ q 0) : carry q L = 1")&&f.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")&&f.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) ="));
 add("complete no-rank reversible two-file creation",ai.pairs.length===2&&ai.pairs.every(p=>p.offset===0&&p.removed===""&&ai.pool[p.before].body===""&&ai.pool[p.after].body===p.inserted&&valid(ai.pool[p.before])&&valid(ai.pool[p.after]))&&eq(ai.pairs.map(p=>p.after),[as.record.computed_git_blob,aa.record.computed_git_blob]));
 add("complete carry reversible two-file creation",bi.pairs.length===2&&bi.pairs.every(p=>valid(p.before)&&valid(p.after)&&p.before.body==="")&&eq(bi.pairs.map(p=>p.after.record.computed_git_blob),[bs.record.computed_git_blob,ba.record.computed_git_blob])&&bi.counts.stages===2&&bi.counts.positions===2);
 add("no-rank author first-failure history retained",ar.source_review.first_observations===35&&ar.source_review.first_passed===34&&ar.source_review.first_failed===1&&ar.source_review.focused_passed===1&&ar.source_review.corrected_whole_invocations===0&&ah.first_pass_claim===false&&ah.source_corrections===0&&ah.audit_corrections===0);
 add("carry author manual-only preparation history retained",br.history.executed_source_comparisons===0&&br.history.preparation_calls_aborted_before_dispatch===4&&br.history.source_or_audit_changes===0);
 const manual=JSON.parse(I.manual.body);
 add("independent manual review and scope limitations frozen",manual.topics.length===20&&manual.status==="MANUAL_SOURCE_API_REVIEW_COMPLETE_NO_CONCRETE_BLOCKER_UNCOMPILED"&&manual.scope_limits.length===3&&manual.authorship.includes("previously reviewed"));
 add("independent operations exclude all forbidden replays",Object.values(I.operations).every(v=>v===0)&&I.preparation.length===3&&I.scope.reviewer===437);
 }catch(e){observations.push({name:"independent checker execution",status:"ERROR",details:String(e)});}
 const passed=observations.filter(x=>x.status==="PASS").length;
 return {schema:"p196.local-cycle-consequences.independent437.checks.v1",status:passed===observations.length?"PASS":"FAIL_OR_ERROR",observations,counts:{total:observations.length,passed,failed:observations.filter(x=>x.status==="FAIL").length,errors:observations.filter(x=>x.status==="ERROR").length},scope:"New source/API and byte comparisons only; no target proof, inverse, rank, edge certificate or native execution",native:0,author_replay:0,ancestor_replay:0,prefix_enumeration:0,rank_computation:0,edge_replay:0};
}
