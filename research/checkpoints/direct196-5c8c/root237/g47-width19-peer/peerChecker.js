return function peer(D,H) {
  const checks=[], ck=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const I=JSON.parse(D.author_inputs), p=JSON.parse(I.plan), old=JSON.parse(I.build.parent_plan);
  const s=I.build.source,f=I.build.full,a=I.build.imported,c=JSON.parse(I.build.contracts)[0];
  const module="P196.Direct196Overflow.COneAOneG47WidthNineteen";
  const historyModule="P196.Direct196Overflow.COneAOneG47PairedHistory";
  const selected={
   source:"2c2a2b7e48ad30457645fa3aa11118755f4c07aa",
   full:"3e3d41983967912d6ade43e17723407efc4d1ca1",
   imported:"1db14e46a336a642171a5b1874747883cfd42b07",
   contracts:"da8b76a60fb633a800a6277a7741f45612ed2bbc",
   plan:"20accd3850eae56ee08daadd70d22c1bc58a56bd"
  };
  for(const k of ["source","full","imported","contracts"]) ck("selected body "+k,H.pin(I.build[k]).git_blob===selected[k]&&eq(H.pin(I.build[k]),I.expected[k]));
  ck("selected plan",H.pin(I.plan).git_blob===selected.plan&&eq(H.pin(I.plan),I.expected.plan));
  ck("source-only selected status",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
  ck("exact old history plan",H.pin(I.build.parent_plan).git_blob==="cbb55401ca0d521b4f2437e1fdc23f3e5ca1c7c4");
  ck("exact old whole history source",H.pin(I.old_history_source).git_blob==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0");
  ck("exact original Foundation",H.pin(D.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("exact original canonical uniqueness source",H.pin(D.canonical_unique).git_blob==="0d9ed78cb9e12252b4e6564e61e362d4a36b5f81");
  ck("original admissibility symmetry and even center",D.foundation.includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧")&&D.foundation.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  ck("original canonical_admissible type",D.foundation.includes("(hc : Canonical n d L) : Admissible L (columnSum d L)"));
  ck("original numeric width bounds",D.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
  ck("original canonical uniqueness type",D.canonical_unique.includes("(hd : Canonical n d L) (he : Canonical n e W) :\n    L = W ∧"));
  ck("only supplied-history premise",c.header==="(t n H J : Nat) (d h j : Nat → Nat)\n    (history : G47PairedHistoryAt t n H J d h j) :\n    G47PairedHistoryAt t n H J d h j ∧ 19≤n ∧ 31≤t");
  ck("single public theorem named exactly",c.kind==="theorem"&&c.name===module.slice(5)+".actual_g47_width_clock"&&c.arguments==="t n H J d h j history"&&(s.match(/^theorem /gm)||[]).length===1);
  ck("complete supplied history returned",s.includes("have observed := history")&&s.includes("exact ⟨history,strongerRoom,strongerClock⟩"));
  ck("history destructuring matches first23 fields",s.includes("⟨canG,canH,canJ,nextH,nextJ,mapH,mapJ,headG,room,clock,headH,\n      zeroH,exactH,oneJ,exactJ,j0,jSixCuts,jSeven,jEight,hSeven,hEight,\n      gSeven,gEight,remaining⟩"));
  ck("history exact widths retained",I.old_history_source.includes("carry (columnSum h H) H=0 ∧ H=n ∧")&&I.old_history_source.includes("carry (columnSum j J) J=1 ∧ J+1=H ∧"));
  ck("history original row values retained",I.old_history_source.includes("wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11] ∧")&&I.old_history_source.includes("columnSum j J 7=1 ∧ columnSum j J 8=9 ∧")&&I.old_history_source.includes("columnSum d n 7=16 ∧ columnSum d n 8=2 ∧"));
  ck("both J6 branches inherited",I.old_history_source.includes("((columnSum j J 6=6 ∧ carry (columnSum j J) 7=0) ∨\n   (columnSum j J 6=15 ∧ carry (columnSum j J) 7=1))"));
  const widths=[
   [13,"adG.2.2.2.1 4","n-1-4=8 by omega,gFour,gEight"],
   [14,"adG.2.2.2.1 5","n-1-5=8 by omega,gFive,gEight"],
   [15,"adJ.2.2.2.1 6","J-1-6=7 by omega,jSeven"],
   [16,"adG.2.2.2.1 7","n-1-7=8 by omega,gSeven,gEight"],
   [17,"adJ.2.2.2.1 7","J-1-7=8 by omega,jSeven,jEight"],
   [18,"adJ.2.2.2.2 8 (by omega) (by omega)","rw [jEight] at center"]
  ];
  for(const [w,x,y] of widths)ck("own-row reflection or center at n="+w,s.includes(x)&&s.includes(y));
  ck("exhaustive six widths from inherited13",s.includes("n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18")&&I.old_history_source.includes("13≤n ∧ 19≤t ∧"));
  ck("both J6 cases closed explicitly",s.includes("rcases jSixCuts with ⟨six,_⟩ | ⟨fifteen,_⟩ <;> omega"));
  ck("actual numeric transport on SAME canG",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("canonical_unique canG canU"));
  ck("no extra arithmetic domain or caller room",!c.header.includes("Canonical")&&!c.header.includes("≤t)")&&!c.header.includes("≤n)"));
  ck("exact full instantiated theorem type",f.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
  ck("exact imported query pair",a==="import "+module+"\n#check "+c.name+"\n#print axioms "+c.name+"\n");
  ck("source full and imported event counts",eq(p.ordered_native_events,[1,0,2,1])&&(s.match(/^#print axioms /gm)||[]).length===1&&(f.match(/^#print axioms /gm)||[]).length===1);
  ck("no proof escape or native computation",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s)&&!/#eval|prefixPredecessors|previous_raw|previous_filtered/.test(s));
  for(const [m,r]of Object.entries(old.providers))ck("literal inherited provider "+m,eq(p.providers[m],r));
  const expectedRows=["f65ebd4ddf03d5a42c1533881bc376073e9dd720","62df76b06da786842cf4010f39dd5f88829e695e"];
  for(let i=0;i<I.build.qualified_rows.length;i++){
   const body=I.build.qualified_rows[i],r=JSON.parse(body),prior=old.pending_providers[r.module];
   ck("original accepted row "+r.module,H.pin(body).git_blob===expectedRows[i]&&eq(p.providers[r.module],r)&&r.authority.provider_replay_allowed===false);
   ck("accepted promotion preserves source and API "+r.module,["module","imports","source","audit","imported_audit","query_names","contracts","theorem_endpoints","definition_endpoints","full_theorem_count","predicate_bodies"].every(k=>eq(r[k],prior[k])));
  }
  ck("only history remains pending",eq(Object.keys(p.pending_providers),[historyModule])&&eq(p.pending_providers[historyModule],old.targets[0]));
  ck("target exact type metadata",p.targets[0].module===module&&eq(p.targets[0].contracts,[c])&&p.targets[0].full_theorem_count===1&&p.targets[0].predicate_bodies===0);
  const rows={...p.providers,...p.pending_providers,[module]:p.targets[0]}, order=new Map(p.topological_order.map((m,i)=>[m,i]));
  ck("literal graph rows",Object.entries(rows).every(([m,r])=>eq(p.graph[m],r.imports)));
  ck("no unknown imports",Object.values(p.graph).flat().every(m=>rows[m]||p.standard_roots.includes(m)));
  const seen=new Set();function visit(m){if(seen.has(m)||p.standard_roots.includes(m))return;if(!rows[m])throw Error(m);seen.add(m);for(const d of p.graph[m])visit(d);}visit(module);
  ck("complete reachable closure",seen.size===89&&seen.size===Object.keys(rows).length);
  ck("strict topological dependencies",Object.entries(p.graph).every(([m,ds])=>ds.every(d=>!rows[d]||order.get(d)<order.get(m)))&&order.size===89);
  ck("counts83+4+1+target",p.original_provider_count===83&&p.accepted_followon_provider_count===4&&p.provider_count===87&&p.pending_provider_count===1&&p.node_count===89&&p.reachable_node_count===89);
  ck("153 original import edges",Object.values(p.graph).reduce((n,ds)=>n+ds.filter(d=>rows[d]).length,0)===153&&p.project_import_edges===153);
  const author=new Function(D.author_checker)()(I,H), literal=JSON.stringify(author,null,2)+"\n";
  ck("author116 exact static reproduction",author.checks===116&&author.failed.length===0&&literal===D.author_result&&H.pin(literal).git_blob==="61e5e0d90cfb5a6c60555b993103c0b5d3ef60cb");
  return {schema:"P196_G47_WIDTH19_DISTINCT_PEER_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FINDING",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,author_static_reproduced:116,native_calls:0,provider_replays:0,inverse_calls:0};
};
