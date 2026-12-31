return function checkPacket(I) {
 const H=new Function(I.utilities.hash)(),D=new Function("return "+I.utilities.declaration)();
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pe=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>s.replace(/\s+/g," ").trim();
 const exact=(n,x)=>ck("whole identity "+n,pe(H.pin(x.body),x.pin));
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 const prints=s=>Array.from(s.matchAll(/^#print axioms\s+([^\n]+)/gm),x=>x[1].trim());
 const bodyOf=d=>d.slice(d.indexOf(":=")+2).trim();
 const P=JSON.parse(I.plan.body),U=JSON.parse(I.original_authority_union.body),parents=I.source_plan_bases.map(x=>JSON.parse(x.body));
 const allRows={...P.providers,...Object.fromEntries(P.pending_providers.map(x=>[x.module,x])),...Object.fromEntries(P.targets.map(x=>[x.module,x]))};
 for(const k of ["plan","original_authority_union","original_authority_map","original_core","preentry_correction","definition_inverse"])exact(k,I[k]);
 I.source_plan_bases.forEach((x,i)=>exact("source plan basis "+i,x));
 I.suppliers.forEach(x=>exact("complete supplier "+x.module,x));
 I.apis.forEach(x=>ck("whole consulted API "+x.module+"."+x.name,D(I.suppliers.find(s=>s.module===x.module).body,x.name)===x.body));
 for(let j=0;j<I.modules.length;j++){
  const m=I.modules[j],T=P.targets.find(t=>t.module===m.module),C=JSON.parse(m.contracts.body),S=m.source.body,F=m.full.body,M=m.imported.body;
  for(const k of ["source","full","imported","contracts"])exact(m.module+" "+k,m[k]);
  ck("selected source row "+m.module,pe(T.source,m.source.pin));
  ck("selected audit row "+m.module,pe(T.audit,m.full.pin)&&pe(T.imported_audit,m.imported.pin));
  ck("selected imports "+m.module,eq(imports(S),T.imports));
  ck("explicit source-only "+m.module,T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
  ck("no admitted proof "+m.module,!/\bsorry\b|\badmit\b|^axiom /m.test(S));
  const expected=[...C.public_theorems.map(t=>t.name),...C.definitions.map(d=>d.name)];
  ck("source queries "+m.module,eq(prints(S),expected));
  ck("full queries "+m.module,eq(prints(F),expected));
  ck("imported queries "+m.module,eq(prints(M),expected));
  ck("stage counts "+m.module,eq(C.stage_query_counts,[expected.length,0,expected.length,expected.length]));
  ck("full import "+m.module,F.startsWith("import "+m.module+"\n"));
  ck("imported import "+m.module,M.startsWith("import "+m.module+"\n"));
  const ex=F.split(/^example\b/m).slice(1);
  ck("full assertion counts "+m.module,ex.length===C.public_theorems.length+C.definitions.length);
  for(let i=0;i<C.public_theorems.length;i++){
   const t=C.public_theorems[i],short=t.name.split(".").pop(),decl=D(S,short);
   const type=decl.slice(decl.indexOf(short)+short.length,decl.indexOf(":=")).trim();
   ck("literal theorem type "+t.name,norm(type)===norm(t.type));
   ck("literal full theorem "+t.name,norm(ex[i].slice(0,ex[i].indexOf(":=")))===norm(t.type));
   ck("ordered full application "+t.name,ex[i].includes(t.name+" "+t.arguments.join(" ")));
  }
  for(const d of C.definitions){
   const short=d.name.split(".").pop(),decl=D(S,short),body=bodyOf(decl);
   ck("expanded predicate body "+d.name,body===d.body);
   ck("expanded predicate identity "+d.name,pe(H.pin(body),d.body_pin));
   ck("full predicate rfl "+d.name,norm(F).includes(norm("("+body+") := rfl")));
   ck("no helper contamination "+d.name,!/^private theorem /m.test(body));
  }
 }
 const core=I.modules[0],thin=I.modules[1],CS=core.source.body,TS=thin.source.body;
 const delta=JSON.parse(I.preentry_correction.body);
 ck("one exact preentry forward",I.original_core.body.split(delta.from).length===2&&I.original_core.body.replace(delta.from,delta.to)===CS);
 ck("one exact preentry inverse",CS.split(delta.to).length===2&&CS.replace(delta.to,delta.from)===I.original_core.body);
 ck("preentry does not change public types",JSON.parse(core.contracts.body).public_theorems.every(t=>norm(D(I.original_core.body,t.name.split(".").pop()).split(":=")[0])===norm(D(CS,t.name.split(".").pop()).split(":=")[0])));
 ck("preentry predicate literal",bodyOf(D(I.original_core.body,"OneZeroFifteenTenFourteenGrowingAt"))===bodyOf(D(CS,"OneZeroFifteenTenFourteenGrowingAt")));
 ck("preentry no native failure",delta.native_actions===0&&delta.mathematical_claim_changed===false);
 const old=I.suppliers.find(s=>s.module==="P196.Direct196Overflow.BFifteenZeroSixEightSixthReturn").body;
 const oldBody=bodyOf(D(old,"FifteenZeroSixEightSixthHistoryAt"));
 const newBody=bodyOf(D(TS,"FifteenZeroSixEightFifthEighteenHistoryAt"));
 const inv=JSON.parse(I.definition_inverse.body);
 ck("old predicate exact pin",pe(H.pin(oldBody),inv.original_body));
 ck("new predicate exact pin",pe(H.pin(newBody),inv.selected_body));
 ck("same-witness extension forward",oldBody.split(inv.old_end).length===2&&oldBody.replace(inv.old_end,inv.new_end)===newBody);
 ck("same-witness extension inverse",newBody.split(inv.new_end).length===2&&newBody.replace(inv.new_end,inv.old_end)===oldBody);
 ck("only one inner new refinement",newBody.split("BOneZeroFifteenTenFourteenGrowingReturn.OneZeroFifteenTenFourteenGrowingAt").length===2);
 ck("a1 window retained literally",newBody.includes("(a=1 → 1≤columnSum r5 R 5 ∧\n      (columnSum r5 R 5≤4 ∨ columnSum r5 R 5=9))"));
 const oldPublic=D(old,"actual_fifteen_zero_six_eight_sixth_history"),newPublic=D(TS,"actual_fifteen_zero_six_eight_fifth_eighteen_history");
 const premise=s=>s.slice(s.indexOf("(t n u"),s.indexOf(" :\n"));
 ck("original actual public premises literal",norm(premise(oldPublic))===norm(premise(newPublic)));
 ck("same r6 argument",TS.includes("(t-6) R (columnSum r5 R 5) r6 roomR small can6 head6"));
 ck("old r6 all fields retained in extension",TS.includes("exact ⟨r6,can6,ad6,next6,map6,mode6,head6,low65,far65,low66,far66,growing⟩"));
 ck("explicit old-history projection",TS.includes("exact ⟨r6,can6,ad6,next6,map6,mode6,head6,low65,far65,low66,far66⟩"));
 ck("old actual theorem called once",TS.split("BFifteenZeroSixEightSixthReturn.actual_fifteen_zero_six_eight_sixth_history").length===2);
 const commonTuple="R,a,r1,r2,r3,r4,r5,width,roomR,abit,\n    can1,can2,can3,can4,can5,ad1,ad2,ad3,ad4,ad5,\n    next1,next2,next3,next4,next5,map1,map2,map3,map4,map5,\n    mode1,mode2,mode3,mode4,mode5,head1,head2,head3,head4,head5,\n    far2,low5,far5,window0,window1,";
 ck("all four outer tuple uses remain literal",TS.split(commonTuple).length===5);
 ck("147 inherited rows",Object.keys(P.providers).length===147&&U.provider_count===147);
 for(const [n,r] of Object.entries(P.providers))ck("literal historical provider "+n,eq(r,U.providers[n]));
 ck("6 explicit pending",P.pending_providers.length===6);
 for(const r of P.pending_providers){
  let originals=parents.flatMap(p=>[...Object.values(p.pending_providers||{}),...(p.targets||[])]);
  const o=originals.find(x=>x.module===r.module);
  ck("pending source identity "+r.module,!!o&&pe(r.source,o.source));
  ck("pending audit identity "+r.module,!!o&&pe(r.audit,o.audit)&&pe(r.imported_audit,o.imported_audit));
  ck("pending status unpromoted "+r.module,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);
 }
 ck("target count2",P.targets.length===2&&P.target_count===2);
 ck("node count155",Object.keys(allRows).length===155&&Object.keys(P.graph).length===155&&P.node_count===155);
 const roots=new Set(P.standard_roots),pos=new Map(P.topological_order.map((n,i)=>[n,i]));let edgeCount=0,ordered=true,closed=true;
 for(const [n,deps] of Object.entries(P.graph)){
  ck("exact graph import row "+n,eq(deps,allRows[n].imports));
  for(const d of deps)if(!roots.has(d)){edgeCount++;if(!allRows[d])closed=false;if(!(pos.get(d)<pos.get(n)))ordered=false;}
 }
 ck("232 project edges",edgeCount===232&&P.project_import_edges===232);
 ck("acyclic topological closure",closed&&ordered&&P.topological_order.length===155&&new Set(P.topological_order).size===155);
 for(const T of P.targets){
  const seen=new Set();const visit=n=>{if(roots.has(n)||seen.has(n))return;seen.add(n);for(const x of P.graph[n])visit(x);};visit(T.module);
  ck("minimal target closure "+T.module,P.minimal_target_closures[T.module].length===seen.size&&P.minimal_target_closures[T.module].every(n=>seen.has(n)));
 }
 ck("minimal counts150/155",P.minimal_target_closures[core.module].length===150&&P.minimal_target_closures[thin.module].length===155);
 for(const s of I.suppliers){
  ck("used supplier selected source "+s.module,pe(s.pin,allRows[s.module].source));
  ck("used supplier full header "+s.module,eq(imports(s.body),allRows[s.module].imports));
 }
 const requiredCore=[
  "have notSix : n≠6", "adD.2.2.2.1 2", "n-1-2=3",
  "change nextWidth q K=n at nextE", "change carry q K=1 at mode",
  "actual_head_one_growing_predecessor", "have roomK : 6≤K",
  "growing_four_frame 1 0 15 10", "let b := carry q (K-3)", "let f := carry q (K-4)", "let k := carry q (K-5)",
  "have zeroBranch : f=0 → b=0 ∧ k=0", "have highGuard : k=1 → 1≤s+carry q (K-6)",
  "wordPrefix q 6=[10,9,5,5+9*b,9+9*f,9*k+s]",
  "have notZero : f≠0", "actual_ten_nine_five_five_nine_sixth_lower",
  "(t-1) K e roomK canE selected","have selectedFar4 : carry q (K-4)=1",
  "have selectedLow5 : carry q 5=1"
 ];
 for(const x of requiredCore)ck("physical binding "+x,CS.includes(x));
 for(let i=1;i<=5;i++){
  ck("original emission call "+i,new RegExp("reuse10151014Ten\\[growing_emission\\] q K "+i+" ad").test(CS));
  if(i<5)ck("actual reverse index "+i,CS.includes("K-1-"+i+"=K-"+(i+1)));
 }
 ck("actual sixth reverse index",CS.includes("K-1-5=K-6"));
 exact("local cell code",I.bounded_cells.code);exact("local cell result",I.bounded_cells.result);
 const cells=JSON.parse(I.bounded_cells.result.body);
 ck("new bounded cell count18",cells.count===18&&cells.profiles.length===18);
 ck("fifth9/fifth18 counts4/14",cells.zero_fifth_profiles===4&&cells.selected_fifth18_profiles===14);
 ck("local diagnostic not occurrence",cells.scope.includes("No orbit")&&cells.old_frontier_or_provider_rerun===false);
 for(const [i,p] of cells.profiles.entries()){
  ck("retained local formula "+i,eq(p.q,[10,9,5,5+9*p.b,9+9*p.f,9*p.k+p.s])&&eq(p.low,[1,1,0,p.b,p.f,p.k])&&eq(p.far,[0,0,p.b,p.f,p.k,p.h]));
  ck("retained actual terminal equation "+i,p.k===Math.floor((p.q[5]+p.h)/10));
  ck("retained bit implications "+i,(p.f!==0||(p.b===0&&p.k===0))&&(p.k!==1||p.s+p.h>=1));
 }
 ck("both fourth choices and fifth reflected bits retained",eq([...new Set(cells.profiles.filter(p=>p.f===1).map(p=>p.b))].sort(),[0,1])&&eq([...new Set(cells.profiles.filter(p=>p.f===1).map(p=>p.k))].sort(),[0,1]));
 exact("reused separate parent peer map",I.reused_parent_peer.map);exact("reused separate parent peer report",I.reused_parent_peer.report);
 ck("no native or restoration",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0);
 return {schema:"p196-fourth8-fifth18-author-actual-v1",status:checks.every(x=>x.ok)?"PASS_AUTHOR_SOURCE_CHECKS_SOURCE_ONLY_UNCOMPILED":"AUTHOR_CHECK_FAILURE",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,new_cell_profiles:18,native_actions:0};
};