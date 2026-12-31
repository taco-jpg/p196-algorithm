return function checkPacket(I) {
 const H=new Function(I.utilities.hash)(),D=new Function("return "+I.utilities.declaration)();
 const checks=[],ck=(label,ok)=>checks.push({label,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>s.replace(/\s+/g," ").trim(),bodyOf=d=>d.slice(d.indexOf(":=")+2).trim();
 const exact=(n,x)=>ck("whole identity "+n,pe(H.pin(x.body),x.pin));
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 const prints=s=>Array.from(s.matchAll(/^#print axioms\s+([^\n]+)/gm),x=>x[1].trim());
 const P=JSON.parse(I.plan.body),U=JSON.parse(I.original_authority_union.body),parents=I.parent_plans.map(x=>JSON.parse(x.body));
 const rows={...P.providers,...Object.fromEntries(P.pending_providers.map(r=>[r.module,r])),...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
 for(const k of["plan","original_authority_union","original_authority_map","predicate_inverses","original_cells","profile_filter"])exact(k,I[k]);
 I.parent_plans.forEach((x,i)=>exact("parent plan "+i,x));I.parent_packets.forEach((x,i)=>exact("parent packet "+i,x));
 for(const s of I.suppliers){exact("supplier "+s.module,s);ck("supplier selected "+s.module,pe(s.pin,rows[s.module].source));ck("supplier header "+s.module,eq(imports(s.body),rows[s.module].imports));for(const a of s.apis)ck("whole API "+s.module+"."+a.name,D(s.body,a.name)===a.body);}
 for(const m of I.modules){
  const C=JSON.parse(m.contracts.body),S=m.source.body,F=m.full.body,M=m.imported.body,T=P.targets.find(t=>t.module===m.module);
  for(const k of["source","full","imported","contracts"])exact(m.module+" "+k,m[k]);
  ck("selected source "+m.module,pe(T.source,m.source.pin));ck("selected audits "+m.module,pe(T.audit,m.full.pin)&&pe(T.imported_audit,m.imported.pin));ck("exact imports "+m.module,eq(imports(S),T.imports));
  ck("source-only "+m.module,T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
  ck("no admitted/unsupported proof "+m.module,!/\bsorry\b|\badmit\b|^axiom |\bby_contra\b/m.test(S));
  const expected=[...C.public_theorems.map(t=>t.name),...C.definitions.map(d=>d.name)];
  ck("source queries "+m.module,eq(prints(S),expected));ck("full queries "+m.module,eq(prints(F),expected));ck("imported queries "+m.module,eq(prints(M),expected));
  ck("4/0/4/4 "+m.module,eq(C.stage_query_counts,[4,0,4,4])&&eq(T.stage_query_counts,[4,0,4,4]));
  ck("full/imported headers "+m.module,F.startsWith("import "+m.module+"\n")&&M.startsWith("import "+m.module+"\n"));
  ck("own audit namespace "+m.module,F.includes("open _root_."+m.module.replace(/^P196\./,"")));
  const ex=F.split(/^example\b/m).slice(1);ck("full3+predicate "+m.module,ex.length===4&&C.public_theorems.length===3&&C.definitions.length===1);
  for(let i=0;i<C.public_theorems.length;i++){const t=C.public_theorems[i],name=t.name.split(".").pop(),d=D(S,name),type=d.slice(d.indexOf(name)+name.length,d.indexOf(":=")).trim();ck("literal theorem "+t.name,norm(type)===norm(t.type));ck("full literal theorem "+t.name,norm(ex[i].slice(0,ex[i].indexOf(":=")))===norm(t.type));ck("ordered full call "+t.name,ex[i].includes(t.name+" "+t.arguments.join(" ")));}
  for(const d of C.definitions){const body=bodyOf(D(S,d.name.split(".").pop()));ck("expanded predicate "+d.name,body===d.body&&pe(H.pin(body),d.body_pin));ck("full expanded rfl "+d.name,norm(F).includes(norm("("+body+") := rfl")));ck("no private helper contamination "+d.name,!/^private theorem /m.test(body));}
 }
 const CS=I.modules[0].source.body,TS=I.modules[1].source.body,INV=JSON.parse(I.predicate_inverses.body);
 const oldCore=I.suppliers[0].body,oldThin=I.suppliers[1].body;
 const oldCB=bodyOf(D(oldCore,"OneZeroFifteenTenFourteenGrowingAt")),newCB=bodyOf(D(CS,"OneZeroFifteenTenFourteenSelectedSixthAt"));
 const oldTB=bodyOf(D(oldThin,"FifteenZeroSixEightFifthEighteenHistoryAt")),newTB=bodyOf(D(TS,"FifteenZeroSixEightSelectedSixthHistoryAt"));
 ck("complete old core predicate literal",oldCB===INV.core.old_body&&pe(H.pin(oldCB),INV.core.old_pin));
 ck("complete new core predicate literal",newCB===INV.core.new_body&&pe(H.pin(newCB),INV.core.new_pin));
 ck("core exact append",oldCB+INV.core.append===newCB);ck("core exact inverse",newCB.slice(0,-INV.core.append.length)===oldCB);
 ck("complete old thin predicate literal",oldTB===INV.thin.old_body&&pe(H.pin(oldTB),INV.thin.old_pin));
 ck("complete new thin predicate literal",newTB===INV.thin.new_body&&pe(H.pin(newTB),INV.thin.new_pin));
 ck("one same-r6 replacement",oldTB.split(INV.thin.from).length===2&&newTB.split(INV.thin.to).length===2);
 ck("thin forward",oldTB.replace(INV.thin.from,INV.thin.to)===newTB);ck("thin inverse",newTB.replace(INV.thin.to,INV.thin.from)===oldTB);
 const pre=(s,n)=>{const d=D(s,n);return norm(d.slice(d.indexOf("(t n"),d.lastIndexOf(" :\n",d.indexOf(":="))));};
 ck("original F actual hypotheses unchanged",pre(oldCore,"actual_one_zero_fifteen_ten_fourteen_growing_history")===pre(CS,"actual_one_zero_fifteen_ten_fourteen_selected_sixth"));
 ck("original fourth8 actual hypotheses unchanged",pre(oldThin,"actual_fifteen_zero_six_eight_fifth_eighteen_history")===pre(TS,"actual_fifteen_zero_six_eight_selected_sixth_history"));
 ck("same H actual row/clock",CS.includes("(t-1) K b e roomK bbit canE headFive"));
 ck("same H sixth equation",CS.includes("have sixth : columnSum e K 5=9*k+s"));
 ck("complete H history consumed once",CS.split("actual_ten_nine_five_fifth_eighteen_growing_history").length===2);
 ck("bounds projected from retained H",CS.includes("_low04,_far04,_low05,_far05,_guard0,lower,upper⟩ := prior"));
 ck("low implication",CS.includes("have selectedLow : b=0 → k=1"));
 ck("high implication",CS.includes("have selectedHigh : b=1 → k=1 → s=0"));
 ck("original F witness retained",CS.includes("highGuard,prior,selectedLow,selectedHigh⟩"));
 ck("F old projection retains all ports",CS.includes("low1,far1,low2,far2,low3,far3,low4,far4,low5,far5,low6,far6bit,highGuard⟩"));
 ck("old F actual entered once",CS.split("BOneZeroFifteenTenFourteenGrowingReturn.actual_one_zero_fifteen_ten_fourteen_growing_history").length===2);
 ck("same r6 refinement",TS.includes("(t-6) R (columnSum r5 R 5) r6 small growingOld"));
 ck("sbit from existing a0 window",TS.includes("have h:=window0 azero"));
 ck("same r6 old projection",TS.includes("(t-6) R (columnSum r5 R 5) r6 growingNew"));
 ck("original a1 window literal",newTB.includes("(a=1 → 1≤columnSum r5 R 5 ∧\n      (columnSum r5 R 5≤4 ∨ columnSum r5 R 5=9))"));
 ck("one old fourth8 actual call",TS.split("BFifteenZeroSixEightFifthEighteenReturn.actual_fifteen_zero_six_eight_fifth_eighteen_history").length===2);
 const tuple="R,a,r1,r2,r3,r4,r5,width,roomR,abit,\n    can1,can2,can3,can4,can5,ad1,ad2,ad3,ad4,ad5,\n    next1,next2,next3,next4,next5,map1,map2,map3,map4,map5,\n    mode1,mode2,mode3,mode4,mode5,head1,head2,head3,head4,head5,\n    far2,low5,far5,window0,window1,";
 ck("all four whole outer tuple uses",TS.split(tuple).length===5);
 ck("147 whole original providers",Object.keys(P.providers).length===147&&U.provider_count===147);
 for(const[n,r]of Object.entries(P.providers))ck("literal provider "+n,eq(r,U.providers[n]));
 ck("9 pending2 targets",P.pending_providers.length===9&&P.targets.length===2&&P.pending_provider_count===9&&P.target_count===2);
 const originals=parents.flatMap(p=>[...Object.values(p.pending_providers),...p.targets]);
 for(const r of P.pending_providers){ck("whole literal pending "+r.module,originals.some(o=>eq(o,r)));ck("pending remains uncompiled "+r.module,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);}
 ck("158 exact rows",Object.keys(rows).length===158&&Object.keys(P.graph).length===158&&P.node_count===158);
 const roots=new Set(P.standard_roots),pos=new Map(P.topological_order.map((n,i)=>[n,i]));let edges=0,closed=true,ordered=true;
 for(const[n,ds]of Object.entries(P.graph)){ck("exact graph import row "+n,eq(ds,rows[n].imports));for(const d of ds)if(!roots.has(d)){edges++;closed&&=!!rows[d];ordered&&=pos.get(d)<pos.get(n);}}
 ck("237 edges",edges===237&&P.project_import_edges===237);ck("acyclic closed graph",closed&&ordered&&pos.size===158&&P.topological_order.length===158);
 for(const T of P.targets){const seen=new Set(),go=n=>{if(roots.has(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n])go(d);};go(T.module);ck("minimal exact closure "+T.module,P.minimal_target_closures[T.module].length===seen.size&&P.minimal_target_closures[T.module].every(n=>seen.has(n)));}
 ck("minimal152/158",P.minimal_target_closures[I.modules[0].module].length===152&&P.minimal_target_closures[I.modules[1].module].length===158);
 const old=JSON.parse(I.original_cells.body),filter=JSON.parse(I.profile_filter.body),prior=old.profiles.filter(p=>p.f===1),selected=prior.filter(p=>(p.b!==0||p.k===1)&&(p.b!==1||p.k!==1||p.s===0));
 ck("saved evidence identity",pe(filter.input,I.original_cells.pin));ck("14 old and8 selected",prior.length===14&&selected.length===8&&filter.input_count===14&&filter.selected_count===8);
 ck("exact old-table filter",eq(selected,filter.selected));ck("no new inverse computation",filter.new_inverse_evaluation===false&&filter.scope.includes("No inverse"));
 for(const[i,p]of selected.entries())ck("same retained terminal profile "+i,p.k===Math.floor((p.q[5]+p.h)/10)&&(p.k!==1||p.s+p.h>=1));
 ck("both fourth branches remain",selected.some(p=>p.b===0)&&selected.some(p=>p.b===1));
 ck("no native/replay/acquisition",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.old_inverse_frontier_repeated===false);
 return{schema:"p196-fourth8-selected-sixth-author-actual-v1",status:checks.every(x=>x.ok)?"PASS_AUTHOR_SOURCE_CHECKS_SOURCE_ONLY_UNCOMPILED":"AUTHOR_CHECK_FAILURE",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,native_actions:0};
};