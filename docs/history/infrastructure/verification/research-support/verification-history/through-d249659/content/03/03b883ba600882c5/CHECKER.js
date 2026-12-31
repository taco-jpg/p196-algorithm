return function checkPacket(I) {
 const H=new Function(I.utilities.hash)(),D=new Function("return "+I.utilities.declaration)();
 const checks=[],ck=(label,ok)=>checks.push({label,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pe=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>s.replace(/\s+/g," ").trim(),bodyOf=d=>d.slice(d.indexOf(":=")+2).trim();
 const exact=(n,x)=>ck("whole identity "+n,pe(H.pin(x.body),x.pin));
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)/gm)).flatMap(x=>x[1].trim().split(/\s+/));
 const prints=s=>Array.from(s.matchAll(/^#print axioms\s+([^\n]+)/gm),x=>x[1].trim());
 const P=JSON.parse(I.plan.body),B=JSON.parse(I.parent_plan.body),U=JSON.parse(I.original_authority_union.body);
 const allRows={...P.providers,...Object.fromEntries(P.pending_providers.map(x=>[x.module,x])),...Object.fromEntries(P.targets.map(x=>[x.module,x]))};
 for(const k of ["source","full","imported","contracts","plan","parent_plan","original_authority_union","original_authority_map"])exact(k,I[k]);
 for(const s of I.suppliers){exact("supplier "+s.module,s);ck("selected supplier source "+s.module,pe(s.pin,allRows[s.module].source));ck("source imports "+s.module,eq(imports(s.body),allRows[s.module].imports));}
 for(const a of I.apis)ck("complete defining API "+a.module+"."+a.name,D(I.suppliers.find(s=>s.module===a.module).body,a.name)===a.body&&pe(H.pin(a.body),a.pin));
 const S=I.source.body,F=I.full.body,M=I.imported.body,C=JSON.parse(I.contracts.body),T=P.targets[0];
 ck("source selected",pe(T.source,I.source.pin));ck("full selected",pe(T.audit,I.full.pin));ck("import selected",pe(T.imported_audit,I.imported.pin));
 ck("target import header",eq(imports(S),T.imports));ck("source-only target",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 const expected=[...C.public_theorems.map(t=>t.name),...C.definitions.map(d=>d.name)];
 ck("source queries",eq(prints(S),expected));ck("full queries",eq(prints(F),expected));ck("imported queries",eq(prints(M),expected));
 ck("counts3/0/3/3",eq(C.stage_query_counts,[3,0,3,3])&&eq(T.stage_query_counts,[3,0,3,3]));
 ck("full imports target",F.startsWith("import "+T.module+"\n"));ck("imported imports target",M.startsWith("import "+T.module+"\n"));
 ck("full namespace opens",F.includes("open _root_."+T.module.replace(/^P196\./,"")));
 const ex=F.split(/^example\b/m).slice(1);ck("two full types plus predicate",ex.length===3&&C.public_theorems.length===2&&C.definitions.length===1);
 for(let i=0;i<C.public_theorems.length;i++){const t=C.public_theorems[i],short=t.name.split(".").pop(),decl=D(S,short),type=decl.slice(decl.indexOf(short)+short.length,decl.indexOf(":=")).trim();ck("literal public type "+short,norm(type)===norm(t.type));ck("literal full type "+short,norm(ex[i].slice(0,ex[i].indexOf(":=")))===norm(t.type));ck("ordered full call "+short,ex[i].includes(t.name+" "+t.arguments.join(" ")));}
 for(const d of C.definitions){const body=bodyOf(D(S,d.name.split(".").pop()));ck("literal predicate body",body===d.body);ck("predicate identity",pe(H.pin(body),d.body_pin));ck("full rfl body",norm(F).includes(norm("("+body+") := rfl")));ck("no private helper in predicate",!/^private theorem /m.test(body));}
 ck("no admitted proof",!/\bsorry\b|\badmit\b|^axiom /m.test(S));ck("no unsupported bare by_contra",!/\bby_contra\b/.test(S));
 ck("147 original rows",Object.keys(P.providers).length===147&&U.provider_count===147);
 for(const[n,r]of Object.entries(P.providers))ck("literal historical row "+n,eq(r,U.providers[n]));
 const oldPending=[...Object.values(B.pending_providers),...B.targets];
 ck("two old pending rows",P.pending_providers.length===2&&P.pending_provider_count===2);
 for(const r of P.pending_providers){const o=oldPending.find(x=>x.module===r.module);ck("literal pending row "+r.module,eq(r,o));ck("uncompiled pending "+r.module,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);}
 ck("one target150 nodes",P.targets.length===1&&P.target_count===1&&P.node_count===150&&Object.keys(P.graph).length===150&&Object.keys(allRows).length===150);
 const roots=new Set(P.standard_roots),pos=new Map(P.topological_order.map((n,i)=>[n,i]));let edges=0,closed=true,ordered=true;
 for(const[n,deps]of Object.entries(P.graph)){ck("graph row imports "+n,eq(deps,allRows[n].imports));for(const d of deps)if(!roots.has(d)){edges++;closed&&=!!allRows[d];ordered&&=pos.get(d)<pos.get(n);}}
 ck("226 project edges",edges===226&&P.project_import_edges===226);
 ck("acyclic closed order",closed&&ordered&&pos.size===150&&P.topological_order.length===150);
 const seen=new Set(),visit=n=>{if(roots.has(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n])visit(d);};visit(T.module);
 ck("exact minimal150 closure",seen.size===150&&P.minimal_target_closures[T.module].length===150&&P.minimal_target_closures[T.module].every(n=>seen.has(n)));
 const req=[
 "let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn",
 "let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn",
 "private theorem nongrowing_ten_nine_five_prefix",
 "(out0 : nextColumns q K 0=10)","(out1 : nextColumns q K 1=9)","(out2 : nextColumns q K 2=5)",
 "ng_zero_zero_nine_bit]","wordPrefix q 3=[5,4,12]",
 "have q0 : q 0=9","have low1 : carry q 1=0","have far1 : carry q (K-1)=1",
 "have q1 : q 1=9","have low2 : carry q 2=0","have far2 : carry q (K-2)=1",
 "have q2 : q 2=15","have low3 : carry q 3=1",
 "low4raw reverse3 reverse4 emit3 emit4","wordPrefix q 5=[9,9,15,9-b,8+b]",
 "have low5 : carry q 5=0","have lower : b=0 → 8≤nextColumns q K 5",
 "have upper : b=1 → nextColumns q K 5≤9",
 "have notSix : n≠6","adD.2.2.2.1 1","n-1-1=4","have room7 : 7≤n",
 "ZeroGapASecondActual.previous_columns t n d clock can",
 "change nextWidth q K=n at nextE","have roomK : 6≤K",
 "actual_five_four_twelve_impossible","(t-1) K e (by omega) canE source",
 "have width : K+1=n := by simpa [nextWidth,one] using nextE",
 "rw [mapsE 5 (by omega)] at h"];
 req.forEach(x=>ck("physical/source binding "+x,S.includes(x)));
 for(let i=1;i<=5;i++)ck("old growing emission index "+i,S.includes("reuse1095EighteenTen[growing_emission] q K "+i+" ad"));
 for(let i=1;i<=4;i++)ck("physical reverse index "+i,S.includes("K-1-"+i+"=K-"+(i+1)));
 const g=D(S,"growing_ten_nine_five_eighteen_ports");
 ck("all actual far bounds",["far1bit","far2bit","far3bit","far4bit","far5bit"].every(x=>g.includes("have "+x)));
 ck("full same-row constructor",S.includes("exact ⟨e,K,f,width,roomK,fbit,canE,adE,nextE,mapsE,one,sourceHead,\n    low1,far1,low2,far2,low3,far3,low4,far4,low5,far5,highF,lowerD,upperD⟩"));
 exact("new local code",I.bounded_cells.code);exact("new local result",I.bounded_cells.result);
 const R=JSON.parse(I.bounded_cells.result.body);
 ck("new three saturation profiles",R.profile_count===3&&R.profiles.length===3);
 ck("57 new terminal extensions",R.extended_count===57&&R.extended.length===57&&R.failed===0);
 ck("new local scope only",R.old_frontier_or_provider_rerun===false&&R.scope.includes("No orbit"));
 ck("neutral9 low0 and high1 retained",R.neutral_z9.some(p=>p.z===9&&p.f===0&&p.g===0)&&R.neutral_z9.some(p=>p.z===9&&p.f===1&&p.g===1));
 ck("sharp conditional ranges",eq(R.bounds_by_b,[{b:0,min:8,max:18},{b:1,min:0,max:9}]));
 for(const [i,p]of R.profiles.entries())ck("new scalar conclusion "+i,p.x===9-p.b&&p.y===8+p.b&&p.c===0&&p.d===p.b&&p.a===1-p.b&&(p.b!==1||p.f===1));
 exact("existing pending-parent peer map",I.reused_parent_peer.map);exact("existing pending-parent peer report",I.reused_parent_peer.report);
 ck("no native/acquisition/replay",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.old_inverse_frontier_repeated===false);
 return {schema:"p196-fourth8-fifth18-sixth-bounds-author-actual-v1",status:checks.every(x=>x.ok)?"PASS_AUTHOR_SOURCE_CHECKS_SOURCE_ONLY_UNCOMPILED":"AUTHOR_CHECK_FAILURE",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,native_actions:0};
};