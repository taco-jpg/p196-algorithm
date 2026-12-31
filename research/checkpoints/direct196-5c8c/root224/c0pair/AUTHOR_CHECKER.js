
const P=JSON.parse(I.plan),B=JSON.parse(I.d_plan),T=JSON.parse(I.trace_plan),D=JSON.parse(I.raw_data),V=JSON.parse(I.traces),S=I.source,F=I.full,A=I.imported,C=JSON.parse(I.accepted_consumption),E=JSON.parse(I.accepted_completion);
const ns="Direct196Overflow.BTwoCZeroEighthCaps",mod="P196."+ns,L="P196.Direct196Overflow.EighthBoundaryLift",Tr="P196.Direct196Overflow.EighthBoundaryTrace";
const out=[],check=(name,ok)=>out.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),lit=x=>JSON.stringify(x).replaceAll("],[","], [");
for(const[k,f]of [["source","source"],["full","audit"],["imported","imported_audit"]])check("selected "+k,eq(H.pin(I[k]),P.targets[0][f]));
check("three imports",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Lean","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock",Tr]));
check("exact public/private counts",(S.match(/^def /gm)||[]).length===2&&(S.match(/^theorem /gm)||[]).length===3&&(S.match(/^private theorem /gm)||[]).length===3);
check("no holes or unavailable tactic",!/\b(sorry|admit|native_decide|by_contra)\b|^\s*(axiom|unsafe)\b/m.test(S));
check("no4194 filter",!/\b(Mem|lookupC|ActualPrefixFromTwo|filteredPred)\b/.test(S));
check("finite two heads",eq(D.targets,[[14,11,17,18,13,11,14],[14,11,17,18,4,11,1]]));
check("original raw ancestor",D.original.git_blob==="3457ab90d8384a5def5b6d4ac201415b4ef69c4d");
check("six complete raw rows",D.rows.length===6);
for(const r of D.rows){check("whole row "+r.word,eq(r.all,r.edges)&&r.blocked.length===0&&r.fast_slow_agree===true);}
const rows=Object.fromEntries(D.rows.map(r=>[r.word.join(","),r]));
const rebuilt=[];for(const w of D.targets){let paths=[[w]];for(let d=0;d<3;d++){const next=[];for(const p of paths){const row=rows[p[p.length-1].join(",")];check("raw lookup "+d+"/"+p[p.length-1],!!row);if(row)for(const q of row.all)next.push([...p,q]);}paths=next;}rebuilt.push(paths.map(p=>p.slice().reverse()));}
for(let v=0;v<2;v++){check("two raw paths family"+v,rebuilt[v].length===2);check("raw coverage matches saved"+v,eq(rebuilt[v],D.filtered_paths[v].chronological));check("literal source blocks"+v,S.includes(lit(rebuilt[v])));}
check("four newly saved empty projections",V.traces.length===4&&V.traces.every(x=>x.empty&&eq(x.backward_masks,[524287,1023,31,0])));
check("trace heads exact",eq(V.traces.map(x=>x.chronological_heads),rebuilt.flat()));
check("parent trace helper present",I.trace_source.includes("theorem three_step_empty_impossible"));
check("parent SAME map signature",I.trace_source.includes("(maps0 : ∀ i, i < n1 → nextColumns q0 n0 i = q1 i)"));
check("all raw paths use original fast",S.includes("(fastPrefixPredecessors (familyHead variant)).all")&&S.includes("(fastPrefixPredecessors a).all")&&S.includes("(fastPrefixPredecessors b).all"));
check("no arbitrary inverse realization",S.includes("reuseCZeroPrevious[previous_with_fast_head]")&&!S.includes("Classical.choose"));
check("three SAME predecessor applications",(S.match(/reuseCZeroPrevious\[previous_with_fast_head\]/g)||[]).length===3);
check("exact successive clocks",S.includes("(t-1) nA a")&&S.includes("((t-1)-1) nB b"));
check("all physical maps retained",["adC stepC.1 stepC.2","adB stepB.1 stepB.2","adA stepA.1 stepA.2"].every(x=>S.includes(x)));
check("terminal eighth bound",S.includes("(adD.2.2.1 7 (by omega)) emptyActual"));
check("original numeric bound and same width",S.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&S.includes("canonical_unique can canE"));
check("width13 clock19",S.includes("have room : 13≤n")&&S.includes("have clock : 19≤t")&&2*13-7===19);
for(let v=0;v<2;v++){const w=D.targets[v];for(let n=3;n<13;n++){let pair;for(let i=0;i<7;i++){const j=n-1-i;if(i<n&&j>=0&&j<7&&w[i]!==w[j]){pair=[i,j];break;}}check("in-width unequal mirror"+v+"/"+n,!!pair);if(pair){const[i,j]=pair;check("literal mirror"+v+"/"+n,S.includes("rw [show n-1-"+i+"="+j+" by omega,v"+i+",v"+j+"] at mirror"));}}}
check("three older widths sufficient",13-3>=8&&19-3>=0);
for(const c of P.targets[0].contracts){const short=c.name.slice(ns.length+1);check("source header "+short,norm(S).includes(norm((c.kind==="definition"?"def ":"theorem ")+short+" "+c.header+" :=")));if(c.kind==="definition"){check("definition body "+short,norm(S).includes(norm("def "+short+" "+c.header+" := "+c.body)));check("full literal body "+short,norm(F).includes(norm(c.name+" "+c.arguments+" = "+c.body+" := rfl")));}else check("full typed application "+short,norm(F).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));check("imported check "+short,A.includes("#check "+c.name));check("full query "+short,F.includes("#print axioms "+c.name));check("imported query "+short,A.includes("#print axioms "+c.name));}
check("five examples",(F.match(/^example /gm)||[]).length===5);
check("five ordered source queries",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>ns+"."+x[1]),P.targets[0].query_names));
check("events5/0/10/5",eq(P.targets[0].source_stage_query_contract,[5,0,10,5]));
for(const[m,r]of Object.entries(B.providers))check("existing provider literal "+m,eq(r,P.providers[m]));
for(const[m,r]of Object.entries(B.pending_providers))check("existing pending literal "+m,eq(r,P.pending_providers[m]));
check("trace exact existing source",eq(P.pending_providers[Tr],T.targets[0]));
check("accepted Lift source",P.providers[L].source.git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d");
for(const[k,v]of Object.entries(T.pending_providers[L]))if(!["object","status","authority"].includes(k))check("accepted Lift original "+k,eq(P.providers[L][k],v));
check("Lift4gate source join",C.source===P.providers[L].source.git_blob&&E.source===C.source&&E.accepted&&E.actual_stages===4&&E.started_stages===4&&E.not_run_stages.length===0&&E.provider_executions===0);
check("Lift original receipt pins",eq(P.providers[L].authority.source_consumption,H.pin(I.accepted_consumption))&&eq(P.providers[L].authority.completion,H.pin(I.accepted_completion)));
check("Lift report join",eq(P.providers[L].authority.native_report,E.result));
check("Lift accepted copied object",eq(P.providers[L].object,{bytes:674856,sha256:"1b275f505890f68cab5ee30e3aa34bf7447422f0b8b604c3b154ceb9e0c74273",git_blob:"32745bd79a1ea3aa5ec4c6791ac684232823aa68"}));
for(const[m,es]of Object.entries(B.graph))if(m!=="P196.Direct196Overflow.BNineSixteenTwelveFourCap")check("old graph literal "+m,eq(es,P.graph[m]));
check("trace/lift graph literal",eq(P.graph[L],T.graph[L])&&eq(P.graph[Tr],T.graph[Tr]));
check("counts83+2accepted+3pending+target",Object.keys(P.providers).length===85&&P.original_provider_count===83&&P.accepted_followon_provider_count===2&&Object.keys(P.pending_providers).length===3&&P.targets.length===1);
const seen=new Set();function walk(m){if(seen.has(m)||!P.graph[m])return;seen.add(m);for(const x of P.graph[m])walk(x);}walk(mod);
check("all89 reachable",seen.size===89&&Object.keys(P.graph).length===89);
check("153projectedges",Object.values(P.graph).reduce((n,e)=>n+e.filter(x=>P.graph[x]).length,0)===153);
const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));check("89 unique topology",P.topological_order.length===89&&new Set(P.topological_order).size===89);
for(const[m,es]of Object.entries(P.graph))for(const x of es)if(P.graph[x])check("topology "+x+" before "+m,pos[x]<pos[m]);
check("no native or original inverse replay",P.native_actions===0&&P.provider_replays===0&&P.inverse_evaluations===0&&P.orbit_computations===0);
return{schema:"P196_TWO_CZERO_CAPS_AUTHOR_REVIEW_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_API_AUTHOR_REVIEW_UNCOMPILED":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out,native_calls:0,Lean_status:"SOURCE_ONLY_UNCOMPILED"};
