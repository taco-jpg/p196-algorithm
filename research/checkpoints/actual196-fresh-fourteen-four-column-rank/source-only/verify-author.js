module.exports=function(I,H,R){
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const T=I.api.targets[0],D=R.declarations(I.source),pub=D.filter(d=>d.visibility==="public"&&d.kind==="theorem");
 check("exact source",eq(H(I.source),pin(T.source)));check("exact full audit",eq(H(I.audit),pin(T.audit)));
 check("all source imports",eq([...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),T.imports));
 check("no source or audit proof holes",!(/\b(sorry|admit|native_decide)\b|^axiom\s/m.test(I.source+"\n"+I.audit)));
 check("complete public endpoint set",eq(pub.map(d=>T.module+"."+d.name),T.public_theorems.map(t=>t.name)));
 for(const t of T.public_theorems){const d=pub.find(d=>T.module+"."+d.name===t.name);
 check(t.name+" full literal type",d?.raw_type===t.raw_type);check(t.name+" complete ordered binders",eq(R.binders(d.raw_type).arguments,t.ordered_callers));check(t.name+" full literal proof",d.body===t.proof);
 check(t.name+" complete imported application",I.audit.includes("example"+t.raw_type+" :=\n  @"+t.name+" "+t.ordered_callers.join(" ")));
 }
 for(const [label,s]of[["source",I.source],["audit",I.audit]]){const names=[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);check(label+" exact public axiom queries",eq(names,T.public_theorems.map(t=>t.name)));}
 check("all four complete audit examples",R.auditExamples(I.audit).length===4);
 const priv=D.filter(d=>d.visibility==="private");check("every private declaration recorded",eq(priv.map(d=>d.name),T.private_declarations.map(d=>d.name)));
 for(const x of T.private_declarations){const d=priv.find(d=>d.name===x.name);check("private "+x.name+" full type/body",d.raw_type===x.raw_type&&d.body===x.body&&d.whole_declaration===x.whole_declaration);}
 const pool=new Map();for(const s of I.bindings.suppliers){check(s.module+" whole source pin",eq(H(s.text),pin(s.source)));check(s.module+" original full row",I.closure.providers.some(p=>p.module===s.module&&eq(p.source,s.source)&&eq(p.object,s.object)&&eq(p.imports,s.imports)&&eq(p.authority,s.authority)));pool.set(s.module,R.declarations(s.text));}
 for(const x of I.bindings.contracts){const d=pool.get(x.module).find(d=>d.owner===x.name);check(x.name+" exact owner",!!d);if(!d)continue;check(x.name+" complete header",d.raw_type===x.raw_type);check(x.name+" complete body",d.body===x.body);check(x.name+" whole declaration",d.whole_declaration===x.whole_declaration);check(x.name+" all header callers",eq(R.binders(d.raw_type).arguments,x.ordered_header_callers));}
 check("no missing original contract",I.bindings.missing.length===0);
 const byName=new Map(I.rows.map(r=>[r.word.join(","),r]));check("exact66 rows",I.rows.length===66&&byName.size===66);
 const explorer=Function("return ("+I.explorer+")")();const E=explorer(I.roots);
 check("complete ranked graph size",E.node_count===66&&E.edge_count===63&&E.unranked_count===0);
 for(const row of I.rows){const r=E.graph.find(r=>eq(r.word,row.word));check("original full inverse "+row.word,!!r&&eq(r.predecessors,row.predecessors));check("rank "+row.word,!!r&&r.rank===row.rank&&row.rank<=6);
 const code=row.word.reduce((n,a)=>19*n+a,1);check("literal tree node "+row.word,I.source.includes("(.node "+code+" ["+row.word.join(",")+"] "+row.rank+"\n"));}
 check("no additional tree nodes",[...I.source.matchAll(/\(\.node /g)].length===66);
 for(let a=0;a<19;a++){if(a!==9)check("two root "+a,byName.get([14,3,2,a].join(","))?.rank<=3);if(a>=7)check("eleven root "+a,byName.get([14,3,11,a].join(","))?.rank<=6);}
 check("ordinary complete inverse decision",I.source.includes("CheckedRows rankTree (fastLongPred 4) := by\n  decide"));
 check("original short-width decision",I.source.includes("ShortDescentK 4 rankTree := by\n  apply shortDescentK_of_all\n  decide"));
 check("rank cap includes every node",I.source.includes("rankTree.All (fun _ r => r≤6) := by\n  decide"));
 check("all seven original seed endpoints checked",I.source.includes("(List.range 7).all (fun t =>")&&I.source.includes("projectK 4 (iterPairs initialPair 3 t).2"));
 check("original canonical seed reused",I.source.includes("initialCanonical"));
 check("original actual rank theorem reused",I.source.includes("actual_iterPairs_rank_k (by decide : 0<4)"));
 check("width equality from both original canonical rows",I.source.includes("decimalLength_of_canonical")&&I.source.includes("sameCanonical"));
 check("bounded canonical digit equality",I.source.includes("value_injective d e W can.2.1 sameCanonical.2.1"));
 check("full bounded column representation",I.source.includes("projectK_congr 4 (columnSum d W)")&&I.source.includes("representation i"));
 check("no added positive-clock premise",T.public_theorems.filter(t=>t.name.includes(".actual_")).every(t=>!t.raw_type.includes("7≤t")&&!t.raw_type.includes("0<t")));
 check("no enlarged width premise",T.public_theorems.filter(t=>t.name.includes(".actual_")).every(t=>t.raw_type.includes("(room : 4≤W)")));
 const nodes=new Map(I.closure.providers.map(p=>[p.module,p]));nodes.set(T.module,{module:T.module,imports:T.imports});const state=new Map(),order=[],edges=[],runtime=[],holes=[];function visit(m){if(state.get(m)===1)throw Error("cycle");if(state.get(m)===2)return;state.set(m,1);for(const d of nodes.get(m).imports){if(d==="Std"||d==="Lean.PrivateName"){runtime.push({from:m,to:d});continue;}edges.push({from:m,to:d});if(!nodes.has(d)){holes.push({from:m,to:d});continue;}visit(d);}state.set(m,2);order.push(m);}visit(T.module);
 check("whole exact reachable graph",order.length===11&&eq(order,I.closure.order)&&eq(edges,I.closure.project_edges)&&eq(runtime,I.closure.runtime_edges)&&holes.length===0);
 check("all10 original providers",I.closure.providers.length===10&&I.closure.pending.length===0);
 check("exact20 roles/19058606 bytes",I.closure.providers.reduce((n,p)=>n+p.source.bytes+p.object.bytes,0)===19058606);

 const x=I.repair;check("recorded original source",eq(H(x.original_source),pin(x.original)));
 check("exact two-call seed accessibility repair",x.original_source.split("DecimalWidthGrowth.canonical196").length===3&&x.original_source.replace("private def initialPair",x.adapter+"private def initialPair").replaceAll("DecimalWidthGrowth.canonical196","initialCanonical")===I.source);
 check("four original public types unchanged",eq(R.declarations(x.original_source).filter(d=>d.visibility==="public"&&d.kind==="theorem").map(d=>[d.name,d.raw_type]),pub.map(d=>[d.name,d.raw_type])));
 check("literal public audit unchanged",x.original_audit===I.audit);
 check("literal accepted seed body reused",priv.find(d=>d.name==="initialCanonical").body===x.original_contract.body);
 check("private seed exact original binding",x.original_contract.visibility==="private"&&eq(x.original_contract,I.bindings.contracts.find(c=>c.name==="DecimalWidthGrowth.canonical196")));
 check("no guessed private reflection",!I.source.includes("mkPrivateNameCore")&&!I.source.includes("Lean.PrivateName"));
 check("source repair precedes native",x.status==="STATIC_PEER_FOUND_PRE_NATIVE"&&x.original_provider_builds===0&&x.original_provider_replays===0);

 return{schema:"p196-fresh14-four-column-author-result-v1",status:checks.every(c=>c.ok)?"PASS":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,counts:{public_types:pub.length,ordered_callers:T.public_theorems.reduce((n,t)=>n+t.ordered_callers.length,0),private_declarations:priv.length,whole_suppliers:I.bindings.suppliers.length,complete_contracts:I.bindings.contracts.length,ranked_rows:66,ranked_edges:63,accepted_providers:10},qualification:"Complete source/API/graph/certificate-data author check only. The Lean source, short-width checks and seven seed checks are uncompiled. No accepted provider is rebuilt or replayed.",operations:{proof_execution:0,accepted_provider_builds:0,accepted_provider_replays:0}};
};