return function (I,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,passed:!!ok});
 const canon=v=>JSON.stringify(v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])));
 const eq=(a,b)=>canon(a)===canon(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const P=JSON.parse(I.plan),R=JSON.parse(I.root_plan),K=JSON.parse(I.k17_plan),C=JSON.parse(I.contracts);
 const mod="P196.Direct196Overflow.COneAOneG47FirstKEighteen",T=P.targets[0];
 const parent=R.targets[0],old=K.targets[0];
 ck("source identity",H.pin(I.source).git_blob==="2707dfb26503da75ad2dea00dfdbc1b8966004ba");
 ck("selected plan identity",H.pin(I.plan).git_blob==="59231cb56beca3e7b41c7821c07f1b7ad982fed0");
 for(const [key,field] of [["source","source"],["full","audit"],["imported","imported_audit"]])ck("target "+key+" pin",eq(H.pin(I[key]),T[field]));
 ck("complete contracts literal",eq(C,T.contracts));
 for(const c of C){
  const name=c.name.split(".").pop();
  if(c.kind==="definition"){
   ck("definition source exact",I.source.includes("def "+name+" "+c.header+" :=\n  "+c.body));
   ck("definition typed audit exact",norm(I.full).includes(norm("example "+c.header.replace(/ : Prop$/,"")+" : "+c.name+" "+c.arguments+" = ("+c.body+") := by rfl")));
  } else {
   ck("theorem source exact",I.source.includes("theorem "+name+"\n    "+c.header+" := by"));
   ck("theorem typed application exact",norm(I.full).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));
  }
  ck("source query "+name,I.source.includes("#print axioms "+name));
  ck("full query "+name,I.full.includes("#print axioms "+c.name));
  ck("imported check "+name,I.imported.includes("#check "+c.name));
  ck("imported query "+name,I.imported.includes("#print axioms "+c.name));
 }
 ck("literal query counts",[I.source.match(/^#print axioms /gm)?.length,I.source.match(/^#check /gm)?.length||0,I.full.match(/^example |^#print axioms /gm)?.length,I.imported.match(/^#print axioms /gm)?.length].join(",")==="2,0,4,2");
 ck("no proof escapes",!/(^|\n)\s*(axiom|opaque)\b|\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"")));
 const rootHeader=parent.contracts.find(x=>x.kind==="theorem").header;
 const currentHeader=C.find(x=>x.kind==="theorem").header;
 const colon=rootHeader.indexOf(" :\n");
 const rootCaller=rootHeader.slice(0,colon),rootResult=rootHeader.slice(colon+3).trim();
 ck("whole original caller literal",currentHeader.startsWith(rootCaller+" :\n"));
 ck("whole original conclusion literal first conjunct",currentHeader.slice(colon+3).trim().startsWith("("+rootResult+") ∧"));
 const older=JSON.parse(I.older_contracts)[0].header;
 const oldTail=older.slice(older.indexOf("∃ (l m : Nat → Nat)"));
 const transformed=oldTail.replace(/\bt-1\b/g,"t-4").replace(/\bt-2\b/g,"t-5").replace(/\bn\b/g,"K").replace(/\bd\b/g,"k");
 ck("all27 Older fields retained same existential prefix",norm(currentHeader).includes(norm(transformed)+" ∧ carry (columnSum l L) (L-10)=1"));
 ck("same witness final packaging",I.source.includes("roomK,clockK,l,m,L,M,canL,canM,nextL,nextM,mapL,mapM,"));
 ck("same Older exact argument",(I.source.match(/actual_first_k_high_middle_state/g)||[]).length===1 && I.source.includes("(t-3) K k canK headK imageK.1 imageK.2.1 (by omega)"));
 ck("K17 exact supplied row",I.source.includes("(t-3) K k canK headK imageK.1 imageK.2.1"));
 ck("same actual time normalization",I.source.includes("rw [show t-3-1=t-4 by omega] at canL")&&I.source.includes("rw [show t-3-2=t-5 by omega] at canM"));
 ck("growing paired step exactly index9",I.source.includes("growing_paired_nine_advance n 9")&&I.source.includes("mapG mapR mapP cutNine")&&I.source.includes("(Or.inl gEight) rNine"));
 ck("cut11 bounded check exactly index11",I.source.includes("one_zero_cut_advance (n+1) 11 r p current")&&I.source.includes("mapR mapP cutEleven"));
 ck("all six physical ordinary transitions",["M","L","K","J","H","G"].every(x=>I.source.includes("have ordinary"+x+" := (folded_carry_transition")));
 ck("zero source ordinary11 retained",currentHeader.includes("carry (columnSum m M) 11=0"));
 ck("no forced M/J reflected11 bits",!currentHeader.includes("carry (columnSum m M) (M-11)=")&&!currentHeader.includes("carry (columnSum j J) (J-11)="));
 ck("scalar closed peer pinned",JSON.parse(I.scalar_peer).status==="CLOSED_SOURCE_ONLY_SCALAR_BLOCK" && H.pin(I.scalar_peer).git_blob==="cb18c5dc38536265721ab851e7dc0478f07fa4de");
 for(const [name,row] of Object.entries(P.providers))ck("literal qualified provider "+name,eq(row,R.providers[name]));
 ck("qualified provider partition",P.provider_count===87&&P.original_provider_count===83&&P.accepted_followon_provider_count===4&&Object.keys(P.providers).length===87);
 ck("K17 qualified providers subset literal",Object.entries(K.providers).every(([n,r])=>eq(r,P.providers[n])));
 const candidates={...R.pending_providers,...Object.fromEntries(R.targets.map(x=>[x.module,x])),...K.pending_providers,...Object.fromEntries(K.targets.map(x=>[x.module,x]))};
 const ignoreReview=row=>{const c=JSON.parse(JSON.stringify(row));delete c.source_review;return c};
 for(const [name,row] of Object.entries(P.pending_providers)){
  const expected=candidates[name];
  if(name===P.first_live_repair_rebind.module){
   ck("FirstLive exact new binding",eq(row,P.first_live_repair_rebind.new_binding));
   ck("FirstLive unchanged public contract",eq(ignoreReview({...row,source:expected.source,status:expected.status}),ignoreReview(expected)));
   ck("FirstLive exact repaired source",row.source.git_blob==="4d26395b9cae139a60713d151d7dd2d7a865fe62"&&row.object===null);
  } else ck("literal pending mathematical row "+name,eq(ignoreReview(row),ignoreReview(expected)));
  ck("pending no object "+name,row.object===null);
 }
 const rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))};
 ck("closure exact97 nodes",Object.keys(rows).length===97&&Object.keys(P.graph).length===97&&P.node_count===97&&P.reachable_node_count===97);
 ck("project graph exact rows",Object.entries(rows).every(([name,row])=>eq(P.graph[name],row.imports)));
 const standards=new Set(P.standard_roots),seen=new Set(),visit=n=>{if(seen.has(n)||standards.has(n))return;seen.add(n);for(const d of P.graph[n]||[])visit(d)};
 visit(mod);
 ck("all97 reachable",seen.size===97&&Object.keys(rows).every(n=>seen.has(n)));
 const order=new Map(P.topological_order.map((n,i)=>[n,i]));
 ck("topological full order",order.size===97&&Object.entries(P.graph).every(([n,deps])=>deps.every(d=>standards.has(d)||order.has(d)&&order.get(d)<order.get(n))));
 const edges=Object.values(P.graph).flat().filter(n=>!standards.has(n)).length;
 ck("166 project edges",edges===166&&P.project_import_edges===166);
 ck("9 pending one target",P.pending_provider_count===9&&Object.keys(P.pending_providers).length===9&&P.target_count===1&&P.targets.length===1);
 ck("exact target imports",eq(T.imports,["P196.Direct196Overflow.COneAOneG47FirstKNext","P196.Direct196Overflow.COneAOneG47FirstKSeventeen"]));
 ck("native event contract",[2,0,4,2].every((x,i)=>P.ordered_native_events[i]===x));
 ck("no execution or inverse claims",[P.native_actions,P.provider_replays,P.new_inverse_values,P.new_pruning_rounds,P.scalar_enumerations].every(x=>x===0));
 return {schema:"P196_K18_ACTUAL_DISTINCT_SOURCE_COMPARISON_V1",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,native:"NOT_RUN",scalar_review_reused:"cb18c5dc38536265721ab851e7dc0478f07fa4de"};
};