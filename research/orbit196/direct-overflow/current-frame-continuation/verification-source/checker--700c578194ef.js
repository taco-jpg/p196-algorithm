return function(I,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,passed:!!ok});
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),norm=s=>s.replace(/\s+/g," ").trim();
 const P=JSON.parse(I.plan),B=JSON.parse(I.parent_plan),C=JSON.parse(I.contracts),T=P.targets[0];
 const parent="P196.Direct196Overflow.COneAOneG42MiddleKPorts",module="P196.Direct196Overflow.COneAOneG42MiddleKNext";
 for(const[key,field]of [["source","source"],["full","audit"],["imported","imported_audit"]])ck("exact "+key+" target pin",eq(H.pin(I[key]),T[field]));
 ck("contracts exact",eq(C,T.contracts));
 for(const c of C){
  const name=c.name.split(".").pop();
  if(c.kind==="definition"){
   ck("definition source",norm(I.source).includes(norm("def "+name+" "+c.header+" := "+c.body)));
   ck("definition full audit",norm(I.full).includes(norm("example "+c.header.replace(/ : Prop$/,"")+" : "+c.name+" "+c.arguments+" = ("+c.body+") := by rfl")));
  }else{
   ck("theorem source",norm(I.source).includes(norm("theorem "+name+" "+c.header+" := by")));
   ck("theorem full typed application",norm(I.full).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));
  }
  ck("source query "+name,I.source.includes("#print axioms "+name));
  ck("full query "+name,I.full.includes("#print axioms "+c.name));
  ck("imported check "+name,I.imported.includes("#check "+c.name));
  ck("imported query "+name,I.imported.includes("#print axioms "+c.name));
 }
 const prior=B.targets[0].contracts.find(x=>x.kind==="theorem").header;
 ck("entire old caller and existential literal prefix",C[1].header.startsWith(prior+" ∧\n      MiddleNextBounds"));
 ck("unchanged supplied actual K call",I.source.includes("actual_middle_k_ports t n d can head fourteen small"));
 ck("same full return witnesses",I.source.includes("mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV,retainedPorts,bounds"));
 ck("inherited ports explicitly retained before destructuring",I.source.includes("have retainedPorts := ports"));
 ck("no new caller assumption",C[1].header.slice(0,C[1].header.indexOf(" :\n"))===prior.slice(0,prior.indexOf(" :\n")));
 ck("query event counts",[I.source.match(/^#print axioms /gm)?.length,I.source.match(/^#check /gm)?.length||0,I.full.match(/^example |^#print axioms /gm)?.length,I.imported.match(/^#print axioms /gm)?.length].join(",")==="2,0,4,2");
 ck("no proof escape or unsupported tactic",!/(^|\n)\s*(axiom|opaque)\b|\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"")));
 for(const[name,row]of Object.entries(B.providers))ck("literal qualified provider "+name,eq(P.providers[name],row));
 ck("85 qualified unchanged",Object.keys(P.providers).length===85&&P.provider_count===85&&P.original_provider_count===83&&P.accepted_followon_provider_count===2);
 ck("exact pending ports mathematical contract",eq({...P.pending_providers[parent],source_review:undefined},{...B.targets[0],source_review:undefined}));
 ck("exact middle-history pending row",eq(P.pending_providers["P196.Direct196Overflow.COneAOneG42MiddleKHistory"],B.pending_providers["P196.Direct196Overflow.COneAOneG42MiddleKHistory"]));
 const rebind=P.first_live_repair_rebind,repair="P196.Direct196Overflow.COneAOneG47FirstLiveEighth";
 ck("only FirstLive measured source replaced",eq(rebind.old_binding,B.pending_providers[repair])&&eq(rebind.new_binding,P.pending_providers[repair])&&P.pending_providers[repair].source.git_blob==="4d26395b9cae139a60713d151d7dd2d7a865fe62");
 ck("FirstLive public contracts unchanged",eq(rebind.old_binding.audit,rebind.new_binding.audit)&&eq(rebind.old_binding.imported_audit,rebind.new_binding.imported_audit)&&eq(rebind.old_binding.contracts,rebind.new_binding.contracts));

 const rows={...P.providers,...P.pending_providers,[module]:T},standard=new Set(P.standard_roots),seen=new Set();
 const visit=n=>{if(standard.has(n)||seen.has(n))return;seen.add(n);(P.graph[n]||[]).forEach(visit)};visit(module);
 ck("89 reachable nodes",seen.size===89&&Object.keys(rows).length===89&&P.node_count===89&&P.reachable_node_count===89);
 ck("all graph edges exact",Object.entries(rows).every(([n,r])=>eq(P.graph[n],r.imports)));
 ck("152 project edges",Object.values(P.graph).flat().filter(n=>!standard.has(n)).length===152&&P.project_import_edges===152);
 const order=new Map(P.topological_order.map((n,i)=>[n,i]));
 ck("complete topological graph",order.size===89&&Object.entries(P.graph).every(([n,deps])=>deps.every(d=>standard.has(d)||order.get(d)<order.get(n))));
 ck("one target three pending",P.target_count===1&&P.pending_provider_count===3&&Object.keys(P.pending_providers).length===3);
 ck("only exact ports import",eq(T.imports,[parent])&&I.source.startsWith("import "+parent+"\n"));
 ck("source-only object unset",T.object===null&&Object.values(P.pending_providers).every(x=>x.object===null));
 ck("no native inverse pruning claim",[P.native_calls,P.provider_replays,P.inverse_calls,P.pruning_calls,P.scalar_enumerations].every(x=>x===0));
 for(const phrase of [
  "m (i-1)=9 ∧ carry m i=0 ∧ carry m (M-i)=1 ∧ carry l (L-i)=1",
  "(width : M+1=L)","(adM : Admissible M m) (adL : Admissible L l)",
  "(image : ∀ j,j<L → nextColumns m M j=l j)",
  "(i : Nat) (positive : 0<i) (inside : i<M)",
  "∀ k,start+k≤M → DualNineState m l M L (start+k)",
  "have finalLow : carry m M=0 := finalState.2.1",
  "have lowZero : carry (columnSum m M) 9=0",
  "exactM adM adL oneM mapM (by decide) (by omega)",
  "exact ⟨mNine,low10M,far10M,far10L⟩",
  "11≤n ∧ l 9≤m 8%10+10 ∧ k 9≤2*(m 8%10)+2",
  "(m 8=2 → nextColumns k n 9≤12)",
  "(m 8=3 → nextColumns k n 9≤16)",
  "(m 8=11 → nextColumns k n 9≤9)",
  "(m 8=12 → nextColumns k n 9≤13)",
  "(k 8=0 → nextColumns k n 9≤12)",
  "nextColumns k n 9≤16"
 ])ck("exact proof/type obligation "+phrase,I.source.includes(phrase));
 const rebuilt=new Function(I.builder)()({parent_plan:I.parent_plan,repair_plan:I.repair_plan,source:I.source,full:I.full,imported:I.imported,contracts:I.contracts},H);
 ck("complete deterministic plan rebuild",JSON.stringify(rebuilt,null,2)+"\n"===I.plan);
 return {schema:"P196_G42_MIDDLE_NEXT_AUTHOR_COMPARISON_V1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,lean:"NOT_RUN_SOURCE_ONLY_UNCOMPILED",native_calls:0,provider_replays:0,inverse_calls:0,pruning_calls:0,scalar_enumerations:0};
};