function peerNeutralSeventhLate(i,H){
const checks=[];const add=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
const get=(s,n)=>{const a=s.search(new RegExp("^(?:(?:private )?theorem|def) "+n+"\\b","m"));if(a<0)throw Error(n);const z=s.slice(a),b=z.slice(1).search(/\n(?:(?:private )?(?:theorem|def)\s|end\s)/);return(b<0?z:z.slice(0,b+1)).trim();};
const body=s=>s.slice(s.indexOf(":=")+2).trim(),header=s=>s.slice(0,s.indexOf(":=")).trim();
const s=i.source,f=i.full,a=i.imported,p=JSON.parse(i.plan),wp=JSON.parse(i.widthPlan),op=JSON.parse(i.projectionPlan),ep=JSON.parse(i.earlyPlan),target=p.targets[0];
const mod="P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate",ns=mod.slice(5),early="P196.Direct196Overflow.BTenNonFourteenThirdLate",projection="P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhProjection",cap="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions";
for(const[name,value,key]of[["source",s,"source"],["full",f,"audit"],["imported",a,"imported_audit"]])add("exact selected "+name+" whole pin",eq(H.pin(value),target[key]));
add("exact selected previous Width source",H.pin(i.widthSource).git_blob==="ea1bf2f2f7292d472ec02888c0453d9abad52d07");
add("exact selected original Projection source",H.pin(i.projectionSource).git_blob==="0e17c32edba68486517ad47ce50a2f2e87f2d83a");
add("literal four source imports",eq(s.match(/^import .+$/gm),target.imports.map(n=>"import "+n)));
add("two public two private three predicates",(s.match(/^theorem /gm)||[]).length===2&&(s.match(/^private theorem /gm)||[]).length===2&&(s.match(/^def /gm)||[]).length===3);
add("no placeholders/custom axioms/native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
const stems=["NeutralSeventh","TwoFourteenFourteenSeventeenNineSeventh","FiveNineTenFifteenNineNineSeventh"];
const rename=(v,from,to)=>stems.reduce((acc,n)=>acc.replaceAll(n+from+"At",n+to+"At"),v);
for(const stem of stems){
const d=get(s,stem+"LateAt"),w=rename(get(i.widthSource,stem+"WidthAt"),"Width","Late"),o=rename(get(i.projectionSource,stem+"ProjectionAt"),"Projection","Late");
const end=stem==="NeutralSeventh"?"\n      ∧ 100≤t-1 ∧ 28≤K ∧ 29≤n":"";
add("entire Width predicate retained "+stem,d===w+end);
const extras=stem==="NeutralSeventh"?"\n      ∧ p+a≤1\n      ∧ (columnSum currentDigits n 6=9 → 17≤K ∧ 18≤n)"+end:"";
add("entire Projection predicate retained "+stem,d===o+extras);
add("full predicate equality "+stem,norm(f).includes(norm("= (\n"+body(d)+") := rfl")));
}
const endpoints=target.theorem_endpoints;
for(const name of endpoints){const n=name.split(".").at(-1);add("complete full type "+n,norm(f).includes(norm(header(get(s,n)).replace(/^theorem\s+\S+/,"example"))));add("full axiom query "+n,f.includes("#print axioms "+name));add("imported axiom query "+n,a.includes("#print axioms "+name));}
for(const n of["five_nine_ten_fifteen_nine_nine_seventh","actual_five_nine_ten_fifteen_nine_nine_seventh"]){
const oldName=n.startsWith("actual")?n+"_width":n+"_width_of_history",newName=oldName.replace("_width","_late");
add("unchanged full public caller "+newName,header(get(s,newName))===rename(header(get(i.widthSource,oldName)).replace(oldName,newName),"Width","Late"));
}
add("counts0/2/2 with3 predicate equalities",eq(p.stage_query_counts,{source:0,full:2,imported:2,predicate_equalities:3})&&(s.match(/^#print/gm)||[]).length===0&&(f.match(/^#print axioms/gm)||[]).length===2&&(a.match(/^#print axioms/gm)||[]).length===2&&(f.match(/^example\b/gm)||[]).length===5);
add("accepted cap applied to SAME source",s.includes(cap+".actual_ten_fifteen_ten_impossible\n          (t-1) K e canE sourceThree)"));
const current=get(s,"late_neutral_history"),prior=get(i.widthSource,"width_neutral_history");
const firstPorts=x=>x.slice(x.indexOf("  have firstPorts"),x.indexOf("\n  have ",x.indexOf("  have firstPorts")+4));
add("firstPorts proof literal from prior Width",firstPorts(current)===firstPorts(prior));
add("same sourceOuter sourceThird extracted from source5",s.includes("congrArg (fun xs : List Nat => xs.getD 0 0) source5")&&s.includes("congrArg (fun xs : List Nat => xs.getD 2 0) source5")&&s.includes("have sourceThird : columnSum e K 2≠14 := by omega"));
add("new helper call uses SAME source canE",s.includes("actual_ten_nonfourteen_third_late (t-1) K e canE sourceOuter sourceThird"));
add("new width derived from inherited K+1=n",s.includes("have currentWide : 29≤n := by omega")&&s.includes("have physicalWidth : columnSum currentDigits n 6=9 → 17≤K ∧ 18≤n := by\n    intro _\n    exact ⟨by omega,by omega⟩"));
add("all five additions within SAME original existential",s.includes("currentLower,currentUpper,nine,firstPorts,physicalWidth,sourceLate,sourceWide,currentWide⟩"));
add("no extra private neutral assumptions",header(current).includes("(history : NeutralSeventhProjectionAt t n d parentDigits currentDigits)")&&!/\b(middleAd|middleMap|middleZero|lowP6|lowR6)\s*:/.test(header(current)));
add("parent passes SAME neutral branch",s.includes("intro c0 a0\n  exact late_neutral_history (t-1) n e d currentDigits (neutral c0 a0)"));
add("original actual source theorem reused",s.includes("(actual_five_nine_ten_fifteen_nine_nine_seventh_projection t n d room can head)"));
add("all154 previous provider rows literal",Object.keys(p.providers).length===154&&Object.keys(wp.providers).length===154&&Object.entries(wp.providers).every(([n,r])=>eq(p.providers[n],r)));
add("all153 original Projection provider rows literal",Object.keys(op.providers).length===153&&Object.entries(op.providers).every(([n,r])=>eq(p.providers[n],r)));
add("all12 original Projection pending rows literal",Object.keys(op.pending_providers).length===12&&Object.entries(op.pending_providers).every(([n,r])=>eq(p.pending_providers[n],r)));
add("original Projection target promoted unchanged",eq(p.pending_providers[projection],op.targets[0]));
add("early helper promoted unchanged",eq(p.pending_providers[early],ep.targets[0]));
add("all27 original early-provider identities preserved",Object.entries(ep.providers).length===27&&Object.entries(ep.providers).every(([n,r])=>eq(p.providers[n],r)));
add("previous Width and physical core absent from dependencies",!p.pending_providers["P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhWidth"]&&!p.pending_providers["P196.Direct196Overflow.BNeutralSeventhPhysicalWidth"]&&!Object.keys(p.graph).some(n=>/BFiveNineTenFifteenNineNineSeventhWidth|BNeutralSeventhPhysicalWidth/.test(n)));
add("original accepted cap exact source",H.pin(i.capSource).git_blob==="08b3b48982804a2b470a94dcd5ad9677af1615d6"&&eq(H.pin(i.capSource),p.providers[cap].source));
add("accepted cap API has no extra width or clock premise",get(i.capSource,"actual_ten_fifteen_ten_impossible").includes("(t W : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d W)\n    (word : wordPrefix (columnSum d W) 3=[10,15,10]) : False"));
const nodes={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(r=>[r.module,r]))},names=Object.keys(nodes),edges=Object.entries(p.graph).flatMap(([n,es])=>es.filter(x=>x.startsWith("P196.")).map(x=>[n,x])),order=new Map(p.topological_order.map((n,k)=>[n,k]));
add("154+14+1=169 exact nodes257 project edges",Object.keys(p.pending_providers).length===14&&p.targets.length===1&&names.length===169&&p.node_count===169&&edges.length===257&&p.project_import_edges===257);
add("all graph rows literal declared imports",names.length===Object.keys(p.graph).length&&names.every(n=>eq(p.graph[n],nodes[n].imports)));
add("all project edges resolved",edges.every(([n,d])=>nodes[n]&&nodes[d]));
add("complete unique topological order",p.topological_order.length===169&&order.size===169&&names.every(n=>order.has(n))&&edges.every(([n,d])=>order.get(d)<order.get(n)));
const seen=new Set();function walk(n){if(seen.has(n))return;seen.add(n);for(const d of p.graph[n]||[])if(d.startsWith("P196."))walk(d);}walk(mod);
add("168 reachable nodes256 reachable edges",seen.size===168&&p.reachable_node_count===168&&edges.filter(([n,d])=>seen.has(n)&&seen.has(d)).length===256);
add("pending target null objects and uncompiled",p.status==="SOURCE_ONLY_UNCOMPILED"&&[...Object.values(p.pending_providers),...p.targets].every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
add("native actions0 accepted provider replays0",p.native_actions===0&&p.accepted_provider_replays===0);
return{schema:"p196-neutral-seventh-late-distinct-source-peer-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,coverage:{complete_predicates_compared_twice:3,full_theorem_types:2,predicate_equalities:3,source_full_imported_queries:[0,2,2],literal_old_provider_rows:154,literal_old_pending_rows:12,total_nodes:169,project_edges:257,reachable_nodes:168,reachable_edges:256},qualification:"Distinct whole consumer/source/API peer. Reviewer authored the imported early helper; separate independent peer49653621802fe374d2650df0cae8d0b96205990c covers that helper. No Lean parser/compiler/kernel ran.",native_invocations:0,provider_replays:0};
}
