return function(I,H){
const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),ws=s=>s.replace(/\s+/g,"");
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=(raw,p)=>["bytes","sha256","git_blob"].every(k=>H.pin(raw)[k]===p[k]);
const P=JSON.parse(I.plan),B=JSON.parse(I.basis),T=P.targets[0],C=JSON.parse(I.cycle),ns="Direct196Overflow.BSavedSevenPathEighthObstructions.";
for(const[k,p]of [["source",T.source],["full",T.audit],["imported",T.imported_audit],["basis",P.provider_authority_basis],["foundation",P.providers["P196.Foundations.LychrelDigitSums"].source],["actual_prefix",P.providers["P196.Agent104P620Witness.ActualPrefix"].source]])check("exact pin:"+k,pin(I[k],p));
check("original cycle pin",H.pin(I.cycle).git_blob==="f239821f2a7ff44ab0478a60ebbb3c3557ecfa61");
check("old source pin",H.pin(I.old).git_blob==="c726b4aa53aac67115e9cefd5b38126c337b40a4");
check("audit-only selected change",I.source.replace("#print axioms SevenRow\n#print axioms PhysicalStep\n","")===I.old);
check("three literal original providers",Object.keys(P.providers).length===3&&eq(P.providers,B.providers));
check("no pending providers",P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
check("target remains source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
check("minimal4nodes3edges",P.node_count===4&&P.reachable_node_count===4&&P.project_import_edges===3);
const seen=new Set(),visit=m=>{if(seen.has(m)||!P.graph[m])return;seen.add(m);P.graph[m].forEach(visit);};visit(T.module);
check("complete reachable project closure",seen.size===4&&Object.keys(P.graph).every(m=>seen.has(m)));
for(const[m,ds]of Object.entries(P.graph))for(const d of ds)if(P.graph[d])check("topological:"+d+"->"+m,P.topological_order.indexOf(d)<P.topological_order.indexOf(m));
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
check("exact selected import",eq(imports(I.source),["P196.Agent104P620Witness.ActualPrefix"]));
for(const[k,m]of [["foundation","P196.Foundations.LychrelDigitSums"],["actual_prefix","P196.Agent104P620Witness.ActualPrefix"]])check("original imports:"+k,eq(imports(I[k]),P.providers[m].imports));
const names=["saved_bridge_three_edges_impossible","saved_cycle_four_edges_impossible","SevenRow","PhysicalStep"];
check("ordered public queries",eq(T.query_names,names.map(n=>ns+n)));
check("ordered4/0/8/4",eq(T.source_stage_query_contract,[4,0,8,4]));
for(const k of ["source","full","imported"])check(k+" exact axiom queries",eq([...I[k].matchAll(/^#print axioms\s+([^\n]+)/gm)].map(m=>m[1].trim().replace(ns,"")),names));
check("four imported types",eq([...I.imported.matchAll(/^#check\s+([^\n]+)/gm)].map(m=>m[1].trim()),names.map(n=>ns+n)));
for(const c of T.contracts.filter(c=>!c.name.endsWith("saved_bridge_three_edges_impossible"))){
const short=c.name.slice(ns.length),marker=(c.kind==="definition"?"def ":"theorem ")+short;
const begin=I.source.indexOf(marker)+marker.length,end=I.source.indexOf(":=",begin);
check("selected literal header:"+short,begin>=marker.length&&ws(I.source.slice(begin,end))===ws(c.header));
if(c.kind==="definition"){const stop=I.source.indexOf("\n\n",end+2);check("predicate literal body:"+short,ws(I.source.slice(end+2,stop))===ws(c.body));
check("full predicate equality:"+short,ws(I.full).includes(ws("example "+c.header.replace(/:\s*Prop\s*$/,"")+": "+c.name+" "+c.arguments+" = ("+c.body+") := rfl")));
}else check("full cycle literal type/application",ws(I.full).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));
}
const hs=["room_eight","nongrowing_far_zero","reflected_zero_bounds","nongrowing_low_zero_bound","growing_nine_eight_lower","growing_seven_small","nongrowing_one_small","growing_eighteen_lower"];
check("eight private helpers",eq([...I.source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),hs));
const rows=[[12,16,6,7,2,18,14],[6,8,3,3,11,8,17],[15,11,10,11,18,9,7],[7,15,14,15,8,14,13],[16,17,6,18,9,4,18]];
check("exact original cycle7-11",eq(C.cycle.slice(7,12),rows)&&C.cycle.length===200&&C.cycle_edges===199);
const cc=T.contracts.find(c=>c.name.endsWith("saved_cycle_four_edges_impossible"));
for(const[i,row]of rows.entries())check("cycle retained row"+i,ws(cc.header).includes("["+row.join(",")+"]"));
for(const[a,b]of [["C","B"],["D","C"],["E","D"],["F","E"]])check("full physical step:"+a+"->"+b,ws(cc.header).includes("PhysicalStepn"+a+"n"+b+"q"+a+"q"+b));
for(const[n,s]of I.api)check("original API:"+n,ws(I.foundation).includes(ws(s)));
check("original wordPrefix",I.actual_prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
for(const[n,s]of I.local)check("selected arithmetic join:"+n,ws(I.source).includes(ws(s)));
const clean=I.source.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
check("no proof holes or new axioms",!/(?:^|[^\w])(?:sorry|admit|axiom|unsafe)(?:$|[^\w])/m.test(clean));
return {schema:"P196_SAVED_SEVEN_EIGHTH_HELPERS_CYCLE_PEER_V1",status:checks.every(x=>x.ok)?"CLOSED_SOURCE_API_ONLY":"OPEN_SOURCE_FINDING",checks:checks.length,failures:checks.filter(x=>!x.ok),all:checks,scope:"Eight private helper statements/arithmetic, predicates and saved_cycle_four_edges_impossible proof; exact defining APIs and three literal original provider rows. Root owns distinct bridge theorem review.",Lean:"NOT_RUN",inverse_or_orbit_enumerations:0,provider_proof_replays:0};
}