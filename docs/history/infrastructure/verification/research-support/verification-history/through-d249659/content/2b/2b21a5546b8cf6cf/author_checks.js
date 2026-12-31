return function check(F,H,solve) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=F["BFiveSixFiveSupportingBounds.lean"],A=F["BFiveSixFiveSupportingBounds.full5.audit.lean"],P=JSON.parse(F["dependency_plan.json"]),B=JSON.parse(F["reference/original138_plan.json"]),C=JSON.parse(F["public_contracts.json"]),U=JSON.parse(F["direct_utility_reuse.json"]),E=JSON.parse(F["scalar_evidence.json"]);
 const pin=(b,p)=>H.utf8(b).length===p.bytes&&H.sha256(b)===p.sha256;
 ck("selected complete source pin",pin(S,P.target.source));
 ck("selected complete full5 audit pin",pin(A,P.target.audit));
 ck("source-only no native",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0);
 ck("138 whole provider records",Object.keys(P.providers).length===138&&Object.keys(B.providers).length===138);
 ck("five complete theorem contracts",C.theorems.length===5&&P.target.full_theorem_count===5);
 ck("zero predicates",P.target.definition_count===0&&C.definitions.length===0);
 ck("source contains no admissions/custom axiom/by_contra",!(/\b(sorry|admit|axiom|by_contra)\b/).test(S));
 ck("literal source import list",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),P.target.imports));
 ck("audit import is target",A.startsWith("import "+P.target.module+"\n"));
 ck("five source prints",[...S.matchAll(/^#print axioms /gm)].length===5);
 ck("five audit full examples",[...A.matchAll(/^example\s*$/gm)].length===5);
 ck("five audit axiom prints",[...A.matchAll(/^#print axioms /gm)].length===5);
 for(const e of C.theorems) {
   ck("complete source header "+e.name,S.includes(e.header+" := by"));
   ck("complete audited type "+e.name,A.includes("example"+e.raw_type+" :=\n  _root_."+e.name+" "+e.callers.join(" ")));
   ck("source axiom print "+e.name,S.includes("#print axioms "+e.local_name+"\n"));
   ck("audit axiom print "+e.name,A.includes("#print axioms _root_."+e.name));
   ck("no room or clock entry guard "+e.name,!/\(\w+\s*:\s*(?:[3456789]≤n|[1234]≤t|0<t)/.test(e.raw_type));
   ck("plan exact raw endpoint "+e.name,P.target.theorem_endpoints.some(x=>x.name===e.name&&x.raw_type===e.raw_type&&same(x.callers,e.callers)));
 }
 for(const [m,r]of Object.entries(P.providers)) {
  ck("literal accepted row "+m,same(r,B.providers[m]));
  ck("literal declared graph imports "+m,same(P.graph[m],r.imports));
 }
 const stack=[],seen=new Set(),cycle=[];
 const walk=m=>{if(stack.includes(m)){cycle.push(m);return;}if(seen.has(m))return;stack.push(m);for(const n of P.graph[m]||[])walk(n);stack.pop();seen.add(m);};
 walk(P.target.module);
 ck("all139 project nodes reachable",[...seen].filter(x=>x.startsWith("P196.")).length===139&&Object.keys(P.graph).length===139);
 ck("no project cycle",cycle.length===0);
 ck("all providers necessary",Object.keys(P.providers).every(m=>seen.has(m)));
 ck("topological order unique",new Set(P.topological_order).size===139&&P.topological_order.length===139);
 for(const [m,imps]of Object.entries(P.graph))ck("topological imports precede "+m,imps.every(i=>P.topological_order.indexOf(i)<P.topological_order.indexOf(m)));
 const standard=new Set();
 for(const r of [...Object.values(P.providers),P.target])for(const i of r.imports)if(!i.startsWith("P196."))standard.add(i);
 ck("only declared Lean/Std roots",same([...standard].sort(),[...P.standard_runtime_roots].sort()));
 for(const [path,body]of Object.entries(F))if(path.startsWith("reference/P196.")&&path.endsWith(".lean.txt")){
  const m=path.slice(10,-9),r=P.providers[m];
  ck("whole donor source pin "+m,!!r&&pin(body,r.source));
  ck("whole donor imports "+m,!!r&&same([...body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),r.imports));
 }
 ck("24 direct utilities",U.entries.length===24);
 ck("five unique private aliases",U.entries.filter(x=>x.private).length===5);
 ck("no compiled donor proof copy",U.accepted_proof_copies===0&&U.entries.every(x=>x.new_mathematical_credit===0&&!x.compiled_helper_body_copy));
 for(const u of U.entries){
   const b=F["reference/"+u.module+".lean.txt"];
   ck("exact donor declaration "+u.name,!!b&&b.includes(u.raw_declaration_header+" :="));
   ck("exact donor visibility "+u.name,u.raw_declaration_header.startsWith(u.private?"private ":"theorem "));
   ck("candidate direct usage "+u.name,S.includes(u.private?u.name+"]":u.name));
 }
 const raw=[];
 for(const [label,prefix,mode,premise,claim]of [
 ["1611_growing",[1,6,11],"G",()=>true,(_r,v)=>v>=5],
 ["31210_growing",[3,12,10],"G",()=>true,(_r,v)=>v<=11],
 ["31212_growing",[3,12,12],"G",()=>true,(_r,v)=>v<=13],
 ["2132_from_1611_bound",[2,13,2],"NG",r=>r.head[3]>=5,(_r,v)=>v>=9],
 ["752_from_31210_bound",[7,5,2],"NG",r=>r.head[3]<=11,(_r,v)=>v<=4],
 ["756_from_31212_bound",[7,5,6],"NG",r=>r.head[3]<=13,(_r,v)=>v<=8],
 ["14104_from_752_bound",[14,10,4],"NG",r=>r.head[3]<=4,(_r,v)=>v<=9],
 ["141013_from_756_bound",[14,10,13],"NG",r=>r.head[3]<=8,()=>false]
 ]){
  const rows=[];
  for(let v=0;v<=18;v++)for(const r of solve([...prefix,v]))if(r.mode===mode&&premise(r))rows.push({current_fourth:v,...r,pass:claim(r,v)});
  ck("reproduced original scalar rows "+label,same(rows,E.tests.find(x=>x.label===label).rows));
  ck("finite scalar consequence "+label,rows.every(x=>x.pass));
  raw.push({label,count:rows.length});
 }
 ck("neutral D9/z0 retained in2132",E.tests.find(x=>x.label==="2132_from_1611_bound").rows.some(x=>x.head[3]===9&&x.far[3]===0&&x.current_fourth===9));
 ck("neutral D9/z1 retained in752",E.tests.find(x=>x.label==="752_from_31210_bound").rows.some(x=>x.head[3]===9&&x.far[3]===1&&x.current_fourth===0));
 ck("width4 retained in312 source",S.includes("by_cases four : n=4")&&S.includes("have reflected := adN.2.2.2.1 3"));
 ck("no pending1414/14113 in core",!S.includes("BFourteenOneFourImpossible")&&!S.includes("BFourteenOneThirteenFourthZero")&&P.pending_provider_count===0);
 return {schema:"p196.executed_source_only_author_checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_NATIVE_PENDING":"AUTHOR_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,original_scalar_summary:raw,native_actions:0,provider_replays:0,provider_rebuilds:0,object_reads:0,original_transition_queries:0};
};