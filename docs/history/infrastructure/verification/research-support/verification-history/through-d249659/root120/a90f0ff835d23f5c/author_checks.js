return function check(F,H,solve) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(b,p)=>H.utf8(b).length===p.bytes&&H.sha256(b)===p.sha256;
 const S=F["BFiveSixFiveSelectedReturn.lean"],A=F["BFiveSixFiveSelectedReturn.full1.audit.lean"],P=JSON.parse(F["dependency_plan.json"]),B=JSON.parse(F["reference/original138_plan.json"]),C=JSON.parse(F["public_contracts.json"]),U=JSON.parse(F["direct_utility_reuse.json"]),E=JSON.parse(F["scalar_evidence.json"]);
 ck("complete selected source pin",pin(S,P.target.source));ck("complete full1 predicate audit pin",pin(A,P.target.audit));
 ck("source-only target",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0);
 ck("one complete theorem and one predicate",C.theorems.length===1&&C.definitions.length===1&&P.target.full_theorem_count===1&&P.target.definition_count===1);
 ck("no admitted/custom axioms or unavailable tactic",!(/\b(sorry|admit|axiom|by_contra)\b/).test(S));
 ck("literal exact imports",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),P.target.imports));
 ck("source assembly exact",["prefix","growing","predicate","public"].map(k=>F["assembly/"+k+".lean.part.txt"]).join("")===S);
 ck("one actual predecessor selection",(S.match(/ZeroGapASecondActual.previous_columns/g)||[]).length===1);
 ck("complete source prints",[...S.matchAll(/^#print axioms /gm)].length===2);
 ck("complete audit prints",[...A.matchAll(/^#print axioms /gm)].length===2);
 ck("two audit examples",[...A.matchAll(/^example\b/gm)].length===2);
 for(const t of C.theorems){
  ck("whole source public type "+t.name,S.includes(t.header+" := by"));
  ck("whole audited public type "+t.name,A.includes("example"+t.audit_type+" :=\n  _root_."+t.name+" "+t.callers.join(" ")));
  ck("only namespace qualification in audited type",t.audit_type.replace("_root_.Direct196Overflow.BFiveSixFiveSelectedReturn.FiveSixFiveEarlierAt","FiveSixFiveEarlierAt")===t.raw_type);
  ck("no added room or clock entrance",!/(?:room|clock|positive|[4-9]≤n|0<t)/.test(t.raw_type));
  ck("public source axiom print",S.includes("#print axioms "+t.local_name+"\n"));
 }
 for(const d of C.definitions){
  ck("literal full predicate declaration",S.includes(d.full_declaration));
  ck("literal expanded predicate audit",A.includes("("+d.body+") := rfl"));
  ck("predicate axiom prints",S.includes("#print axioms "+d.local_name+"\n")&&A.includes("#print axioms _root_."+d.name));
 }
 ck("literal138 accepted inventory",Object.keys(P.providers).length===138&&Object.keys(B.providers).length===138);
 for(const[m,r]of Object.entries(P.providers)){ck("whole old accepted row "+m,same(r,B.providers[m]));ck("full imported graph row "+m,same(P.graph[m],r.imports));}
 const pendingPaths={
  "P196.Direct196Overflow.BFiveSixFiveSupportingBounds":"parents/supporting",
  "P196.Direct196Overflow.BFourteenOneFourImpossible":"parents/fourteen_one_four",
  "P196.Direct196Overflow.BFourteenOneThirteenFourthZero":"parents/fourteen_one_thirteen"
 };
 ck("exact three pending parents",Object.keys(P.pending_providers).length===3&&P.pending_provider_count===3);
 for(const[m,path]of Object.entries(pendingPaths)){
  const r=P.pending_providers[m],pp=JSON.parse(F[path+"/dependency_plan.json"]);
  ck("pending parent complete source "+m,pin(F[path+"/source.lean.txt"],r.source));
  ck("pending parent complete audit "+m,pin(F[path+"/audit.lean.txt"],r.audit));
  ck("pending status not accepted "+m,r.status==="SOURCE_ONLY_UNCOMPILED_PENDING_PARENT"&&r.accepted_object===null);
  ck("parent full endpoint metadata "+m,same(r.theorem_endpoints,pp.target.theorem_endpoints)&&same(r.definition_endpoints,pp.target.definition_endpoints));
  ck("parent whole accepted subset "+m,Object.entries(pp.providers).every(([n,p])=>same(p,P.providers[n])));
  ck("parent imports literal "+m,same(r.imports,pp.target.imports));
 }
 const seen=new Set(),active=new Set(),cycles=[];const visit=m=>{if(!m.startsWith("P196."))return;if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;active.add(m);for(const d of P.graph[m]||[])visit(d);active.delete(m);seen.add(m);};visit(P.target.module);
 ck("exact142 reachable project nodes",seen.size===142&&Object.keys(P.graph).length===142);
 ck("no cycles",cycles.length===0);
 ck("no unused accepted or pending provider",[...Object.keys(P.providers),...Object.keys(P.pending_providers)].every(x=>seen.has(x)));
 ck("full topological order",P.topological_order.length===142&&new Set(P.topological_order).size===142);
 for(const[m,deps]of Object.entries(P.graph))ck("topological dependency "+m,deps.filter(x=>x.startsWith("P196.")).every(x=>P.topological_order.indexOf(x)<P.topological_order.indexOf(m)));
 for(const[path,b]of Object.entries(F))if(path.startsWith("reference/P196.")&&path.endsWith(".lean.txt")){const m=path.slice(10,-9),r=P.providers[m];ck("complete accepted source "+m,!!r&&pin(b,r.source));ck("accepted source import text "+m,!!r&&same([...b.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),r.imports));}
 ck("three accepted private references",U.accepted_private_names===3&&U.accepted_entries.filter(x=>x.private).length===3);
 ck("zero accepted proof copies",U.compiled_accepted_proof_copies===0);
 for(const u of U.accepted_entries){
  const b=F["reference/"+u.module+".lean.txt"];
  ck("exact accepted API header "+u.name,b.includes(u.raw_declaration_header+" :="));
  ck("accepted API visibility "+u.name,u.raw_declaration_header.startsWith(u.private?"private ":u.kind+" "));
  ck("direct candidate accepted API use "+u.name,S.includes(u.private?u.name+"]":u.name));
 }
 for(const u of U.pending_entries){
  const path=pendingPaths[u.module];ck("exact pending API header "+u.name,F[path+"/source.lean.txt"].includes(u.raw_declaration_header+" :="));
  ck("qualified pending call "+u.name,S.includes("_root_."+u.module.slice(5)+"."+u.name));
 }
 for(const e of E.raw_and_selected){
  const raw=solve(e.current),selected=raw.filter(r=>r.mode==="G"&&r.head[1]===10&&r.head[2]===4&&r.head[3]<=9);
  ck("all original scalar alternatives k"+e.k,same(raw,e.raw));
  ck("selected original scalar rows k"+e.k,same(selected,e.selected));
  ck("selected source/physical ports k"+e.k,selected.every(r=>same(r.head,[14,10,4,5+4*e.k])&&same(r.low,[1,1,0,0])&&same(r.far.slice(0,3),[1,0,e.k])&&r.far[3]>=e.k));
  ck("retained reflected bit options k"+e.k,same([...new Set(selected.map(r=>r.far[3]))],e.k===0?[0,1]:[1]));
  ck("all four actual cut delays k"+e.k,selected.every(r=>same(r.head.map((q,i)=>(q+r.far[i])%10),[5,0,4+e.k,(5+4*e.k+r.far[3])%10])));
 }
 for(const e of E.width_corner_examples){
  const R=e.q.length,c=[0];for(const q of e.q)c.push(Math.floor((q+c[c.length-1])/10));
  const image=[1+e.q[0]%10];for(let i=1;i<4;i++)image.push((e.q[i]+c[i])%10+(e.q[i-1]+c[R-i])%10);
  ck("whole local symmetric boundary k"+e.k+"f"+e.f,e.q.every((q,i)=>q<=18&&q===e.q[R-1-i]&&(i!==R-1-i||q%2===0)));
  ck("physical boundary carries k"+e.k+"f"+e.f,same(c,e.carry)&&c[R]===1&&same(c.slice(1,5),[1,1,0,0])&&same([c[R-1],c[R-2],c[R-3],c[R-4]],[1,0,e.k,e.f]));
  ck("local boundary output k"+e.k+"f"+e.f,same(image,[5,6,5,9+5*e.k])&&!e.actual_occurrence_claimed);
 }
 ck("small width uses actual public first_steps",S.includes("Lychrel196.first_steps.1")&&S.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
 ck("small width avoids outside-digit-zero claim",!S.includes("d 3=0")&&!S.includes("d 3 = 0"));
 ck("same physical final bit preserved",C.definitions[0].body.includes("f<2 ∧ k≤f")&&C.definitions[0].body.includes("carry (columnSum r R) (R-4)=f"));
 ck("R8 k0 corner preserved",C.definitions[0].body.includes("8≤R")&&C.definitions[0].body.includes("(R=8 → f=0)")&&C.definitions[0].body.includes("(k=1 → 9≤R)"));
 ck("whole inherited growing tail",C.definitions[0].body.includes("OverflowTail [6,5,9+5*k] (segment (columnSum r R) 1 3) 14 1 1"));
 ck("no false whole10459 claim",!/^theorem\s+.*ten_four_five_nine.*impossible/m.test(S));
 return {schema:"p196.executed_selected565_author_checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_NATIVE_PENDING":"AUTHOR_CHECK_FAILURE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,independent_review:false,native_actions:0,provider_replays:0,provider_rebuilds:0,object_reads:0,original_transition_queries:0};
};