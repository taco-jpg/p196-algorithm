return function audit(I,H){
"use strict";
const checks=[]; const check=(name,ok)=>checks.push({name,pass:!!ok});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [name,pin]of Object.entries(I.pins))check("whole input pin "+name,eq(H.pin(I[name]),pin));
const p=JSON.parse(I.plan),old=JSON.parse(I.parentPlan),cs=JSON.parse(I.contracts),s=I.source,f=I.full,a=I.imported,t=p.targets[0],c=cs[2];
check("three literal public contracts",cs.length===3&&eq(cs,t.contracts));
check("selected target pins",eq(t.source,H.pin(s))&&eq(t.audit,H.pin(f))&&eq(t.imported_audit,H.pin(a)));
check("exact theorem declaration",s.includes("theorem actual_middle_k_ports\n    "+c.header+" := by"));
check("full theorem typed application",f.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
for(const d of cs.slice(0,2)){
 const short=d.name.split(".").pop();const norm=x=>x.replace(/\s+/g," ").trim();
 check("definition literal "+short,norm(s).includes(norm("def "+short+" "+d.header+" : Prop := "+d.body)));
 check("typed Iff body "+short,f.includes(d.name+" "+d.arguments+" ↔\n    ("+d.body+") := Iff.rfl"));
}
for(const d of cs){
 const short=d.name.split(".").pop();
 check("source axiom query "+short,s.includes("#print axioms "+short+"\n"));
 check("full axiom query "+short,f.includes("#print axioms "+d.name+"\n"));
 check("imported type+axiom queries "+short,a.includes("#check "+d.name+"\n#print axioms "+d.name+"\n"));
}
const oldContract=old.targets[0].contracts[0],oldResult=oldContract.header.slice(oldContract.header.indexOf("    10≤n"));
check("whole prior existential retained",c.header.includes(oldResult+" ∧\n      MiddlePortsAt"));
check("caller only adds fourteen and small",c.header.slice(0,c.header.indexOf("    10≤n")).replace("\n    (fourteen : columnSum d n 7=14)\n    (small : columnSum d n 8=0 ∨ columnSum d n 8=2)","")===oldContract.header.slice(0,oldContract.header.indexOf("    10≤n")));
check("one actual ancestor supplier",(s.match(/COneAOneG42MiddleKHistory\.actual_middle_k_ancestors/g)||[]).length===1);
check("SAME full tuple returned",s.includes("exact ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,\n    mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV,ports⟩"));
check("no new inverse or raw predecessor",!s.includes("previous_raw")&&!s.includes("fastPrefixPredecessors")&&!s.includes("previous_columns"));
const privateBlock=I.natDraft.slice(I.natDraft.indexOf("private theorem flat_fourteen"),I.natDraft.lastIndexOf("end Direct196Overflow")).trim();
check("six private Nat lemmas literal from saved draft",s.includes(privateBlock)&&(privateBlock.match(/private theorem/g)||[]).length===6);
const heads={l:[3,10,11,14,0,10,18],m:[12,7,4,9,10,18,18],v:[6,3,12,4,5,9,9]};
for(const [row,head]of Object.entries(heads))for(let i=0;i<7;i++){
 const W=row.toUpperCase();
 check("SAME head extraction "+row+i,s.includes("have "+row+i+" : columnSum "+row+" "+W+" "+i+"="+head[i]+" :=")&&s.includes("congrArg (fun w : List Nat => w.getD "+i+" 0) head"+W));
}
for(const row of ["L","M","V"])for(const i of [7,8]){
 const low=row.toLowerCase();
 check("own-width reflected recurrence "+row+i,s.includes("folded_carry_transition (columnSum "+low+" "+row+") "+row+" "+i+"\n    (by omega) ad"+row+".2.2.2.1).2"));
 check("SAME full emission map "+row+i,s.includes("map"+row+" "+i+" (by omega)"));
 check("own reflected index "+row+i,s.includes("show "+row+"-1-"+i+"="+row+"-"+(i+1)+" by omega"));
}
check("private accepted Lift declaration",I.lift.includes("private theorem growing_emission")&&I.lift.includes("(q i+carry q i)%10+(q (i-1)+carry q (n-i))%10"));
check("private Lift exact namespace",s.includes("let supplier := `P196.Direct196Overflow.EighthBoundaryLift")&&s.includes("let space := `Direct196Overflow.EighthBoundaryLift")&&s.includes("Lean.mkPrivateNameCore"));
for(const i of [7,8])check("SAME growing actual M "+i,s.includes("(columnSum m M) M "+i+" adM (by decide) (by omega) oneM"));
for(const phrase of ["reverse7L emitted7L","reverse8L small emitted8L","reverse7M emitted7M","reverse8M lEight emitted8M","reverse7V mSeven emitted7V","reverse8V mEight emitted8V"])check("exact scalar premises "+phrase,s.includes(phrase));
check("all nineteen carry/coefficient fields retained",s.includes("⟨lSeven,lEight,low7L,far7L,low8L,far8L,low9L,far9L,\n      low7M,low8M,far7M,low9M,far8M,low7V,low8V,far7V,cut8V,low9V,far9V,portCases⟩"));
const expected=[[0,9,7,2,3,11],[0,9,7,11,3,15],[0,9,16,2,8,1],[0,9,16,11,8,5],[2,10,7,3,3,11],[2,10,7,12,3,16],[2,10,16,3,8,1],[2,10,16,12,8,6]];
for(const [i,v]of expected.entries())check("exact correlated tuple "+i,cs[0].body.includes("("+["k8","l8","m7","m8","v7","v8"].map((k,j)=>k+"="+v[j]).join(" ∧ ")+")"));
check("exact eight alternatives",(cs[0].body.match(/\) ∨/g)||[]).length===7);
check("no reserved cases binder",!s.includes("have cases :"));
check("no proof escape",! /\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
check("source-only explicit status",s.includes("SOURCE_ONLY_UNCOMPILED")&&t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
for(const [name,row]of Object.entries(old.providers))check("literal qualified prior row "+name,eq(p.providers[name],row));
check("literal accepted Lift row",eq(p.providers[I.qualifiedLift.module],I.qualifiedLift));
for(const [name,row]of Object.entries(old.pending_providers))check("literal prior pending row "+name,eq(p.pending_providers[name],row));
check("literal middle selector pending target",eq(p.pending_providers[old.targets[0].module],old.targets[0]));
const all={...p.providers,...p.pending_providers,[t.module]:t},names=Object.keys(all),standard=new Set(p.standard_roots),reached=new Set();
function visit(n){if(standard.has(n))return;if(reached.has(n))return;reached.add(n);for(const d of p.graph[n]||[])visit(d);}visit(t.module);
check("88 project nodes all reachable",names.length===88&&reached.size===88&&names.every(n=>reached.has(n)));
const positions=new Map(p.topological_order.map((n,i)=>[n,i]));
let edges=0,missing=[],order=[];
for(const n of names){const deps=p.graph[n]||[];if(!eq(deps,all[n].imports))missing.push("imports:"+n);for(const d of deps){if(standard.has(d))continue;edges++;if(!all[d])missing.push(d);if(!(positions.get(d)<positions.get(n)))order.push([n,d]);}}
check("literal graph imports and providers",missing.length===0);check("topological dependency order",order.length===0);
check("151 project edges",edges===151&&p.project_import_edges===151);
check("85 qualified and two pending",Object.keys(p.providers).length===85&&Object.keys(p.pending_providers).length===2&&p.provider_count===85&&p.pending_provider_count===2);
check("counts and standard roots",p.node_count===88&&p.reachable_node_count===88&&p.target_count===1&&eq(p.standard_roots,["Lean","Std"]));
check("3/0/6/3 ordered events",eq(p.ordered_native_events,[3,0,6,3]));
check("two predicates one theorem",t.definition_endpoints.length===2&&t.theorem_endpoints.length===1&&t.full_literal_declarations===3&&t.full_theorem_count===1&&t.predicate_bodies===2);
check("literal source imports",eq([...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),t.imports));
check("no execution claims",p.native_calls===0&&p.provider_replays===0&&p.inverse_calls===0&&p.pruning_calls===0);
const failed=checks.filter(x=>!x.pass);
return {schema:"P196_G42_MIDDLE_K_PORTS_AUTHOR_RESULT_V1",status:failed.length?"FAIL_SOURCE_AUTHOR_CHECK":"PASS_SOURCE_AUTHOR_CHECK_ONLY",passed:checks.length-failed.length,failed:failed.length,failures:failed.map(x=>x.name),checks,native_calls:0,kernel_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0,qualification:"Text/source/API/graph inspection only; no Lean elaboration or kernel acceptance. Eight alternatives are necessary cases on the SAME actual ancestors, not attainment or earlier-N exclusion."};
};