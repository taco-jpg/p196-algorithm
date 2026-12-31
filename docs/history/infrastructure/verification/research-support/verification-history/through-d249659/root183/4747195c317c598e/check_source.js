const H=new Function(I.hash_helper)();
const checks=[];
function need(name,ok,details=null){checks.push({name,pass:!!ok,details});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
for(const [name,row]of Object.entries(I))if(row&&typeof row==="object"&&typeof row.body==="string")need("whole three-pin identity "+name,eq(H.pin(row.body),row.pin));
const S=I.source.body,F=I.full.body,A=I.imported.body,P=JSON.parse(I.plan.body),O=JSON.parse(I.parent_plan.body),C=JSON.parse(I.contract.body);
const mod="P196.Direct196Overflow.BFifteenZeroSixSeventeenFifth";
const ns="Direct196Overflow.BFifteenZeroSixSeventeenFifth";
const parentMod="P196.Direct196Overflow.BFifteenZeroSixSeventeenAncestry";
const par=I.parent_source.body;
const defStart=par.indexOf("def FifteenZeroSixSeventeenHistoryAt");
const defEnd=par.indexOf("\ntheorem actual_fifteen_zero_six_seventeen_ancestry",defStart);
const oldDef=par.slice(defStart,defEnd).trimEnd();
const newStart=S.indexOf("def FifteenZeroSixSeventeenFifthHistoryAt");
const newEnd=S.indexOf("\ntheorem fifteen_zero_six_seventeen_fifth_of_history",newStart);
const newDef=S.slice(newStart,newEnd).trimEnd();
const expectedExtra=" ∧\n    6≤R ∧\n    carry (columnSum z R) (R-4)<2 ∧\n    columnSum v R 4=carry (columnSum z R) (R-4) ∧\n    columnSum v R 4≤1";
need("exact old predicate plus four additions",newDef===oldDef.replace("def FifteenZeroSixSeventeenHistoryAt","def FifteenZeroSixSeventeenFifthHistoryAt")+expectedExtra);
need("one shared five-witness existential",(newDef.match(/∃ e z x y v : Nat → Nat, ∃ R : Nat/g)||[]).length===1);
need("all five canonical clocks unchanged",(newDef.match(/Canonical \(orbit 196/g)||[]).length===5);
need("all five complete maps unchanged",(newDef.match(/∀ i,i</g)||[]).length===5);
need("all five modes unchanged",newDef.includes("carry (columnSum e n) n=0")&&newDef.includes("carry (columnSum z R) R=1")&&["x","y","v"].every(q=>newDef.includes("carry (columnSum "+q+" R) R=0")));
need("no separate replacement witness",S.includes("exact ⟨e,z,x,y,v,R,clock,roomR,width,")&&S.includes("headV,wideR,rbit,terminal,small⟩"));
need("single original ancestry invocation",(S.match(/\.actual_fifteen_zero_six_seventeen_ancestry/g)||[]).length===1);
need("history attachment is public",S.includes("theorem fifteen_zero_six_seventeen_fifth_of_history")&&S.includes("⟩ := history"));
need("original public ancestry theorem not copied",!S.includes("private theorem first_nongrowing")&&!S.includes("private theorem second_growing")&&!S.includes("private theorem fifth_nongrowing"));
const rhs=newDef.slice(newDef.indexOf(" : Prop :=")+" : Prop :=".length).trim();
need("expanded predicate full audit is literal",F.includes("  "+rhs+" := Iff.rfl"));
const pubs=["fifteen_zero_six_seventeen_fifth_of_history","actual_fifteen_zero_six_seventeen_fifth_history"];
for(const name of pubs){
 const at=S.indexOf("theorem "+name+"\n"),end=S.indexOf(" := by",at);
 const header=S.slice(at+("theorem "+name).length,end).trim();
 const plainF=F.split(ns+".").join("");
 need("full literal theorem type "+name,plainF.includes("example\n"+header.replace(/^\s*/,"    ").replace(/^    \(/,"    ("))||plainF.includes("example\n    "+header));
 need("full audit direct application "+name,F.includes("exact "+ns+"."+name));
}
const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
const expected=[...P.targets[0].theorem_endpoints,...P.targets[0].definition_endpoints];
need("full ordered query inventory",eq(prints(F),expected));
need("imported ordered query inventory",eq(prints(A),expected));
need("strict source query inventory empty",prints(S).length===0);
need("both theorem endpoints exact",eq(P.targets[0].theorem_endpoints,pubs.map(n=>ns+"."+n)));
need("two full assertions one predicate",P.targets[0].full_theorems===2&&P.targets[0].predicate_bodies===1);
need("source imports exact",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Lean",parentMod]));
for(const k of Object.keys(O.providers))need("literal inherited provider "+k,eq(P.providers[k],O.providers[k]));
need("124 inherited rows only",Object.keys(P.providers).length===124);
for(const [k,row]of Object.entries(O.pending_providers))need("literal inherited pending "+k,eq(P.pending_providers[k],row));
need("selected ancestry row whole pending",eq(P.pending_providers[parentMod],O.targets[0]));
need("both pending objects null",Object.values(P.pending_providers).length===2&&Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
need("new target null object",P.targets.length===1&&P.targets[0].module===mod&&P.targets[0].object===null);
for(const[k,v]of Object.entries(O.graph))need("literal project edge list "+k,eq(P.graph[k],v));
need("one new project graph edge plus literal Lean import",eq(P.graph[mod],["Lean",parentMod]));
const allRows={...P.providers,...P.pending_providers,[mod]:P.targets[0]};
for(const [m,row]of Object.entries(allRows))need("complete imports match graph "+m,eq(row.imports,P.graph[m]));
const topo=P.topological_order,pos=new Map(topo.map((x,i)=>[x,i]));
need("topological order preserved",eq(topo.slice(0,-1),O.topological_order)&&topo.at(-1)===mod);
let allTopo=true;for(const[k,deps]of Object.entries(P.graph))for(const d of deps)if(!P.standard_roots.includes(d)&&(!pos.has(d)||pos.get(d)>=pos.get(k)))allTopo=false;
need("all graph edges topological",allTopo);
const reached=new Set();function visit(x){if(P.standard_roots.includes(x)||reached.has(x))return;reached.add(x);for(const d of P.graph[x]||[])visit(d);}visit(mod);
need("minimal closed graph127",reached.size===127&&Object.keys(P.graph).length===127&&P.node_count===127&&P.reachable_node_count===127);
need("exact195 projected edges",Object.values(P.graph).flat().filter(d=>!P.standard_roots.includes(d)).length===195&&P.project_import_edges===195);
need("minimal closure uses all exact nodes",eq(P.minimal_target_closures[mod],topo)&&[...reached].every(x=>pos.has(x)));
need("source pin target",eq(P.targets[0].source,I.source.pin));
need("full pin target",eq(P.targets[0].audit,I.full.pin));
need("imported pin target",eq(P.targets[0].imported_audit,I.imported.pin));
need("contract plan pin",eq(C.provider_plan,I.plan.pin));
need("exact four pending gates",C.future_gates.length===4&&C.actual_native_actions===0&&C.actual_object===null&&C.acceptance===false);
const executable=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
need("no bypass terms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(executable));
for(const name of ["NgCell","ng_cell","growing_emission"])need("exact private API exists "+name,new RegExp("private (?:def|theorem) "+name+"\\b").test(I.ten.body));
need("foundation carry recurrence exact",I.foundation.body.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
need("foundation reverse recurrence exact",I.foundation.body.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
need("same physical terminal carry supplied",S.includes("let k := carry (columnSum z R) (R-5)")&&S.includes("change r=(columnSum z R 4+k)/10 at reverseZ")&&S.includes("eCell emitZ reverseZ xCell yCell vCell"));
need("reflection at original width5",S.includes("adV.2.2.2.1 1 (by omega)")&&S.includes("show R-1-1=3 by omega,v1,v3"));
need("explicit local carry normalization",S.includes("change r≤1 at bit")&&S.includes("have low4Z : carry (columnSum z R) 4=0"));
need("no source-specific clock guard added",!/\((?:late|clock|positive)\s*:/.test(S.slice(S.indexOf("theorem actual_fifteen_zero_six_seventeen_fifth_history"),S.indexOf(" := by",S.indexOf("theorem actual_fifteen_zero_six_seventeen_fifth_history")))));
const result=new Function(I.scalar_code.body)();
need("original-equation scalar result reproducible",eq(result,JSON.parse(I.scalar_result.body)));
need("all8 parameter triples checked",result.rows.length===8&&new Set(result.rows.map(r=>[r.u,r.f,r.r].join(","))).size===8);
need("all16 terminal-bit fibers retained",result.complete_paths===16&&result.rows.every(r=>r.paths.length===2));
need("zero scalar counterexamples",result.failed.length===0);
for(const row of result.rows){
 need("actual fifth transport "+[row.u,row.f,row.r].join(","),row.paths.every(p=>p.v.x===row.r&&p.v.x<=1));
 need("both actual terminal-bit options "+[row.u,row.f,row.r].join(","),eq(row.paths.map(p=>p.z_terminal),[0,1]));
}
const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
for(const row of result.cuts){
 need("low4 direct recurrence "+row.row,row.low_matches);
 if(row.row!=="z"){
  let lo3=0;for(const v of row.prefix.slice(0,3))lo3=Math.floor((v+lo3)/10);
  const ports=[];for(let hi=0;hi<2;hi++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(row.prefix[3],lo3,hi,row.next_fourth,a,b))ports.push({a,b});
  need("fourth cut exact "+row.row,ports.length===1&&ports[0].a===row.low4&&ports[0].b===row.far4);
 }
}
need("12 to15 intentionally retained",result.rows.filter(r=>r.current_fifth===12).every(r=>r.paths.every(p=>p.e.x===15)));
const delta=JSON.parse(I.draft_delta.body);let inverse=S;for(const e of delta.changes)inverse=inverse.replace(e.new,e.old);
need("pre-native tactic cleanup inverse exact",inverse===I.original_draft.body&&delta.native_actions===0);
return {schema:"p196-p0bc11-fifth-author-checks-v1",status:checks.some(c=>!c.pass)?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_CHECKS_NATIVE_PENDING",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_actions:0,accepted_proof_replays:0,qualification:"Executed JavaScript metadata, exact-source, and bounded original scalar-equation checks. Lean elaboration, kernel replay and imported/full audits remain unrun."};
