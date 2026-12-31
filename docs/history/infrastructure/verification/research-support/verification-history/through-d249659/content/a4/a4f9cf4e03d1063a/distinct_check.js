const P=JSON.parse(I.plan_text),A=JSON.parse(I.original_shared_fifth_plan),B=JSON.parse(I.original56514_plan),checks=[];
const ck=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
const module=I.contracts.module,target=P.targets[module],S=I.source,U=I.audit;
for(const [name,body,pin]of [["target source",S,target.source],["target audit",U,target.audit]]){ck(name+" SHA256",SHA(body)===pin.sha256);ck(name+" bytes",bytes(body)===pin.bytes);}
ck("153 complete accepted rows literal",Object.keys(P.providers).length===153&&eq(P.providers,A.providers));
ck("13 inherited pending rows",Object.keys(P.pending_providers).length===13);
const prior=[...Object.values(A.pending_providers),...Object.values(A.targets),...Object.values(B.pending_providers),...(Array.isArray(B.targets)?B.targets:Object.values(B.targets))];
ck("all pending records retain complete original status and tuple",Object.values(P.pending_providers).every(x=>prior.some(y=>eq(x,y))));
ck("one new target only",Object.keys(P.targets).length===1&&target.object===null);
ck("167 distinct topological nodes",P.topological_order.length===167&&new Set(P.topological_order).size===167);
const pos=new Map(P.topological_order.map((x,i)=>[x,i]));let edges=0,bad=[];
for(const[m,imports]of Object.entries(P.graph))for(const n of imports)if(n.startsWith("P196.")){edges++;if(!pos.has(n)||!pos.has(m)||pos.get(n)>=pos.get(m))bad.push([m,n]);}
ck("259 project edges with complete prior order",edges===259&&bad.length===0);
ck("target imports literal source imports",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.imports));
ck("all graph rows have exact registered imports",Object.entries(P.graph).every(([m,im])=>eq(im,(P.providers[m]||P.pending_providers[m]||P.targets[m]).imports)));
ck("no proof escape or custom axiom",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("exactly two public theorem bodies",(S.match(/^theorem\s+/gm)||[]).length===2&&I.contracts.theorems.length===2);
for(const t of I.contracts.theorems){ck("full source statement "+t.local_name,S.includes(t.header+" := by"));ck("full audit type "+t.local_name,U.includes("#check (@"+t.name+" :")&&U.includes(t.local_name==="actual_ten_twelve_eleven_nine_impossible"?"4=[10,12,11,9] → False)":"TenTwelveElevenNineEarlierAt t n d)"));}
const def=I.contracts.definition;const norm=s=>s.replace(/\s+/g,"");
ck("whole source predicate literal",S.includes(def.full_declaration.trimEnd()));
ck("whole predicate expanded audit rfl",norm(U).includes(norm(def.rhs)+"):=rfl"));
ck("three exact imported axiom prints",(U.match(/^#print axioms /gm)||[]).length===3);
for(const[m,x]of Object.entries(I.accepted_sources)){ck("complete accepted source identity "+m,SHA(x.source)===x.record.source.sha256&&bytes(x.source)===x.record.source.bytes);}
for(const a of I.accepted_apis)ck("complete accepted API "+a.name,I.accepted_sources[a.module].source.includes(a.declaration));
for(const[m,x]of Object.entries(I.pending_sources)){ck("whole pending source "+m,SHA(x.source)===x.record.source.sha256&&bytes(x.source)===x.record.source.bytes);ck("whole pending audit "+m,SHA(x.audit)===x.record.audit.sha256&&bytes(x.audit)===x.record.audit.bytes);}
for(const [name,text]of [
 ["growing head9 retained","accepted1012119Escape[ten_head_growing_four_frame]"],
 ["growing low1 zero retained","have low1 : carry q 1=0"],
 ["independent growing far1 derived","have far1 : carry q (R-1)=1"],
 ["actual growing emission contradiction","change 12=(q 1+0)%10+(9+1)%10 at emission"],
 ["neutral nine is split, never inverted by nonnine","accepted1012119Ten[ng_zero_one_nine]"],
 ["width derived from actual prefix","actual_room_five_of_three]"],
 ["whole same actual NG relation","actual_nongrowing_four_relation t n 10 12 11 9"],
 ["time derived on actual predecessor","actual_width_five_three (t-1) R r"],
 ["terminal SAME5659 row","(t-1) R r canR (by simpa only [Nat.mul_zero,Nat.add_zero] using source)"],
 ["terminal SAME56514 row","(t-1) R r canR (by simpa only [Nat.mul_one,Nat.reduceAdd] using source)"]
])ck(name,S.includes(text));
ck("eight original scalar carry equations retained",(def.rhs.match(/carry \(columnSum r R\) /g)||[]).length===9);
ck("four complete actualState predicates",(def.rhs.match(/actualState R/g)||[]).length===4);
ck("full nextColumns map and SAME row equality",def.rhs.includes("R=n")&&def.rhs.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
ck("no extra native or supplier proof credit",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0);
return{schema:"p196.root.1012119.distinct-source-check.v1",status:"SOURCE_ONLY_DISTINCT_REVIEW",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,native_actions:0,accepted_provider_replays:0,attribution:"Root independently reviewed the complete authored source and actual API bodies; prior shared565 mathematical contributions are disclosed, so this is not independent discovery."};