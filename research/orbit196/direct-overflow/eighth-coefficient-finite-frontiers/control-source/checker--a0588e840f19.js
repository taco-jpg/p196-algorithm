function review(I,H){
const out=[],ck=(n,x)=>out.push({name:n,pass:!!x}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.source,p=I.plan,t=p.targets[0],D=I.data;
for(const[n,v]of Object.entries(I.files))ck("pin "+n,same(H.pin(v.body),v.pin));
ck("whole public definition",s.includes("def LowKHead "+t.contracts[0].header+" :=\n  "+t.contracts[0].body));
ck("whole public type",s.includes("theorem actual_low_k_eighth_bound\n    "+t.contracts[1].header+" := by"));
ck("full predicate",I.full.includes("LowKHead variant = ("+t.contracts[0].body+") := rfl"));
ck("full theorem application",I.full.includes("example "+t.contracts[1].header+" :=")&&I.full.includes(t.contracts[1].name+" "+t.contracts[1].arguments));
ck("unguarded actual caller",t.contracts[1].header==="(variant : Bool) (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=LowKHead variant) :\n    columnSum d n 7≤3 ∨ columnSum d n 7=9");
ck("exact two K heads",same(D.roots,[[7,1,4,4,12,1,8],[7,5,18,18,16,1,8]]));
ck("four complete raw records",D.records.length===4);
ck("two singleton K predecessors",D.records.slice(0,2).every((r,i)=>same(r.row.all,[D.records[i+2].row.word])));
let rejected=0,good=0;
for(const r of D.records.slice(2))for(const w of r.row.all){const bad=same(w.slice(0,3),[1,15,5]),shape=w[0]===12&&[1,10].includes(w[6]);ck("raw shape "+w.join("_"),bad||shape);if(bad)rejected++;else good++;}
ck("73 raw paths one rejected",rejected===1&&good===72&&D.raw_two_step_paths===73);
ck("complete original fast function check",s.includes("fastPrefixPredecessors (LowKHead variant)=[lowLHead variant]")&&s.includes("(fastPrefixPredecessors (lowLHead variant)).all"));
ck("both Bool variants kernel checked",(s.match(/cases variant <;> decide \+kernel/g)||[]).length===2);
ck("10 inside-width contradictions",(s.match(/have symmetric := ad\.2\.2\.2\.1/g)||[]).length===10);
ck("derived13 and19",s.includes("have room : 13≤n")&&s.includes("have clock : 19≤t"));
ck("same actual M invariant",s.includes("(t-2) B b canB (by omega)")&&s.includes("rw [bad] at invariant"));
ck("all raw alternatives used",s.includes("rcases rawShape with bad | good")&&s.includes("· exact good"));
const a=I.template.indexOf("private theorem previous_raw"),b=I.template.indexOf("theorem actual_first_live_eighth_ne_one",a);
ck("literal original-API helper template",s.includes(I.template.slice(a,b).replaceAll("reuseG47FirstOriginal","reuseG42LowKOriginal")));
ck("two actual predecessors",(s.match(/previous_raw (t |\(t-1\))/g)||[]).length===2);
ck("actual flat L width",s.includes("have exactA : A=n"));
ck("actual growing M",s.includes("have b0 := shapeB.1")&&s.includes("OverflowNormalizationNine.outer_large_overflow"));
ck("same M emission",s.includes("rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emitted7B"));
ck("M6 both arms",s.includes("rcases b6 with one | ten"));
ck("L7 bounded11",s.includes("have a7Bound : columnSum a A 7≤11"));
ck("L low6 from actual digit5",s.includes("change (columnSum a A 5+carry (columnSum a A) 5)/10=1"));
ck("L low7 zero",s.includes("have low7A : carry (columnSum a A) 7=0"));
ck("same L6 map forces far1",s.includes("rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A"));
ck("exact reverse7 retained",s.includes("rw [far7A,show A-1-7=A-8 by omega] at reverse7A"));
ck("same L7 map",s.includes("rw [mapA 7 (by omega),low7A,show A-1-7=A-8 by omega] at emitted7A"));
ck("full bounded scalar endpoint",s.includes("reverse7A emitted7A"));
for(const[n,r]of Object.entries(p.providers))ck("literal provider "+n,same(r,I.basis.providers[n]));
ck("85qualified0pending",p.provider_count===85&&Object.keys(p.providers).length===85&&p.pending_provider_count===0);
ck("83plus2",p.original_provider_count===83&&p.accepted_followon_provider_count===2);
ck("events2/0/4/2",same(p.ordered_native_events,[2,0,4,2])&&(s.match(/^#print axioms /gm)||[]).length===2&&(I.full.match(/^#print axioms /gm)||[]).length===2&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===4);
ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s)));
ck("no pending parent import",!t.imports.some(x=>x.includes("G47")||x.includes("Paired")));
const enc=w=>w.reduce((n,d,i)=>n+d*19**i,0);
for(const r of D.records){if(r.origin.startsWith("06055"))ck("original row "+r.global_index,same(r.row,I.original4[r.local_index]));else{const e=[enc(r.row.word),r.row.all.map(enc),r.row.edges.map(enc)];ck("original row "+r.global_index,same(e,I.original5.find(x=>x[0]===e[0])));}}
const all={...p.providers,[t.module]:t};
ck("exact graph imports",Object.entries(all).every(([n,r])=>same(p.graph[n],r.imports)));
const seen=new Set(p.standard_roots);let ordered=true;for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))ordered=false;seen.add(n);}
const reachable=new Set(),walk=n=>{if(!p.graph[n]||reachable.has(n))return;reachable.add(n);p.graph[n].forEach(walk);};walk(t.module);
ck("86 nodes149edges",ordered&&reachable.size===86&&p.node_count===86&&p.project_import_edges===149&&Object.values(p.graph).flat().filter(x=>x.startsWith("P196.")).length===149);
ck("literal source imports",same(t.imports,[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1])));
ck("full declaration counts",t.full_theorem_count===1&&t.predicate_bodies===1&&t.full_literal_declarations===2);
return{schema:"P196_G42_LOW_K_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,provider_replays:0,inverse_calls:0,pruning_calls:0};
}