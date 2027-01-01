return function check(R,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=JSON.parse(R.plan),t=p.targets[0],s=R.source,f=R.full;
const names=t.query_names,dc=t.contracts[0],tc=t.contracts[1],parents={next:JSON.parse(R.nextPlan),image:JSON.parse(R.imagePlan),tenth:JSON.parse(R.tenthPlan),history:JSON.parse(R.historyPlan)};
ck("selected source",eq(t.source,H.pin(s))&&t.source.git_blob==="6537dcb9e37c02a163021ce83382e8b966ee5f97");
ck("whole full and imported pins",eq(t.audit,H.pin(f))&&eq(t.imported_audit,H.pin(R.imported)));
ck("three exact declared imports",eq(t.imports,["P196.Direct196Overflow.COneAOneG47NextColumn","P196.Direct196Overflow.COneAOneG47FirstKImage","P196.Direct196Overflow.COneAOneG47FirstKTenth"])&&eq(t.imports,[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1])));
ck("complete definition body",s.includes("def FirstKNextCases "+dc.header+" :=\n  "+dc.body));
ck("complete public theorem header",s.includes("theorem actual_first_k_next_cases\n    "+tc.header+" := by"));
ck("full literal predicate body",f.includes("FirstKNextCases "+dc.arguments+" =\n    ("+dc.body+") := by rfl"));
ck("full literal quantified theorem",f.includes("example "+tc.header+" :=\n  "+tc.name+" "+tc.arguments));
ck("two public source audit events",eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),["FirstKNextCases","actual_first_k_next_cases"]));
ck("two full audit events",eq([...f.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),names));
ck("four imported events exact",R.imported==="import "+t.module+"\n"+names.map(n=>"#check "+n+"\n#print axioms "+n+"\n").join(""));
function header(src,n){const a=src.indexOf("theorem "+n+"\n    ");if(a<0)throw Error(n);return src.slice(a+("theorem "+n+"\n    ").length,src.indexOf(" := by",a));}
const oh=header(R.nextSource,"actual_g47_next_cases"),at=oh.lastIndexOf(" :\n"),caller=oh.slice(0,at),result=oh.slice(at+3);
ck("all original caller fields literal",tc.header.startsWith(caller+"\n    (K : Nat)"));
const newResult=tc.header.slice(tc.header.lastIndexOf(" :\n")+3);
ck("entire old result literal first conjunct",newResult.startsWith("    ("+result.trimStart()+") ∧\n"));
ck("only supplied actual K added",tc.header.includes("(canK : Canonical (orbit 196 (t-3)) k K)")&&tc.header.includes("(headK : wordPrefix (columnSum k K) 7=[7,1,4,9,4,9,3])")&&tc.header.includes("(nextK : nextWidth (columnSum k K) K=J)")&&tc.header.includes("(mapK : ∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i)"));
ck("unchanged actual next supplier call",s.includes("t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine"));
ck("same next and history projections",s.includes("have history := retained.1.1")&&s.includes("have nextCases := retained.2.1"));
ck("same J fields extracted",s.includes("_headH,_zeroH,exactH,_oneJ,exactJ,_j0,jSixCuts,jSeven,jEight,_rest"));
ck("own K admissibility",s.includes("have adK := canonical_admissible _ _ _ canK"));
ck("own K flat mode and width",s.includes("outer_small_no_overflow (columnSum k K) K adK")&&s.includes("have exactK : K=J := by\n    simpa only [nextWidth,zeroK,if_true] using nextK"));
ck("K low6 derived",s.includes("have low6 : carry (columnSum k K) 6=0")&&s.includes("rw [k5,low5]"));
ck("K index6 exact emission",s.includes("rw [mapK 6 (by omega),k6,low6,show K-1-6=K-7 by omega] at emitted6"));
ck("J6 six derived not a caller guard",s.includes("have jSix : columnSum j J 6=6 := by\n    rcases jSixCuts with low | high")&&!tc.header.slice(0,tc.header.lastIndexOf(" :\n")).includes("columnSum j J 6=6"));
ck("same image supplier arguments",s.includes("(t-3) K J k (columnSum j J) canK headK nextK mapK jSix jSeven jEight"));
ck("same tenth supplier arguments",s.includes("(t-3) K k canK headK image.1 image.2.1"));
ck("exact K low/far9 projections",s.includes("have low9 := image.2.2.2.2.2.2.1")&&s.includes("have far9 := image.2.2.2.2.2.2.2"));
ck("own K reflected recurrence",s.includes("folded_carry_transition (columnSum k K) K 9")&&s.includes("rw [far9,show K-1-9=K-10 by omega] at reverse9"));
ck("own K flat index9 emission",s.includes("folded_emission_no_overflow (columnSum k K) K 9")&&s.includes("rw [mapK 9 (by omega),low9,show K-1-9=K-10 by omega] at emitted9"));
ck("Nat helper exact stock",s.includes("(stock : x=9 ∨ x=17 ∨ x=18)"));
ck("Nat helper exact reflected equation",s.includes("(reverse : 1=(x+c)/10)"));
ck("Nat helper exact flat equation",s.includes("(emitted : j=x%10+(x+c)%10)"));
ck("Nat helper six prior alternatives retained",s.includes("rcases next with branch | branch | branch | branch | branch | branch"));
ck("Nat helper rewrites preserve equality names",s.includes("rw [hx] at reverse emitted")&&!s.includes("subst x"));
const expected="(x=17 ∧ j=14 ∧ h=4 ∧ g=10 ∧ r=3 ∧ c=0 ∧ b=1 ∧ z=1) ∨\n  (x=17 ∧ j=15 ∧ h=5 ∧ g=11 ∧ r=4 ∧ c=1 ∧ b=0 ∧ z=1) ∨\n  (x=18 ∧ j=17 ∧ h=7 ∧ g=16 ∧ r=9 ∧ c=1 ∧ b=1 ∧ z=1)";
ck("three exact correlated cases",dc.body===expected);
ck("own reflected widths in helper call",s.includes("(carry (columnSum k K) (K-10)) (carry (columnSum h H) (H-10))\n    (carry (columnSum d n) (n-9))"));
ck("actual helper equations passed",s.includes("kCases reverse9 emitted9 nextCases"));
ck("Klow10 derived from source recurrence",s.includes("change (columnSum k K 9+carry (columnSum k K) 9)/10=1")&&s.includes("have lower := coupled.2.1"));
ck("Glow10 obtained from retained equality",s.includes("rw [retained.2.2.2.2,coupled.2.2]"));
ck("all old/new output witnesses retained",s.includes("exact ⟨retained,image,coupled.1,low10,coupled.2.2,gLow10⟩"));
for(const [label,q]of Object.entries(parents)){
 for(const [m,row]of Object.entries(q.providers))ck(label+" literal qualified "+m,eq(p.providers[m],row));
}
const project="P196.Direct196Overflow.";
const expectedPending={
[project+"COneAOneG47PairedHistory"]:parents.history.targets[0],
[project+"COneAOneG47NextColumn"]:parents.next.targets[0],
[project+"COneAOneG47FirstKImage"]:parents.image.targets[0],
[project+"COneAOneG47FirstKTenth"]:parents.tenth.targets[0],
[project+"COneAOneG47FirstLiveEighth"]:parents.image.pending_providers[project+"COneAOneG47FirstLiveEighth"],
[project+"COneAOneG47FirstKZero"]:parents.image.pending_providers[project+"COneAOneG47FirstKZero"]
};
for(const [m,row]of Object.entries(expectedPending)){const current=JSON.parse(JSON.stringify(p.pending_providers[m]));delete current.source_review;ck("literal pending "+m,eq(current,row));}
ck("exact repaired history peer",p.pending_providers[project+"COneAOneG47PairedHistory"].source_review.packet==="1313caa7d5819100407c9127575da03395dcad17");
ck("all pending uncompiled",Object.values(p.pending_providers).every(v=>v.status==="SOURCE_ONLY_UNCOMPILED"&&v.object===null));
ck("failed41c not selected",!Object.values(p.providers).concat(Object.values(p.pending_providers),p.targets).some(v=>v.source?.git_blob==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"));
const graph={};let conflict=false;for(const q of Object.values(parents))for(const [m,ds]of Object.entries(q.graph)){if(graph[m]&&!eq(graph[m],ds))conflict=true;graph[m]=ds;}graph[t.module]=t.imports;
ck("whole literal graph union",!conflict&&eq(Object.fromEntries(Object.entries(p.graph).sort()),Object.fromEntries(Object.entries(graph).sort())));
const nodes=new Set(Object.keys(graph)),edges=Object.values(graph).reduce((a,ds)=>a+ds.filter(x=>nodes.has(x)).length,0);
ck("exact94 nodes162 project edges",nodes.size===94&&edges===162&&p.node_count===94&&p.project_import_edges===162);
ck("87 qualified6 pending1 target",Object.keys(p.providers).length===87&&Object.keys(p.pending_providers).length===6&&p.provider_count===87&&p.pending_provider_count===6&&p.target_count===1);
const reached=new Set;function visit(n){if(reached.has(n)||!nodes.has(n))return;reached.add(n);for(const d of graph[n])visit(d);}visit(t.module);
ck("all94 reachable",reached.size===94&&p.reachable_node_count===94);
const ix=new Map(p.topological_order.map((n,i)=>[n,i]));
ck("valid full topology",ix.size===94&&p.topological_order.length===94&&[...nodes].every(n=>ix.has(n)&&graph[n].every(d=>!nodes.has(d)||ix.get(d)<ix.get(n))));
ck("native events2 0 4 2",eq(p.ordered_native_events,[2,0,4,2])&&t.full_theorem_count===1&&t.predicate_bodies===1&&t.full_literal_declarations===2);
ck("no proof escapes or new calculations",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s)&&!/#eval|fastPrefixPredecessors|decide \+kernel/.test(s));
return{schema:"P196_G47_FIRST_K_NEXT_DISTINCT_PEER_RESULT_V1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0,provider_replays:0,inverse_calls:0,scalar_enumerations:0};
};