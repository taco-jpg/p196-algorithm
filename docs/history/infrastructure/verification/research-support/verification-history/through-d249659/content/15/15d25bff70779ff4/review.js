const rows=[]; const check=(name,ok,detail={})=>rows.push({name,passed:!!ok,...detail});
const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.source,A=I.audit,P=JSON.parse(I.plan_text),C=JSON.parse(I.original_chain_plan_text),F=JSON.parse(I.original15327_plan_text);
const module="P196.Direct196Overflow.BFiveSixFiveNineFifthObstruction";
const space="Direct196Overflow.BFiveSixFiveNineFifthObstruction";
const pins={
source:{bytes:11386,sha256:"9e6bcf6155cadb90ac8e79ba61714e75b5d4ae0f06e48a1b86dfc4353b60d7e0"},
audit:{bytes:3930,sha256:"d41862d0f09b403dc0e7589cf1693b9339b7bb0ef3f952d2afee001fdb201199"},
plan:{bytes:344991,sha256:"ba0354a29eb0cbf550490cc44584407b9065370bcf24557977482ce2aabb95a9"}
};
for(const [k,text] of [["source",S],["audit",A],["plan",I.plan_text]]) check(k+" complete physical identity",bytes(text)===pins[k].bytes&&SHA(text)===pins[k].sha256);
check("no forbidden proof escape",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
check("exact direct imports",same(imports(S),["Lean","P196.Direct196Overflow.BFiveSixFiveNineTerminalReturn","P196.Direct196Overflow.BFifteenThreeTwoSevenReturn"]));
const expected=[
["extend_six_nine_five_nine_history","∀ (t n : Nat) (d : Nat → Nat),\n    _root_.Direct196Overflow.BSixNineFiveNineSelectedReturn.SixNineFiveNineEarlierAt t n d →\n    "+space+".SixNineFiveNineFifthAt t n d"],
["previous_six_nine_five_nine_fifth","∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[6,9,5,9] →\n    "+space+".SixNineFiveNineFifthAt t n d"],
["actual_six_nine_five_nine_fifth_bounds","∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[6,9,5,9] →\n    11≤columnSum d n 4 ∧ columnSum d n 4≤17"],
["actual_fourteen_ten_four_five_impossible","∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[14,10,4,5] → False"],
["actual_five_six_five_nine_impossible","∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[5,6,5,9] → False"]
];
check("exact five public names",same([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),expected.map(x=>x[0])));
for(const [name,type] of expected){
 check("complete imported type: "+name,A.includes("#check (@"+space+"."+name+" :\n  "+type+")"));
 check("axiom endpoint: "+name,A.includes("#print axioms "+space+"."+name));
 const header=S.slice(S.indexOf("theorem "+name),S.indexOf(" := by",S.indexOf("theorem "+name)));
 const contract=I.contracts.theorems.find(x=>x.name===name);
 check("complete source header: "+name,header===contract.header&&contract.audit_type===type);
}
const defStart=S.indexOf("def SixNineFiveNineFifthAt");
const defEnd=S.indexOf("\n\ntheorem ",defStart);
const decl=S.slice(defStart,defEnd),rhs=decl.slice(decl.indexOf(":=\n")+3);
check("one exact expanded predicate",decl===I.contracts.definition.full_declaration&&A.includes("=\n  ("+rhs+") := rfl"));
check("six audit axiom endpoints",(A.match(/^#print axioms /gm)||[]).length===6&&A.includes("#print axioms "+space+".SixNineFiveNineFifthAt"));
const old=I.complete_parent_sources_and_audits["P196.Direct196Overflow.BSixNineFiveNineSelectedReturn"].source;
const odStart=old.indexOf("def SixNineFiveNineEarlierAt"),odEnd=old.indexOf("\n\n",odStart);
const oldDecl=old.slice(odStart,odEnd);
const witnessStart=oldDecl.indexOf("    Canonical (orbit 196 (t-1))"),witness=oldDecl.slice(witnessStart+4);
const beforeWitness=oldDecl.slice(0,witnessStart).replace("SixNineFiveNineEarlierAt","SixNineFiveNineFifthAt");
check("literal complete old witness kept as one conjunct",decl.startsWith(beforeWitness+"    ("+witness+") ∧\n"));
check("same original row and width join",S.includes("r,R,f,wholeSaved,earlierSaved")&&S.includes("previous_fifteen_three_two_seven\n      (t-1) R r canR headR"));
check("same terminal row used for both bounds",S.includes("extend_six_nine_five_nine_history (t-4) X x terminal")&&S.includes("supplied_fifth_bounds (t-4) X x refined")&&S.includes("columnSum x X 4≤9"));
check("whole5659 caller consumes same141045",S.includes("sameFourteenHistory,_newRoomD,_newClockD")&&S.includes("supplied_fourteen_ten_four_five_impossible (t-1) R r sameFourteenHistory"));
for(const [m,v] of Object.entries(I.complete_parent_sources_and_audits)){
 check("pending parent complete source/audit identities: "+m,bytes(v.source)===v.record.source.bytes&&SHA(v.source)===v.record.source.sha256&&bytes(v.audit)===v.record.audit.bytes&&SHA(v.audit)===v.record.audit.sha256);
}
for(const [m,v] of Object.entries(I.complete_accepted_sources))
 check("accepted complete source identity: "+m,bytes(v.source)===v.record.source.bytes&&SHA(v.source)===v.record.source.sha256);
for(const x of I.accepted_apis) check("accepted API occurs verbatim: "+x.name,I.complete_accepted_sources[x.module].source.includes(x.body));
for(const x of I.parent_apis) check("pending API occurs verbatim: "+x.name,I.complete_parent_sources_and_audits[x.module].source.includes(x.body));
check("all153 accepted records retained literally",Object.keys(P.providers).length===153&&same(P.providers,C.providers));
const oldTargets=Array.isArray(C.targets)?Object.fromEntries(C.targets.map(x=>[x.module,x])):C.targets;
const pending={...C.pending_providers,...oldTargets,...F.targets};
check("all10 pending records retained literally",Object.keys(P.pending_providers).length===10&&same(P.pending_providers,pending));
check("only intended target",same(Object.keys(P.targets),[module])&&P.targets[module].source.git_blob==="52d30938e4548ca4a329e1ae1451bd447801edd8"&&P.targets[module].audit.git_blob==="c1d0ed306a3d5a7cebe36c3c13061cc91fbac25c"&&P.targets[module].object===null);
const all={...P.providers,...P.pending_providers,...P.targets};
check("disjoint164-node partition",Object.keys(all).length===164&&Object.keys(P.graph).length===164);
check("graph matches all complete import rows",Object.entries(all).every(([m,v])=>same(P.graph[m],v.imports)));
const order=P.topological_order,positions=Object.fromEntries(order.map((x,k)=>[x,k]));
check("complete acyclic topology",order.length===164&&new Set(order).size===164&&Object.keys(all).every(m=>m in positions)&&Object.entries(P.graph).every(([m,ds])=>ds.filter(d=>d.startsWith("P196.")).every(d=>d in all&&positions[d]<positions[m])));
const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))visit(d);}visit(module);
check("all164 project nodes reachable",seen.size===164);
check("254 project import edges",Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length===254);
check("original qualifications and pending boundary retained",P.accepted_provider_count===153&&P.pending_provider_count===10&&P.node_count===164&&P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&Object.values(P.pending_providers).every(x=>x.status===undefined||x.status.startsWith("SOURCE_ONLY_UNCOMPILED")));
const tuples=[];for(let Z=6;Z<=9;Z++)for(let h=0;h<=1;h++){const a=Math.floor((Z+1)/10);if(Math.floor((Z+h)/10)!==0)continue;const Y=2*Z+1+h-10*a;for(let f=0;f<=1;f++)for(let next=0;next<=1;next++){if(f!==Math.floor((Y+next)/10))continue;const X=Y%10+(7+f)%10;tuples.push({Z,h,a,Y,f,next,X});}}
check("local middle and outer scalar equations force bounds",tuples.length>0&&tuples.every(x=>(x.Y===9||(13<=x.Y&&x.Y<=18))&&11<=x.X&&x.X<=17&&(x.f!==0||(x.Y===9&&x.X===16))));
check("both final bits retained",tuples.some(x=>x.f===0)&&tuples.some(x=>x.f===1));
check("same-row contradiction in every compatible scalar row",tuples.every(x=>Math.floor((x.X+0)/10)!==0&&Math.floor((x.X+1)/10)!==0));
return {schema:"p196.shared-fifth.root-independent-source-review.v1",status:rows.every(x=>x.passed)?"PASS_SOURCE_API_NATIVE_PENDING":"FINDINGS",checks:rows,passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,scalar_rows:tuples,native_actions:0,accepted_provider_replays:0,qualification:"Independent source/API and original-equation review; no Lean acceptance. Root previously suggested initial width composition and checked arithmetic; source authorship is Frontier. Existing parent proof acceptances/reviews are reused, not independently reproved."};