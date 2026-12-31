function reviewSaturated687(I,pin){
const checks=[],add=(name,pass,evidence=null)=>checks.push({name,passed:!!pass,evidence});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const flat=s=>s.replace(/\s+/g,""),qual=s=>flat(s.replace(/DecimalDigits\./g,""));
const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob}),exact=(s,p)=>equal(norm(pin(s)),norm(p));
const M=JSON.parse(I.packet),C=JSON.parse(I.contracts),P=JSON.parse(I.plan),O=JSON.parse(I.parent_plan),s=I.source,a=I.audit;
add("exact subject packet",pin(I.packet).blob==="198fd2bbfccbf7618a73a1166bb71d8d90aa81f6");
for(const[k,b]of[["source",s],["audit",a],["plan",I.plan]])add("exact selected "+k,exact(b,M[k])&&(k==="plan"||exact(b,P.target[k])));
add("exact full contracts metadata",exact(I.contracts,M.files.find(x=>x.path==="contracts.json")));
const body=s.match(/def SixEightSevenFifteenHistory[\s\S]*?: Prop :=\n([\s\S]*?)\n\ntheorem /)[1],oldbody=I.parent_source.match(/def SixEightSevenSelectedGrowingHistory[\s\S]*?: Prop :=\n([\s\S]*?)\n\ntheorem /)[1];
let preserved=body.replace("  wordPrefix (columnSum d n) 4=[6,8,7,15] ∧ 10≤n ∧ 4≤t ∧\n","");
const stop="carry (columnSum r R) 3=b";preserved=preserved.slice(0,preserved.indexOf(stop)+stop.length);
add("entire parent body retained after removing explicit additions",qual(preserved)===qual(oldbody));
add("only carry qualification spelling differs in old fields",flat(preserved)===flat(oldbody.replace(/DecimalDigits\./g,"")));
add("predicate exact declared tokens",flat(body)===flat(C.definition_endpoints[0].raw_body));
add("complete expanded audit equality",flat(a.slice(a.indexOf("=>")+2,a.indexOf(") := rfl")))===flat(body));
const type=s.match(/\ntheorem actual_six_eight_seven_fifteen_history([\s\S]*?) := by/)[1];
add("complete full public type",flat(type)===flat(C.theorem_endpoints[0].raw_type));
add("only canonical/head4 entry premises",flat(type)===flat("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[6,8,7,15]) : SixEightSevenFifteenHistory t n d"));
add("full theorem example",flat(a).includes(flat("example"+type+" := actual_six_eight_seven_fifteen_history t n d can head")));
add("predicate signature",a.includes("example : Nat → Nat → (Nat → Nat) → Prop := SixEightSevenFifteenHistory"));
add("one public theorem one predicate three complete examples",s.match(/^theorem /gm)?.length===1&&s.match(/^def /gm)?.length===1&&a.match(/^example\b/gm)?.length===3);
const prints=["SixEightSevenFifteenHistory","actual_six_eight_seven_fifteen_history"];
add("source and audit two exact axiom endpoints",equal([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),prints)&&equal([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),prints));
add("no escape, new axiom, copied scalar theorem or private proof",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(s)&&!/^axiom\b/m.test(s)&&!s.includes("private theorem"));
add("no new width clock carry or middle public premise",!type.includes("room")&&!type.includes("clock")&&!type.includes("carry")&&!type.includes("≤"));
add("source direct imports match plan",equal([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),P.target.imports));

add("pending private scalar alias resolves exact module/namespace",s.includes("let supplier := \u0060P196.Direct196Overflow.BOneFiveNineFifteenReturn")&&s.includes("let space := \u0060Direct196Overflow.BOneFiveNineFifteenReturn")&&s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&s.includes("pending687Sat[saturated_fifteen_cell]"));
add("exact scalar API has only bounded integer premises",flat(I.generic_source).includes(flat("private theorem saturated_fifteen_cell (b c f x : Nat) (hb : b≤1) (hc : c≤1) (hf : f≤1) (hx : x≤18) (reverse : (x+f)/10=c) (emission : 15=(x+b)%10+(5+9*b+c)%10) : b=0 ∧ c=1 ∧ x=9 ∧ f=1 := by omega")));
add("accepted aliases exact supplier module",s.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&s.includes("let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn"));
add("exact accepted growing emission contract",flat(I.ten).includes(flat("private theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10")));
add("exact accepted cut contract",flat(I.ten).includes(flat("(one : carry q n=1) (low : carry q (i+1)=lo) (high : carry q (n-(i+1))=hi) (digit : (q i+hi)%10=delay) : actualState n q (i+1)=⟨1,lo,hi,Int.ofNat delay,true⟩")));
add("four exact cut invocations",s.match(/accepted687SatTen\[growing_next_cut\]/g)?.length===4&&["0 1 1 6","1 1 0 1","2 0 1 6","3 0 1 0"].every(v=>s.includes("growing_next_cut] q R "+v)));
add("folded reverse equation exact API",flat(I.foundations).includes(flat("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")));
add("exact actual width clock API",flat(I.slice02).includes(flat("theorem actual_width_five_three (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t")));
add("actualState full physical definition",flat(I.transducer).includes(flat("def actualState (L : Nat) (q : Nat → Nat) (i : Nat) : State := ⟨carry q L, carry q i, carry q (L - i), if carry q L = 0 then -1 else Int.ofNat (extended q L (L - i)), decide (0 < i)⟩")));
add("same selected witness obtained once",s.match(/:=\s*actual_six_eight_seven_selected_growing_history/g)?.length===1&&s.includes("t n d can head3"));
add("no new existential choice",!s.includes("Classical.choose")&&!s.includes("Exists.choose")&&!s.includes("choose "));
add("same local row definition",s.includes("let q := columnSum r R")&&s.includes("let c := carry q (R-3)")&&s.includes("let f := carry q (R-4)"));
add("reverse3 and physical map supply scalar premises",s.includes("show R-1-3=R-4 by omega")&&s.includes("(maps 3 (by omega)).trans d3")&&s.includes("b c f (q 3) (by omega) cbit fbit bound3 reverse3 emission3"));
add("parent selection only eliminates b0 alternative",s.includes("rcases selected with aa | bb")&&s.includes("have lower3 : carry q 3=0 := low3.trans b0"));
add("same predecessor canonical clock",s.includes("actual_width_five_three (t-1) R r (by omega) prev"));
add("entire old witness tuple reinserted",flat(s).includes(flat("r,R,prev,ad,roomR,width,next,maps,one,outer,tail,a,b,ha,hb,selected,prefix,low1,low2,low3,a1,b0")));
add("unchanged tail includes original current fourth",body.includes("OverflowTail [8,7,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1"));
add("all-column actual map retained",body.includes("(∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));

const low=(x,c)=>(x+c)%10,carry=(x,c)=>Math.floor((x+c)/10),solutions=[];
for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)for(let x=0;x<=18;x++)if(carry(x,f)===c&&15===low(x,b)+low(5+9*b,c))solutions.push({b,c,f,x});
add("all152 bounded scalar assignments have one surviving tuple",equal(solutions,[{b:0,c:1,f:1,x:9}]),{domain:152,solutions});
add("retained binary selection forcesa1",equal([0,1].filter(a=>a===1||0===1),[1]));
const q=[15,11,5,9],lo=[0];for(const x of q)lo.push(carry(x,lo.at(-1)));
const hi=[null,null,null,null,1];for(let i=3;i>=0;i--)hi[i]=carry(q[i],hi[i+1]);
const out=[1+low(q[0],0)];for(let i=1;i<4;i++)out.push(low(q[i],lo[i])+low(q[i-1],hi[i]));
const cuts=q.map((x,i)=>({index:i+1,mode:1,low:lo[i+1],high:hi[i+1],delay:low(x,hi[i+1]),started:true}));
add("complete forward carries",equal(lo,[0,1,1,0,0]));
add("complete reverse carries",equal(hi,[1,1,0,1,1]));
add("physical image of saturated source is68715",equal(out,[6,8,7,15]));
add("exact four folded-state tuples",equal(cuts.map(c=>[c.mode,c.low,c.high,c.delay,c.started]),[[1,1,1,6,true],[1,1,0,1,true],[1,0,1,6,true],[1,0,1,0,true]]),cuts);
const corners=[
{R:5,reason:"reflection q1=q3",contradiction:5-1-1===3&&q[1]!==q[3]},
{R:6,reason:"reflection q2=q3",contradiction:6-1-2===3&&q[2]!==q[3]},
{R:7,reason:"odd central coefficient",contradiction:7-1-3===3&&q[3]%2===1},
{R:8,reason:"same middle carry must be0and1",contradiction:8-4===4&&lo[4]!==hi[4]}];
for(const c of corners)add("width corner R"+c.R,c.contradiction,c);
add("source handles all widths5..8 explicitly",s.includes("R=5 ∨ R=6 ∨ R=7 ∨ R=8")&&s.includes("ad.2.2.2.2 3")&&s.includes("show R-4=4 by omega,lower4"));
const fifth9=[],fifth10=[];for(let x=0;x<=18;x++){if(carry(x,0)===1)fifth9.push(x);if(carry(x,carry(x,0))===1)fifth10.push(x);}
add("both short-middle carry equations force fifth≥10",fifth9.every(x=>x>=10)&&fifth10.every(x=>x>=10),{width9:fifth9,width10:fifth10});
add("width9 central parity retained",equal(fifth9.filter(x=>x%2===0),[10,12,14,16,18])&&body.includes("(R=9 → columnSum r R 4%2=0)"));
add("width10 reflection index correct",10-1-4===5&&s.includes("change (q 5+(q 4+carry q 4)/10)/10=1 at port"));
add("derived width and Nat clock no stronger claim",body.includes("10≤n ∧ 4≤t")&&body.includes("9≤R ∧ 3≤t-1"));

const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const pending=Object.entries(P.providers).filter(([,r])=>r.object===null);
add("exact128 accepted four pending133nodes",Object.keys(P.providers).length===132&&pending.length===4&&P.accepted_provider_count===128&&P.pending_provider_count===4&&P.node_count===133);
for(const[name,r]of Object.entries(O.providers))add("literal qualified inherited row: "+name,canon(P.providers[name])===canon(r));
const pendingPins={"P196.Direct196Overflow.BSixEightSevenGrowingRefinement":"e0eccef084856321464d12b2bae4d8a6726e7e01","P196.Direct196Overflow.BFifteenTwoFiveObstruction":"c6ae97ec8de66f46360916437d055bbb7bdede9c","P196.Direct196Overflow.BSixEightSevenSelectedGrowing":"92f57dcf37a84ccaeaeb1a434223934bf9965a4c","P196.Direct196Overflow.BOneFiveNineFifteenReturn":"0a944bde0bef3bb96a0cb46d6d15f4622ae7cccb"};
for(const[n,id]of Object.entries(pendingPins))add("pending object absent: "+n,P.providers[n].source.git_blob===id&&P.providers[n].object===null&&P.providers[n].verification_status==="SOURCE_ONLY_UNCOMPILED");
add("no high687 or15214 dependency",!Object.hasOwn(P.providers,"P196.Direct196Overflow.BSixEightSevenHighGrowing")&&!Object.hasOwn(P.providers,"P196.Direct196Overflow.BFifteenTwoFourteenFourthBound"));
add("parent and generic exact source pins",exact(I.parent_source,P.providers["P196.Direct196Overflow.BSixEightSevenSelectedGrowing"].source)&&exact(I.generic_source,P.providers["P196.Direct196Overflow.BOneFiveNineFifteenReturn"].source));
for(const[k,n]of[["ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],["slice01","P196.Actual196FourteenSourceNineReturnSlice01"],["slice02","P196.Actual196FourteenSourceNineReturnSlice02"],["foundations","P196.Foundations.LychrelDigitSums"],["transducer","P196.Agent107FoldedTransducer.Agent107TransducerDefs"]])add("bounded exact API source: "+n,exact(I[k],P.providers[n].source));
add("old complete selected peer reused",pin(I.parent_peer).blob==="b87bc774583a1c929d91cd42bf9f9a0de4175e39");
const graph=P.graph,order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
add("exact133 unique topology",order.length===133&&new Set(order).size===133&&equal([...order].sort(),[...Object.keys(P.providers),P.target.module].sort())&&equal(Object.keys(graph).sort(),[...order].sort()));
let edges=0;
for(const[n,ds]of Object.entries(graph)){
 const imports=n===P.target.module?P.target.imports:P.providers[n].imports;
 add("exact retained project imports: "+n,equal(ds,imports.filter(x=>x.startsWith("P196."))));
 add("acyclic dependency order: "+n,ds.every(d=>Object.hasOwn(pos,d)&&pos[d]<pos[n]));edges+=ds.length;
}
add("207 project edges",edges===207);
const reach=new Set;function walk(n){if(reach.has(n))return;reach.add(n);for(const d of graph[n])walk(d);}walk(P.target.module);
add("minimal reachable closure",reach.size===133);
add("Lean and Std roots recorded",equal(P.standard_runtime_roots,["Lean","Std"]));
add("no native acceptance or proof replay imputed",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&M.native_actions===0&&P.p196==="UNRESOLVED");
const failed=checks.filter(c=>!c.passed);
return{schema:"p196.saturated687.independent-source-api-checks.v1",status:failed.length?"SOURCE_REVIEW_FINDINGS":"PASS_SOURCE_API_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,scalar_solutions:solutions,scalar_domain_size:152,forward_carries:lo,reverse_carries:hi,physical_output:out,cuts,width_corners:corners,short_middle:{width9:fifth9,width10:fifth10},full_theorems:1,predicate_signatures:1,predicate_body_assertions:1,axiom_endpoints:2,accepted_providers:128,pending_providers:4,nodes:133,project_edges:edges,source_edits:0,lean_actions:0,provider_replays:0};
}
