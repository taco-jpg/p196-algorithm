function reviewHigh687(I,pin){
const checks=[],add=(name,pass,evidence=null)=>checks.push({name,passed:!!pass,evidence});
const compact=s=>s.replace(/\s+/g,"");
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
const exact=(s,p)=>equal(norm(pin(s)),norm(p));
const M=JSON.parse(I.packet),P=JSON.parse(I.plan),O=JSON.parse(I.parent_plan),C=JSON.parse(I.contracts);
const source=I.source,audit=I.audit;
add("exact selected packet",pin(I.packet).blob==="f5f82966cd3c08dbae9a52d9d3c5cdbf9753dfa3");
for(const[k,body]of[["source",source],["audit",audit],["plan",I.plan]])add("exact target "+k,exact(body,M[k])&&(k==="plan"||exact(body,P.target[k])));
add("exact contracts packet row",exact(I.contracts,M.files.find(x=>x.path==="contracts.json")));
const body=source.match(/def SixEightSevenHighGrowingHistory[\s\S]*?: Prop :=\n([\s\S]*?)\n\ntheorem /)[1];
const oldbody=I.parent_source.match(/def SixEightSevenSelectedGrowingHistory[\s\S]*?: Prop :=\n([\s\S]*?)\n\ntheorem /)[1];
const inserted="      (14≤columnSum d n 3 → a=1) ∧\n";
add("one new conditional inside same existential",body.split(inserted).length===2&&body.replace(inserted,"")===oldbody);
add("declared body exact source",C.definition_endpoints[0].raw_body===body);
const auditBody=audit.slice(audit.indexOf("=>")+2,audit.indexOf(") := rfl"));
add("complete expanded audit equality",compact(auditBody)===compact(body));
const rawType=source.match(/\ntheorem actual_six_eight_seven_high_growing_history([\s\S]*?) := by/)[1];
add("complete public contract exact",rawType===C.theorem_endpoints[0].raw_type);
add("only canonical actual and head entry guards",compact(rawType)===compact("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[6,8,7]) : SixEightSevenHighGrowingHistory t n d"));
add("full theorem audit same contract",compact(audit).includes(compact("example"+rawType+" := actual_six_eight_seven_high_growing_history t n d can head")));
add("full predicate signature audit",audit.includes("example : Nat → Nat → (Nat → Nat) → Prop := SixEightSevenHighGrowingHistory"));
add("one theorem one predicate three audit examples",source.match(/^theorem /gm)?.length===1&&source.match(/^def /gm)?.length===1&&audit.match(/^example\b/gm)?.length===3);
add("source and audit exact two print endpoints",equal([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["SixEightSevenHighGrowingHistory","actual_six_eight_seven_high_growing_history"])&&equal([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["SixEightSevenHighGrowingHistory","actual_six_eight_seven_high_growing_history"]));
add("no holes/custom axiom/unsafe/native_decide",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source)&&!/^axiom\b/m.test(source));
add("explicit options no implicit assumptions",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
const imported=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
add("exact two direct imports",equal(imported,P.target.imports));
add("no added width/time/fourth public premise",!rawType.includes("room")&&!rawType.includes("clock")&&!rawType.includes("14≤")&&!rawType.includes("≤t"));

const preserve=["can'","head'","room","clock","bound","r","R","prev","ad","roomR","width","next","maps","one","outer","tail","a","b","ha","hb","selected"];
add("parent selected history consumed once",source.includes("actual_six_eight_seven_selected_growing_history t n d can head")&&source.match(/:=\s*actual_six_eight_seven_selected_growing_history/g)?.length===1);
add("same outer tuple returned with one inserted field",compact(source).includes(compact("exact ⟨"+preserve.join(",")+",highFirst,prefix,low1,low2,low3⟩")));
add("no existential reselection",!source.includes("Classical.choose")&&!source.includes("Exists.choose")&&!source.includes("choose "));
add("same predecessor clock and canon passed to bound",source.includes("(t-1) R r prev source"));
add("same physical tail passed unchanged",source.includes("(segment (columnSum r R) 1 3) tail first second fourthBound"));
add("a0 forces b1 only from retained parent selection",source.includes("have a0 : a=0 := by omega")&&source.includes("rcases selected with h | h")&&source.includes("False.elim (aa h)"));
add("actual parent prefix rewritten to15214",source.includes("simpa only [a0,b1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using prefix"));
add("both source coefficient projections use same prefix",source.includes("congrArg (fun xs : List Nat => xs.getD 1 0) source")&&source.includes("congrArg (fun xs : List Nat => xs.getD 2 0) source"));
add("public parent bound has no width or clock premise",/theorem actual_fifteen_two_fourteen_fourth_le_seventeen\s+\(t n : Nat\) \(d : Nat → Nat\)\s+\(can : Canonical \(orbit 196 t\) d n\)\s+\(head : wordPrefix \(columnSum d n\) 3=\[15,2,14\]\) :\s+columnSum d n 3≤17/.test(I.bound_source));
add("public overflow_uncons exact recursive carries",compact(I.slice01).includes(compact("∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ SevenColumn.carry prev z = y ∧ v = lowDigit a x + lowDigit prev z ∧ OverflowTail p r a (SevenColumn.carry a x) z")));
add("terminal reverse carry available without width assumption",compact(I.inverse).includes(compact("theorem OverflowTail.outer_carry {p s : List Nat} {a x y : Nat} (h : OverflowTail p s a x y) : ∃ z, z < 2 ∧ carry a z = y")));
add("lowDigit and carry exact arithmetic",I.inverse.includes("def carry (a x : Nat) : Nat := (a + x) / 10")&&I.inverse.includes("def lowDigit (a x : Nat) : Nat := (a + x) % 10"));
add("segment coefficient offsets definitional",compact(I.actual_prefix).includes(compact("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n"))&&I.actual_prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
add("three uncons and final reverse relation retained",source.match(/:= overflow_uncons /g)?.length===3&&source.includes("obtain ⟨r,hr,reverse⟩ := tail2.outer_carry"));
add("both exact forward shifted tails",source.includes("change OverflowTail [7,v] s1 2 0 z at tail0")&&source.includes("change OverflowTail [v] s2 14 1 w at tail1"));
add("final integer argument uses coefficient bound and quotient relation",source.includes("have Dbound : D≤17")&&source.includes("Nat.mod_add_div (D+1) 10")&&source.includes("simp only [SevenColumn.carry] at reverse")&&source.includes("rw [cc] at hv2 reverse"));
const low=(a,b)=>(a+b)%10,carry=(a,b)=>Math.floor((a+b)/10);
const first=[0,1].filter(z=>carry(15,z)===1&&8===low(2,1)+low(15,z));
const second=[0,1].filter(w=>carry(2,w)===0&&7===low(14,0)+low(2,w));
add("first physical equation uniquely forcesz0",equal(first,[0]));
add("second physical equation uniquely forcesw1",equal(second,[1]));
const cells=[];
for(let D=0;D<=17;D++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)if(carry(14,c)===1&&carry(D,r)===c)cells.push({D,c,r,v:low(D,1)+low(14,c)});
add("exhaustive36 final physical cells",cells.length===36&&cells.every(x=>x.v<=13),{cells:cells.length,min:Math.min(...cells.map(x=>x.v)),max:Math.max(...cells.map(x=>x.v))});
add("both neutral9 branches retained",cells.some(x=>x.D===9&&x.c===0&&x.r===0&&x.v===4)&&cells.some(x=>x.D===9&&x.c===1&&x.r===1&&x.v===5));
add("reverse carry is essential",low(8,1)+low(14,1)===14&&![0,1].some(r=>carry(8,r)===1));
add("bound13 not weakened to12",cells.some(x=>x.v===13));

const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const rows=Object.entries(P.providers),pending=rows.filter(([,r])=>r.object===null);
add("exact128 accepted plus4 pending",rows.length===132&&pending.length===4&&P.accepted_provider_count===128&&P.pending_provider_count===4&&P.node_count===133);
for(const[name,r]of Object.entries(O.providers))add("literal qualified inherited row: "+name,canon(P.providers[name])===canon(r));
add("old128 qualification reused explicitly",pin(I.parent_plan).blob==="1bd5ba33cd4ed5a98fbdf079cd04764580a0f3b9"&&pin(I.parent_peer).blob==="b87bc774583a1c929d91cd42bf9f9a0de4175e39"&&JSON.parse(I.parent_peer).qualifications.accepted_provider_count===128);
const pendingPins={
"P196.Direct196Overflow.BSixEightSevenGrowingRefinement":"e0eccef084856321464d12b2bae4d8a6726e7e01",
"P196.Direct196Overflow.BFifteenTwoFiveObstruction":"c6ae97ec8de66f46360916437d055bbb7bdede9c",
"P196.Direct196Overflow.BSixEightSevenSelectedGrowing":"92f57dcf37a84ccaeaeb1a434223934bf9965a4c",
"P196.Direct196Overflow.BFifteenTwoFourteenFourthBound":"da4ac679940b72357c454c684a08ab112dd808d5"};
for(const[name,id]of Object.entries(pendingPins))add("explicit pending supplier unchanged: "+name,P.providers[name].source.git_blob===id&&P.providers[name].object===null&&P.providers[name].verification_status==="SOURCE_ONLY_UNCOMPILED");
add("selected parent exact source and audit",exact(I.parent_source,P.providers["P196.Direct196Overflow.BSixEightSevenSelectedGrowing"].source)&&exact(I.parent_audit,P.providers["P196.Direct196Overflow.BSixEightSevenSelectedGrowing"].audit));
add("15214 exact pending source",exact(I.bound_source,P.providers["P196.Direct196Overflow.BFifteenTwoFourteenFourthBound"].source));
for(const[key,name]of[["slice01","P196.Actual196FourteenSourceNineReturnSlice01"],["inverse","P196.Agent104P620Witness.PrefixInverse"],["actual_prefix","P196.Agent104P620Witness.ActualPrefix"]])add("exact bounded reused API source: "+name,exact(I[key],P.providers[name].source));
const graph=P.graph,order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i])),names=[...Object.keys(P.providers),P.target.module];
add("exact133-node topology",order.length===133&&new Set(order).size===133&&equal([...order].sort(),names.sort())&&equal(Object.keys(graph).sort(),[...order].sort()));
let edges=0;
for(const[name,deps]of Object.entries(graph)){
 const imports=name===P.target.module?P.target.imports:P.providers[name].imports;
 add("graph exact project imports: "+name,equal(deps,imports.filter(x=>x.startsWith("P196."))));
 add("topological dependency order: "+name,deps.every(d=>Object.hasOwn(pos,d)&&pos[d]<pos[name]));
 edges+=deps.length;
}
add("207 exact project edges",edges===207);
const reach=new Set;function walk(n){if(reach.has(n))return;reach.add(n);for(const x of graph[n])walk(x);}walk(P.target.module);
add("complete reachable minimal selected closure",reach.size===133);
add("standard roots explicit",equal(P.standard_runtime_roots,["Lean","Std"]));
add("native/provider proof work absent",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&M.native_actions===0&&P.p196==="UNRESOLVED");
const failed=checks.filter(x=>!x.passed);
return{schema:"p196.high687.independent-source-api-checks.v1",status:failed.length?"SOURCE_REVIEW_FINDINGS":"PASS_SOURCE_API_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,scalar_cells:cells,full_theorems:1,predicate_signatures:1,predicate_body_assertions:1,axiom_endpoints:2,accepted_providers:128,pending_providers:4,nodes:133,project_edges:edges,source_edits:0,lean_actions:0,accepted_provider_replays:0};
}
