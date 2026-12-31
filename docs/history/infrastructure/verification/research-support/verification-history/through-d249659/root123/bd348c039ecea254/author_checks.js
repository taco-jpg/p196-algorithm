return function(I){
 const H=new Function(I.files["hash_integrity.js"])(),P=JSON.parse(I.files["dependency_plan.json"]),old=JSON.parse(I.files["reference/original138_plan.json"]),T=JSON.parse(I.files["public_contracts.json"]),S=I.files["BSevenElevenTenFourthBound.lean"],A=I.files["BSevenElevenTenFourthBound.full3.audit.lean"],rows=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,pass,extra={})=>rows.push({name,pass:!!pass,...extra});
 for(const[name,p]of Object.entries(I.subject_pins)){const b=I.files[name];add("subject:"+name,H.utf8(b).length===p.bytes&&H.sha256(b)===p.sha256,{pin:p});}
 add("public-count",T.full_theorem_count===3&&T.definition_count===0&&(S.match(/^theorem /gm)||[]).length===3);
 const specs=[["actual_seven_eleven_ten_fourth_le_sixteen",3,[7,11,10],"columnSum d n 3≤16"],["actual_fifteen_three_two_fourth_le_fourteen",3,[15,3,2],"columnSum d n 3≤14"],["actual_fifteen_three_two_sixteen_impossible",4,[15,3,2,16],"False"]];
 for(const[name,w,head,out]of specs){
  const e=T.theorem_endpoints.find(e=>e.local_name===name),tag="theorem "+name,start=S.indexOf(tag),end=S.indexOf(" := by",start),actual=S.slice(start,end);
  const expected=`\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) ${w}=[${head.join(",")}]) :\n    ${out}`;
  add(name+":full-header",!!e&&e.header===actual&&e.raw_type===expected,{header:actual});
  const audit=`example : ∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) ${w}=[${head.join(",")}] →\n    ${out} :=\n  _root_.${e.name}`;
  add(name+":full-audit",A.includes(audit));
  add(name+":prints",S.includes("#print axioms "+e.name)&&A.includes("#print axioms "+e.name));
 }
 add("no-admissions",!/\b(?:sorry|admit|unsafe)\b|\baxiom\b|by_contra/.test(S.replace(/#print axioms[^\n]*/g,"")));
 add("no-new-predicates",!/^def /m.test(S));
 add("literal-target",same(P.target,T));
 add("literal-imports",same(T.imports,[...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
 add("counts",Object.keys(P.providers).length===125&&P.accepted_provider_count===125&&P.pending_provider_count===0&&P.node_count===126&&!P.pending_providers);
 for(const[k,v]of Object.entries(P.providers))add("literal-old-row:"+k,same(v,old.providers[k]));
 const nodes={...P.providers,[T.module]:T},order=P.topological_order,index=Object.fromEntries(order.map((k,i)=>[k,i])),seen=new Set();
 function walk(k){if(seen.has(k))return;seen.add(k);for(const d of P.graph[k]??[])if(nodes[d])walk(d);}
 walk(T.module);
 for(const[k,v]of Object.entries(nodes)){
  add("literal-import-graph:"+k,same(P.graph[k],v.imports));
  add("acyclic-order:"+k,v.imports.every(d=>nodes[d]?index[d]<index[k]:["Lean","Std"].includes(d)));
 }
 add("minimal-all126",seen.size===126&&Object.keys(nodes).every(k=>seen.has(k)));
 add("pending-old-parents-not-used",Object.keys(old.pending_providers).every(k=>!nodes[k])&&!nodes[old.target.module]);
 add("old125-status-qualified",P.qualification.includes("three-stage")&&P.qualification.includes("four-stage")&&P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_reads===0);
 const inv=JSON.parse(I.files["accepted_api_inventory.json"]);
 for(const e of inv.records){
  const b=I.files["reference/"+e.module+".lean.txt"],p=P.providers[e.module].source;
  add("api-source:"+e.name,H.sha256(b)===p.sha256&&H.utf8(b).length===p.bytes);
  add("api-body:"+e.name,b.includes(e.whole_declaration)&&H.sha256(e.whole_declaration)===e.sha256);
  if(e.kind==="theorem")add("api-not-copied:"+e.name,!S.includes(e.whole_declaration));
 }
 const selected=inv.records.find(x=>x.name==="actual_seven_high_growing_predecessor");
 add("seven-high-width5",selected.header.includes("(hL : 5 ≤ L)")&&selected.header.includes("(hv : v = 11 ∨ v = 16)")&&selected.header.includes("K+1 = L"));
 add("direct-history-call-once",S.split("Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor").length-1===1);
 add("no-old-mode-reproof",!S.includes("actual_three_large_impossible")&&!S.includes("ZeroGapASecondActual.previous_columns"));
 add("balance7-4",S.includes("growing_source_balance 7 4 1 A a b"));
 add("balance4-6",S.includes("growing_source_balance 4 6 a B b c"));
 add("nested-low-normalization",S.includes("rw [Alow,Blow,Bform] at hvC")&&S.includes("rw [Bform] at hyC"));
 add("output-bound6",S.includes("growing_output_bounds 6 b x C c hb hc hyC hvC"));
 add("no-bit-selection",!/\bhave (?:a0|a1|b0|b1)\b/.test(S));
 add("room-derived-both",S.split("accepted1532Ten[actual_room_five_of_three]").length-1===2);
 add("same1532-selected-once",S.split("actual_nongrowing_four_relation t n").length-1===1);
 add("same71110-bound-call",S.includes("actual_seven_eleven_ten_fourth_le_sixteen (t-1) R r canR source"));
 add("own-let-q-normalization",S.includes("change carry q R=1 at one")&&S.includes("change carry q R=0 at zero")&&S.includes("change q 3≤16 at bound"));
 add("physical-fourth-normalization",S.includes("change carry q 4=(q 3+1)/10 at forward")&&S.includes("change 1=(q 3+carry q (R-4))/10 at reverse")&&S.includes("2*q 3+1+carry q (R-4) at equation"));
 add("wrapped-nine-retained",S.includes("have sourceLower : 9≤q 3")&&!S.includes("10≤q 3"));
 add("private-alias-exact",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 const solve=new Function(I.files["original_scalar_equations.js"])(),e=JSON.parse(I.files["scalar_profiles.json"]),g=[],ng=[];
 for(let x=0;x<=18;x++){for(const r of solve([7,11,10,x]).filter(x=>x.mode==="G"))g.push({output:[7,11,10,x],...r});for(const r of solve([15,3,2,x]).filter(x=>x.mode==="NG"))ng.push({output:[15,3,2,x],...r});}
 const kept=ng.filter(r=>r.head[3]<=16);
 add("scalar-growing-exact",same(g,e.growing71110)&&g.length===152);
 add("scalar-growing-bound",g.every(r=>r.output[3]<=16)&&Math.max(...g.map(r=>r.output[3]))===16);
 add("scalar-both-first-bit",same([...new Set(g.map(r=>r.far[0]))].sort(),[0,1]));
 add("scalar-both-second-bit",same([...new Set(g.map(r=>r.far[1]))].sort(),[0,1]));
 add("scalar-both-final-bit",same([...new Set(g.map(r=>r.far[3]))].sort(),[0,1]));
 add("scalar-NG-all19",same(ng,e.ng1532)&&ng.length===19);
 add("scalar-NG-keep15",same(kept,e.ng1532_after_source_bound)&&kept.length===15);
 add("scalar-NG-bound14",kept.every(r=>r.output[3]<=14)&&Math.max(...kept.map(r=>r.output[3]))===14);
 add("scalar-wrapped-nine-live",kept.some(r=>r.head[3]===9&&r.output[3]===0&&r.far[3]===1));
 add("scalar-exact153216",same(solve([15,3,2,16]),e.exact153216)&&same(e.exact153216,[{mode:"NG",head:[7,11,10,17],low:[0,1,1,1],far:[1,1,1,1]}]));
 for(const n of ["README.md","MATHEMATICAL_ARGUMENT.md","FUTURE_BOUNDARY.md"])add("English-doc:"+n,!/[\u3400-\u9fff]/u.test(I.files[n]));
 return{schema:"p196.71110-1532.author-static-result.v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"AUTHOR_CHECK_FAILURE",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,records:rows,qualification:"Author-only static full-type/API/identity/graph checks plus direct original-equation finite diagnostics. No Lean proof check, independent source peer, native gate, provider rebuild/replay, object read/acquisition, restoration or original transition query."};
};
