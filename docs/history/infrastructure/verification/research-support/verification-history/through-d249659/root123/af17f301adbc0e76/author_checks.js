return function(I){
 const H=new Function(I.files["hash_integrity.js"])();
 const records=[],add=(name,ok,detail={})=>records.push({name,pass:!!ok,...detail});
 const parse=n=>JSON.parse(I.files[n]); const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const core=I.files["BFourteenTenFourNineImpossible.lean"],thin=I.files["BFiveSixFiveFourteenImpossible.lean"],plan=parse("dependency_plan.json"),A=parse("reference/saturated3410_plan.json"),D=parse("reference/selected565_plan.json");
 const contracts=parse("public_contracts.json");
 const actualImports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 const publicHeaders=s=>[...s.matchAll(/^theorem ([^\s]+)([\s\S]*?) := by/gm)].map(m=>({name:m[1],type:m[2],header:m[0].slice(0,-6)}));
 for(const [name,pin]of Object.entries(I.subject_pins)){const body=I.files[name];add("subject:"+name,typeof body==="string"&&H.utf8(body).length===pin.bytes&&H.sha256(body)===pin.sha256,{pin});}
 for(const [key,target,source,auditName]of [["core",contracts.core,core,"BFourteenTenFourNineImpossible.full3.audit.lean"],["thin",contracts.thin,thin,"BFiveSixFiveFourteenImpossible.full1.audit.lean"]]){
  add(key+":imports",same(actualImports(source),target.imports));const actual=publicHeaders(source);
  add(key+":full-count",actual.length===target.full_theorem_count&&target.definition_count===0);
  add(key+":no-admissions",!/\b(?:sorry|admit|unsafe)\b|\baxiom\b|by_contra/.test(source.replace(/#print axioms[^\n]*/g,"")));
  add(key+":no-bare-parent-open",!/^open .*BThreeFourTen|^open .*BFiveSixFive/m.test(source));
  add(key+":no-new-predicates",!/^def /m.test(source));
  for(const e of target.theorem_endpoints){
   const found=actual.find(x=>x.name===e.local_name);
   add(e.name+":literal-header",!!found&&found.header===e.header,{header:e.header});
   const expected=`\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[${e.head.join(",")}]) :\n    False`;
   add(e.name+":can-head-only",e.raw_type===expected);
   const audit=`example : ∀ (t n : Nat) (d : Nat → Nat),\n    Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 4=[${e.head.join(",")}] →\n    False :=\n  _root_.${e.name}`;
   add(e.name+":full-audit",I.files[auditName].includes(audit));
   add(e.name+":axiom-prints",source.includes("#print axioms "+e.name)&&I.files[auditName].includes("#print axioms "+e.name));
  }
 }
 add("graph:counts",Object.keys(plan.providers).length===143&&Object.keys(plan.pending_providers).length===5&&plan.targets.length===2&&plan.node_count===150);
 for(const[k,v]of Object.entries(D.providers))add("old138-literal:"+k,same(plan.providers[k],v));
 for(const[k,v]of Object.entries(A.providers))add("old129-literal:"+k,same(plan.providers[k],v));
 for(const[k,v]of Object.entries(D.pending_providers))add("pending3-literal:"+k,same(plan.pending_providers[k],v));
 add("parent3410-target-literal",same(plan.pending_providers[A.target.module],A.target));
 add("parent565-target-literal",same(plan.pending_providers[D.target.module],D.target));
 const nodes={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(t=>[t.module,t]))};
 const order=plan.topological_order,positions=Object.fromEntries(order.map((k,i)=>[k,i])),reached=new Set();
 const visit=k=>{if(reached.has(k))return;reached.add(k);for(const d of plan.graph[k]??[])if(nodes[d])visit(d);};
 for(const t of plan.targets)visit(t.module);
 for(const[k,v]of Object.entries(nodes)){
  add("graph-imports:"+k,same(plan.graph[k],v.imports));
  add("graph-order:"+k,v.imports.every(d=>!nodes[d]?(d==="Lean"||d==="Std"):positions[d]<positions[k]));
 }
 add("graph:minimal-union",reached.size===150&&Object.keys(nodes).every(k=>reached.has(k)));
 for(const t of plan.targets){
  const seen=new Set();function walk(k){if(seen.has(k))return;seen.add(k);for(const d of plan.graph[k]??[])if(nodes[d])walk(d);}walk(t.module);
  const x=plan.per_target_closures[t.module];
  add("closure:"+t.module,same(x.modules,order.filter(k=>seen.has(k)))&&x.node_count===seen.size&&x.accepted_provider_count===[...seen].filter(k=>plan.providers[k]).length&&x.pending_provider_count===[...seen].filter(k=>plan.pending_providers[k]).length);
 }
 const inv=parse("accepted_api_inventory.json");
 for(const a of inv.records){
  const path="reference/"+a.module+".lean.txt",b=I.files[path],row=plan.providers[a.module];
  add("api-source:"+a.name,typeof b==="string"&&H.sha256(b)===row.source.sha256&&H.utf8(b).length===row.source.bytes);
  add("api-declaration:"+a.name,b.includes(a.whole_declaration)&&H.sha256(a.whole_declaration)===a.sha256);
  if(a.kind==="theorem")add("api-not-copied:"+a.name,!core.includes(a.whole_declaration)&&!thin.includes(a.whole_declaration));
 }
 add("macro:Ten-module-name",core.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&core.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
 add("macro:LastRows-module-name",core.includes("let supplier := `P196.Actual196TwoFourteenOuterLastRows")&&core.includes("let space := `Actual196TwoFourteenOuterAncestry"));
 add("macro:official-private-name",core.split("Lean.mkPrivateNameCore supplier (space ++ n.getId)").length-1===2);
 add("private:new-proof-only",/^private theorem growing_three_twelve_ten_eleven_source/m.test(core)&&(core.match(/^private theorem /gm)||[]).length===1);
 add("nested-carry-normalization",core.includes("rw [Alow1,Blow,Bform] at hvC"));
 add("bounded-modulo-final-bit",core.includes("have remc : (10+c)%10=c")&&core.includes("have remainder := Nat.mod_lt (C+1)"));
 add("current-width-derived",core.split("accepted141049Ten[actual_room_five_of_three]").length-1===3);
 add("previous-single-selection:3121011",core.split("ZeroGapASecondActual.previous_columns").length-1===1);
 add("previous-single-selection:7524-141049",core.split("actual_nongrowing_four_relation t n").length-1===2);
 add("NG3121011:same-clock",core.includes("actual_width_four_positive (t-1) R r")&&core.includes("actual_one_large_impossible (t-1) R r"));
 add("G3121011:same12181",core.includes("wordPrefix q 3=[12,18,1]")&&core.includes("(t-1) R 1 r (by decide) canR source"));
 add("7524:exactmode",core.includes("small_second_three_mode\n      7 5 2"));
 add("141049:zero-zero-nine",core.includes("accepted141049Ten[ng_zero_zero_nine_bit] (q 3) _ _ 1 (by decide) cell3"));
 add("thin:parent-call-once",thin.split("previous_five_six_five_selected").length-1===1);
 add("thin:whole-predicate-open",thin.includes("unfold _root_.Direct196Overflow.BFiveSixFiveSelectedReturn.FiveSixFiveEarlierAt at previous"));
 add("thin:exact-same-witness",thin.includes("_corner,_next,_maps,_one,source,_rest")&&thin.includes("(t-1) R r canR same"));
 add("thin:no-previous-reselection",!/previous_columns|actual_nongrowing_four_relation/.test(thin));
 const solve=new Function(I.files["original_scalar_equations.js"])(),scalar=parse("scalar_profiles.json");
 for(const c of scalar.cases)add("scalar-repro:"+c.head.join(","),same(solve(c.head),c.profiles));
 const cases=Object.fromEntries(scalar.cases.map(c=>[c.head.join(","),c.profiles]));
 add("scalar3121011:both-modes",same(cases["3,12,10,11"],[{mode:"NG",head:[1,16,4,15],low:[0,1,0,1],far:[1,0,1,1]},{mode:"G",head:[12,18,1,9],low:[1,1,0,0],far:[1,0,1,1]}]));
 add("scalar7524:unique",same(cases["7,5,2,4"],[{mode:"NG",head:[3,12,10,11],low:[0,1,1,1],far:[1,1,1,1]}]));
 add("scalar141049:unique",same(cases["14,10,4,9"],[{mode:"NG",head:[7,5,2,4],low:[0,0,0,0],far:[0,0,0,1]}]));
 add("scalar56514:raw-all-three",cases["5,6,5,14"].length===3&&cases["5,6,5,14"].filter(x=>x.mode==="G").length===2);
 const built=new Function(I.files["author/build_two_inverse_proofs.js"])()(parse("author/inverse_specs.json"));
 add("source-builder:inverse-proofs",core.includes(built.public2)&&core.includes(built.public3));
 add("source-builder:complete-core",core===I.files["author/source_prefix.lean.txt"]+I.files["author/first_public.lean.txt"]+built.public2+built.public3+I.files["author/complete_core_suffix.lean.txt"]);
 for(const name of ["README.md","MATHEMATICAL_ARGUMENT.md","FUTURE_BOUNDARY.md"])add("English-document:"+name,!/[\u3400-\u9fff]/u.test(I.files[name]));
 add("qualification:source-only",plan.status==="SOURCE_ONLY_UNCOMPILED"&&plan.native_actions===0&&plan.accepted_provider_replays===0&&plan.accepted_provider_rebuilds===0&&plan.object_reads===0&&plan.restoration_actions===0);
 return {schema:"p196.141049-56514.author-static-checks.v1",status:records.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"AUTHOR_CHECK_FAILURE",check_count:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,qualification:"Author static identity/API/type/graph and original-equation checks only. No Lean proof check, no independent source peer, no provider rebuild/replay, no object read or acquisition, no original transition query."};
};
