return function verify(I) {
  const H=new Function(I.hash_helper)(), P=new Function(I.source_parser)();
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,pass:!!ok,detail:detail||null});
  const norm=P.norm;
  for(const [key,pin] of Object.entries(I.pins)) {
    const got=H.pin(I[key]);
    for(const f of Object.keys(pin)) check("identity."+key+"."+f,got[f]===pin[f],{expected:pin[f],actual:got[f]});
  }
  const plan=JSON.parse(I.plan), original=JSON.parse(I.parent_plan), scalarPlan=JSON.parse(I.scalarPlan), C=JSON.parse(I.contract);
  const rows=plan.providers, scalar=Object.values(plan.pending_providers)[0], target=plan.targets[0];
  check("providers.count",Object.keys(rows).length===124);
  check("providers.keyset",JSON.stringify(Object.keys(rows))===JSON.stringify(Object.keys(original.providers)));
  for(const [m,r] of Object.entries(rows)) check("provider.literal."+m,JSON.stringify(r)===JSON.stringify(original.providers[m]));
  check("qualification.source_only",plan.status==="SOURCE_ONLY_UNCOMPILED"&&scalar.status===plan.status&&target.status===plan.status);
  check("qualification.no_actions",plan.native_actions===0&&plan.accepted_provider_replays===0);
  check("source_pattern.not_imported",!I.physical.includes("import P196.Direct196Overflow.BCase100SeventhThreeTwelve"));
  check("standard_roots",JSON.stringify(plan.standard_roots)===JSON.stringify(["Lean","Std"]));
  const names=Object.keys(plan.graph), visited=new Set(), active=new Set(), topo=[];
  let acyclic=true,missing=[];
  function dfs(m) { if(visited.has(m))return;if(active.has(m)){acyclic=false;return;}if(!plan.graph[m]){missing.push(m);return;}active.add(m);for(const d of plan.graph[m])dfs(d);active.delete(m);visited.add(m);topo.push(m); }
  dfs(target.module);
  check("graph.acyclic",acyclic&&missing.length===0,{missing});
  check("graph.exact_reachable",visited.size===126&&names.every(n=>visited.has(n)));
  check("graph.edge_count",Object.values(plan.graph).reduce((n,a)=>n+a.length,0)===194&&plan.project_import_edges===194);
  check("graph.topological_order",JSON.stringify(topo)===JSON.stringify(plan.topological_order));
  for(const [m,r] of Object.entries(rows))check("graph.provider_imports."+m,JSON.stringify(plan.graph[m])===JSON.stringify(r.imports.filter(x=>x.startsWith("P196."))));
  for(const [k,r] of [["scalar",scalar],["physical",target]]) {
    const imports=Array.from(I[k].matchAll(/^import (\S+)$/gm),m=>m[1]);
    check("imports."+k,JSON.stringify(imports)===JSON.stringify(r.imports));
    check("graph.new."+k,JSON.stringify(plan.graph[r.module])===JSON.stringify(r.imports.filter(x=>x.startsWith("P196."))));
    const ep=r.theorem_endpoints[0], local=ep.split(".").pop(), signature=P.signature(I[k],local);
    const ex=P.examples(I[k+"Audit"]);
    check("audit.one_full."+k,ex.length===1);
    check("audit.literal_type."+k,norm(ex[0].split(":= by")[0])===norm(signature));
    check("audit.exact_application."+k,norm(ex[0].split(":= by")[1])===norm("exact _root_."+ep+" "+C[k+"_argument_names"].join(" ")));
    check("audit.imported_endpoint."+k,I[k+"Imported"]==="import "+r.module+"\n#print axioms "+ep+"\n");
    check("audit.full_axiom_print."+k,I[k+"Audit"].includes("#print axioms "+ep));
    check("source.local_axiom_print."+k,I[k].includes("#print axioms "+local));
    check("source.single_theorem."+k,Array.from(I[k].matchAll(/^theorem /gm)).length===1);
    check("source.no_defs."+k,!/^(?:def|structure|inductive) /m.test(I[k]));
    check("source.no_admission."+k,!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom /m.test(I[k]));
    check("contract.literal_type."+k,norm(C.public_statements[k])===norm(signature));
    check("status.no_object."+k,!("object" in r));
  }
  check("scalar.exact_frozen",H.pin(I.scalar).git_blob==="0c48ca6fcc510331a884cf8bf45234c0759b84d1");
  check("scalar.minimal_plan",scalarPlan.node_count===1&&scalarPlan.project_import_edges===0&&Object.keys(scalarPlan.providers).length===0&&JSON.stringify(scalarPlan.targets[0])===JSON.stringify(scalar));
  check("physical.argument_count",C.physical_argument_names.length===29);
  check("scalar.argument_count",C.scalar_argument_names.length===63&&C.scalar_call_arguments.length===63);
  const endpoint=scalar.theorem_endpoints[0],marker="  exact _root_."+endpoint+"\n";
  const at=I.physical.indexOf(marker),call=I.physical.slice(at+marker.length,I.physical.indexOf("\n\n#print",at));
  check("scalar.call_once",at>=0&&I.physical.split(marker).length===2);
  check("scalar.exact_all63_arguments",norm(call)===norm(C.scalar_call_arguments.join(" ")));
  check("physical.signature.room8",C.public_statements.physical.includes("(room : 8≤W)"));
  check("physical.signature.conclusion",C.public_statements.physical.endsWith("x 5=9 ∧ x 6=14 ∧ x 7=8"));
  for(const [map,signature] of Object.entries(C.full_maps))check("physical.full_map."+map,norm(C.public_statements.physical).includes(norm("("+map+" : "+signature+")")));
  check("physical.no_clock_or_canonical_premise",!/\bCanonical\b|\borbit\b|\bt\s*:/.test(C.public_statements.physical));
  check("physical.original_x_far5",C.public_statements.physical.includes("(xFar5 : carry x (W+2-5)=1)"));
  check("physical.fifth_values",I.physical.includes("(wFifth : w 4=1)")&&I.physical.includes("(dFifth : d 4=5)"));
  check("physical.full_four_head_cases",I.physical.includes("(wSixth : w 5=4 ∨ w 5=13)")&&I.physical.includes("(wSeventh : w 6=8 ∨ w 6=17)"));
  check("physical.low_ports",I.physical.includes("(wLow5 : carry w 5=0)")&&I.physical.includes("(zLow5 : carry z 5=1)")&&I.physical.includes("(yLow5 : carry y 5=0)")&&I.physical.includes("(dLow5 : carry d 5=0)"));

  const bitSpecs=[["wf6bit","w","W",6,"aw"],["wf7bit","w","W",7,"aw"],
    ["zf6bit","z","W+1",6,"az"],["zf7bit","z","W+1",7,"az"],["zf8bit","z","W+1",8,"az"],
    ["yf6bit","y","W+1",6,"ay"],["yf7bit","y","W+1",7,"ay"],["yf8bit","y","W+1",8,"ay"],
    ["df6bit","d","W+1",6,"ad"],["df7bit","d","W+1",7,"ad"],["df8bit","d","W+1",8,"ad"],
    ["xf6bit","x","W+2",6,"ax"],["xf7bit","x","W+2",7,"ax"]];
  for(const [name,q,L,i,ad] of bitSpecs) {
    const expected="have "+name+" : carry "+q+" ("+L+"-"+i+")≤1 := carry_bounded "+q+" ("+L+") "+ad+".2.2.1 ("+L+"-"+i+") (by omega)";
    check("physical.carry_bit."+name,norm(I.physical).includes(norm(expected)));
  }
  const reverseSpecs=[["wFar5","w","W",5,"aw"],["wFar6","w","W",6,"aw"],
    ["zFar6","z","W+1",6,"az"],["zFar7","z","W+1",7,"az"],
    ["yFar6","y","W+1",6,"ay"],["yFar7","y","W+1",7,"ay"],
    ["dFar5","d","W+1",5,"ad"],["dFar6","d","W+1",6,"ad"],["dFar7","d","W+1",7,"ad"],
    ["xFar6","x","W+2",6,"ax"]];
  for(const [name,q,L,i,ad] of reverseSpecs) {
    const expected="have "+name+" : carry "+q+" ("+L+"-"+i+")=("+q+" "+i+"+carry "+q+" ("+L+"-"+(i+1)+"))/10 := by have h := (folded_carry_transition "+q+" ("+L+") "+i+" (by omega) "+ad+".2.2.2.1).2 simpa only [Nat.sub_sub,Nat.reduceAdd] using h";
    check("physical.reverse_equation."+name,norm(I.physical).includes(norm(expected)));
  }
  const xPort="have xPort : (x 5+carry x (W+2-6))/10=1 := by have h := (folded_carry_transition x (W+2) 5 (by omega) ax.2.2.2.1).2 simpa only [Nat.sub_sub,Nat.reduceAdd,xFar5] using h.symm";
  check("physical.original_reverse_port",norm(I.physical).includes(norm(xPort)));
  for(const [q,L,ad,mode,map]of[["z","W+1","az","nz","mz"],["y","W+1","ay","ny","my"]]) {
    for(const i of [5,6,7]) {
      check("physical.NG_api."+q+i,I.physical.includes("folded_emission_no_overflow "+q+" ("+L+") "+i+" (by omega) "+ad+".2.2.2.1 "+mode));
      check("physical.same_full_map."+q+i,I.physical.includes("rw ["+map+" "+i+" (by omega),"));
    }
  }
  for(const[q,L,ad,mode,map]of[["w","W","aw","gw","mw"],["d","(W+1)","ad","gd","md"]]) {
    for(const i of [5,6,7])check("physical.G_api."+q+i,I.physical.includes("case100U0FourEightGrowingEmission "+q+" "+L+" "+i+" "+ad+" (by decide) (by omega) "+mode));
  }
  const lowExpected=["have wLow6 : carry w 6=w 5/10","have zLow6 : carry z 6=(z 5+1)/10","have zLow7 : carry z 7=(z 6+(z 5+1)/10)/10","have yLow6 : carry y 6=y 5/10","have yLow7 : carry y 7=(y 6+y 5/10)/10","have dLow6 : carry d 6=d 5/10","have dLow7 : carry d 7=(d 6+d 5/10)/10"];
  for(const s of lowExpected)check("physical.low_recurrence."+s.split(" ")[1],norm(I.physical).includes(norm(s)));
  check("physical.dx6_zero_normalization",I.physical.includes("simpa only [md 5 (by omega),dLow5,Nat.add_zero,dFifth,dFar5] using cell"));
  check("physical.dx8_same_map",I.physical.includes("rw [md 7 (by omega),dLow7] at dx8"));
  check("physical.yd8_same_map",I.physical.includes("rw [my 7 (by omega),yLow7] at yd8"));
  check("physical.z_lower_case_split",I.physical.includes("rcases wSeventh with h | h <;> rcases bit with f | f <;>"));
  const residues=[8,17].flatMap(v=>[0,1].map(b=>(v+b)%10));
  check("physical.closed_four_residues",JSON.stringify(residues)==="[8,9,7,8]"&&residues.every(v=>v>=7),residues);

  const bt=String.fromCharCode(96);
  const macro="macro \"case100U0FourEightGrowingEmission\" : term => do\n  let supplier := "+bt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn\n  let name := "+bt+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission\n  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw⟩";
  check("private.exact_official_name",I.physical.includes(macro));
  check("private.no_helper_copy",!/^private theorem /m.test(I.physical));
  const gHeader="private theorem growing_emission\n    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)\n    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :\n    nextColumns p L i =\n      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by";
  check("supplier.growing_full_header",I.ten_supplier.includes(gHeader));
  check("supplier.growing_namespace",I.ten_supplier.includes("namespace Direct196Overflow.BTenEighteenZeroNineReturn"));
  for(const name of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow"])check("supplier.foundation."+name,new RegExp("^theorem "+name+"\\b","m").test(I.foundation));
  check("source_pattern.attribution",I.physical.includes("ed4e9b41b231bd1dbe2912dca87289fd47d4b8ed"));
  check("contract.pending_review",C.independent_review==="PENDING"&&C.native==="NOT_RUN"&&C.provider_replay===0);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196.case100.u0-four-eight.author-check-result.v1",status:failed.length?"AUTHOR_CHECK_FAILED":"AUTHOR_CHECK_PASS_SOURCE_ONLY",passed:checks.length-failed.length,failed:failed.length,checks,qualification:"Executed pure JavaScript source, statement, API, exact metadata, and graph checks only. The four closed remainder values support the new eighth lower bound. Root's scalar profiles were not rerun. No Lean elaboration, native action, provider proof replay, object acquisition, or independent source peer is claimed.",native_actions:0,accepted_provider_replays:0};
};