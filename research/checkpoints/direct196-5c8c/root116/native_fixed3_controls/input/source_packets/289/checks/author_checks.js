return function runChecks(files) {
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))(),J=JSON.parse,checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,condition,detail){checks.push({id,pass:!!condition,detail});if(!condition)throw Error(id+": "+JSON.stringify(detail));}
 const S=files["BTwoEightNineFourthBound.lean"],A=files["BTwoEightNineFourthBound.full3.audit.lean"],P=J(files["dependency_plan.json"]),O=J(files["reference/old124_plan.json"]),C=J(files["public_contract.json"]),U=J(files["utility_attribution.json"]),D=J(files["preseal_normalization.json"]);
 ck("hash.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","functional vector");
 ck("hash.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","functional vector");
 for(const [label,body,pin]of[["source",S,P.target.source],["audit",A,P.target.audit],["old124",files["reference/old124_plan.json"],P.original_old124_plan],["original_source",files["original/BTwoEightNineFourthBound.lean"],D.old_source]]){
  ck(label+".bytes",utf8(body).length===pin.bytes,pin.bytes);ck(label+".sha256",sha256(body)===pin.sha256,pin.sha256);
 }
 ck("source.imports",eq([...S.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),P.target.imports),P.target.imports);
 ck("source.no_admission",!/\b(sorry|admit|axiom|unsafe)\b/.test(S),"no admissions or unsafe declaration");
 ck("source.no_unavailable_tactic",!/\bby_contra\b/.test(S),"Std-compatible case proofs");
 ck("source.options",S.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 1000000"),"literal options");
 ck("source.private_applications_only",eq([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["growing_one_four_four_fourth_bound","growing_two_eight_nine_fourth_bound"]),"two new application bounds, no accepted helper copies");
 ck("source.private_macro_module",S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"),"accepted physical module");
 ck("source.private_macro_namespace",S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"),"accepted declaration namespace");
 ck("source.private_macro_constructor",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"official private-name construction");
 const srcNames=[...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),examples=[...A.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)$/gm)];
 ck("public.count",srcNames.length===3&&C.theorems.length===3&&examples.length===3,"full3/no definitions");
 ck("public.order",eq(srcNames,C.theorems.map(x=>x.local_name)),srcNames);
 ck("audit.import",A.startsWith("import "+P.target.module+"\n"),P.target.module);
 for(let i=0;i<C.theorems.length;i++){
  const x=C.theorems[i],begin=S.indexOf("theorem "+x.local_name),end=S.indexOf(" := by",begin);
  ck(x.local_name+".source_full_type",S.slice(begin,end)==="theorem "+x.local_name+x.raw_type,x.raw_type);
  ck(x.local_name+".audit_full_type",examples[i][1]===x.raw_type,x.raw_type);
  ck(x.local_name+".audit_application",examples[i][2]==="_root_."+x.name+" "+x.callers.join(" "),x.callers);
  ck(x.local_name+".source_axioms",S.includes("#print axioms "+x.name),x.name);
  ck(x.local_name+".audit_axioms",A.includes("#print axioms "+x.name),x.name);
  ck(x.local_name+".guard_scope",x.raw_type.includes("(t n : Nat) (d : Nat → Nat)")&&!/\((?:room|width|age|positive|hL|ht)\b/.test(x.raw_type),"only actual canonical and exact head");
  ck(x.local_name+".original_type",files["original/BTwoEightNineFourthBound.lean"].includes("theorem "+x.local_name+x.raw_type+" := by"),"author preseal normalization preserved type");
 }
 ck("public.definition_count",!/^def /m.test(S)&&P.target.definition_count===0,"none");
 ck("normalization.forward",files["original/BTwoEightNineFourthBound.lean"].replace(D.old_text,D.new_text)===S,"single local q spelling");
 ck("normalization.inverse",S.replace(D.new_text,D.old_text)===files["original/BTwoEightNineFourthBound.lean"],"exact original source recovered");
 ck("normalization.not_native",D.native_failure===false,"no failure or acceptance imputed");
 ck("graph.provider_count",Object.keys(P.providers).length===124&&P.accepted_provider_count===124,"124 qualified old records");
 ck("graph.no_pending",P.pending_provider_count===0,"all imported suppliers established in inherited inventory");
 ck("graph.node_count",Object.keys(P.graph).length===125&&P.node_count===125,"124 providers plus target");
 for(const [m,r]of Object.entries(P.providers)){
  ck(m+".literal_row",eq(r,O.providers[m]),"whole original provider qualification retained");
  ck(m+".graph_imports",eq(P.graph[m],r.imports),"literal exact import list");
  ck(m+".source_object_pins",typeof r.source.sha256==="string"&&r.source.sha256.length===64&&typeof r.object.sha256==="string"&&r.object.sha256.length===64&&r.source.bytes>0&&r.object.bytes>0,"inherited source/object pair only");
 }
 const seen=new Set,active=new Set,order=[],terminal=new Set;
 function visit(m){if(!m.startsWith("P196.")){terminal.add(m);return;}ck("graph.node_exists."+m,Array.isArray(P.graph[m]),m);if(seen.has(m))return;ck("graph.acyclic."+m,!active.has(m),m);active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(P.target.module);
 ck("graph.minimal",seen.size===125&&Object.keys(P.graph).every(x=>seen.has(x)),"every selected node reachable");
 ck("graph.topological_order",eq(order,P.topological_order),"derived exact dependency order");
 ck("graph.terminals",eq([...terminal].sort(),["Lean","Std"]),"only established runtime roots");
 const aliases=[...S.matchAll(/accepted289Ten\[(\w+)\]/g)].map(x=>x[1]);
 ck("donors.alias_set",eq([...new Set(aliases)].sort(),U.donors.filter(x=>x.kind==="official_private_alias").map(x=>x.local_name).sort()),"all six private aliases accounted for");
 ck("donors.count",U.donors.length===16&&U.private_alias_count===6&&U.public_declared_donor_count===10,"six private, ten named public");
 for(const x of U.donors){
  const body=files[x.reference_path],r=P.providers[x.module];
  ck(x.name+".source_identity",utf8(body).length===x.source.bytes&&sha256(body)===x.source.sha256,"complete accepted donor source bytes");
  ck(x.name+".provider",eq(x.original_qualified_provider,r),"literal inherited qualification");
  ck(x.name+".declaration",body.includes(x.declaration_text)&&body.includes(x.raw_header),x.raw_header);
  ck(x.name+".access",x.kind==="official_private_alias"?x.raw_header.startsWith("private theorem "):x.raw_header.startsWith("theorem "),"private/public distinction");
  ck(x.name+".no_copy",!S.includes(x.declaration_text.trim()),"direct invocation only");
  ck(x.name+".zero_credit",x.new_proof_credit===0,"accepted theorem reused");
 }
 ck("proof.144_small_width",S.includes("have room4 : 4≤n")&&S.includes("by_cases four : n=4")&&S.includes("show n-1-0=3 by omega"),"width4 reflection retained");
 ck("proof.144_head_one_once",(S.match(/:=\n      actual_head_one_growing_predecessor/g)||[]).length===1,"same actual source once");
 ck("proof.289_previous_once",(S.match(/ZeroGapASecondActual.previous_columns t n d/g)||[]).length===1,"same actual source once");
 ck("proof.all_modes",S.includes("rcases modes with zero | one"),"both incoming modes");
 ck("proof.144_balances",S.includes("growing_source_balance 1 3 1")&&S.includes("growing_source_balance 3 1 z")&&S.includes("growing_output_bounds 1 w v c f"),"accepted balance/bound applications");
 ck("proof.289_balances",S.includes("growing_source_balance 2 6 1")&&S.includes("growing_source_balance 6 3 z")&&S.includes("growing_output_bounds 3 w v c f"),"accepted balance/bound applications");
 ck("proof.289_ng_ports",["change q 0=1","change q 1=4","change q 2=4","change carry q 3=0","change carry q (R-3)=1"].every(x=>S.includes(x)),"source144, physical third ports0/1");
 ck("proof.289_same_bound",S.includes("actual_one_four_four_fourth_le_eleven (t-1) R r canR source")&&S.includes("change q 3≤11 at sourceBound"),"same canonical source, no head-only reselection");
 ck("proof.289_physical_cell4",S.includes("accepted289Ten[ng_cell] q R 3 0 1 (columnSum d n 3)")&&S.includes("show carry q 4=0 ∨ carry q 4=1"),"actual outgoing bit split");
 const solve=(new Function(files["checks/original_cells.js"]))(),E=J(files["scalar_evidence.json"]);
 for(const row of E.rows)for(const c of row.cases)ck("scalar."+row.head.join("_")+"_"+c.fourth,eq(solve([...row.head,c.fourth]),[...c.nongrowing,...c.growing]),"complete bounded original equations");
 ck("scalar.144_G_upper",E.rows[0].cases.every(c=>!c.growing.length||c.fourth<=11),"growing144 fourth<=11");
 ck("scalar.289_G_upper",E.rows[1].cases.every(c=>!c.growing.length||c.fourth<=13),"growing289 fourth<=13");
 ck("scalar.289_NG_bound",E.rows[1].cases.every(c=>c.nongrowing.every(r=>r.head[3]>11||c.fourth<=9)),"sourcefourth<=11 implies output<=9");
 ck("scalar.terminal_raw",eq(solve([2,8,9,14]),[{mode:"NG",head:[1,4,4,17],low:[0,0,0,1],far:[0,0,1,0]}]),"unique raw terminal source exceeds actual144 bound");
 const R=J(files["remaining_scope.json"]);
 ck("scalar.remaining_scope",eq(solve(R.current_head),R.original_cell_predecessors)&&R.original_cell_predecessors.length===2,"other41798 arm retained");
 ck("no_execution",["native_actions","accepted_dependency_rebuilds","accepted_dependency_replays","object_reads","object_acquisitions","restoration_actions","original_transition_queries"].every(k=>P[k]===0),"source-only work");
 return {status:"AUTHOR_SOURCE_ONLY_CHECKS_PASS_NOT_INDEPENDENT_PEER_OR_NATIVE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,accepted_dependency_replays:0};
};