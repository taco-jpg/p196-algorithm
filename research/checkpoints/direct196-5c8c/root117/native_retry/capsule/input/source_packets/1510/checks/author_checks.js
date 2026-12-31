return function runAuthorChecks(files){
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))(),J=JSON.parse,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+JSON.stringify(detail));}
 const S=files["BOneFiveTenFourthLowerBound.lean"],A=files["BOneFiveTenFourthLowerBound.full2.audit.lean"],P=J(files["dependency_plan.json"]),O=J(files["reference/old124_plan.json"]),C=J(files["public_contract.json"]),U=J(files["utility_attribution.json"]),D=J(files["dedup.json"]);
 ck("hash.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","functional vector");
 ck("hash.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","functional vector");
 for(const[k,body,pin]of[["source",S,P.target.source],["audit",A,P.target.audit],["old124",files["reference/old124_plan.json"],P.original_old124_plan],["historical_scope",files["dedup/historical_small_family.lean"],D.historical_scope.source]]){ck(k+".bytes",utf8(body).length===pin.bytes,pin.bytes);ck(k+".sha256",sha256(body)===pin.sha256,pin.sha256);}
 ck("imports.literal",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),P.target.imports),P.target.imports);
 ck("source.no_admissions",!/\b(sorry|admit|axiom|unsafe|by_contra)\b/.test(S),"no admission/unsafe/unavailable tactic");
 ck("source.private_new_bound",eq([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["growing_one_five_ten_fourth_lower"]),"one new application lemma");
 ck("source.private_name_constructor",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"),"exact accepted physical/private namespace pair");
 const names=[...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),examples=[...A.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)$/gm)];
 ck("public.count",names.length===2&&examples.length===2&&C.theorems.length===2,"full2/no predicates");ck("public.order",eq(names,C.theorems.map(x=>x.local_name)),names);
 for(let i=0;i<C.theorems.length;i++){const x=C.theorems[i],begin=S.indexOf("theorem "+x.local_name),end=S.indexOf(" := by",begin);
  ck(x.local_name+".source_full_type",S.slice(begin,end)==="theorem "+x.local_name+x.raw_type,x.raw_type);
  ck(x.local_name+".audit_full_type",examples[i][1]===x.raw_type,x.raw_type);
  ck(x.local_name+".audit_application",examples[i][2]==="_root_."+x.name+" "+x.callers.join(" "),x.callers);
  ck(x.local_name+".prints",S.includes("#print axioms "+x.name)&&A.includes("#print axioms "+x.name),x.name);
  ck(x.local_name+".entry_guards",!/\((?:room|width|age|positive|hL|ht)\b/.test(x.raw_type)&&x.raw_type.includes("(can : Canonical (orbit 196 t) d n)"),"actual can and displayed head only");
 }
 ck("audit.import",A.startsWith("import "+P.target.module+"\n"),P.target.module);
 ck("graph.counts",Object.keys(P.providers).length===124&&Object.keys(P.graph).length===125&&P.pending_provider_count===0,"124 accepted plus target, no pending");
 for(const[m,r]of Object.entries(P.providers)){ck(m+".literal",eq(r,O.providers[m]),"whole inherited qualification");ck(m+".imports",eq(P.graph[m],r.imports),"exact graph edge list");}
 const visited=new Set,active=new Set,order=[],terminals=new Set;
 function visit(n){if(!n.startsWith("P196.")){terminals.add(n);return;}if(visited.has(n))return;ck(n+".reachable_acyclic",!!P.graph[n]&&!active.has(n),n);active.add(n);for(const x of P.graph[n])visit(x);active.delete(n);visited.add(n);order.push(n);}
 visit(P.target.module);ck("graph.minimal",visited.size===125&&Object.keys(P.graph).every(x=>visited.has(x)),"all nodes reachable");ck("graph.topological",eq(order,P.topological_order),"exact derived order");ck("graph.terminals",eq([...terminals].sort(),["Lean","Std"]),"established runtime roots");
 const aliases=[...new Set([...S.matchAll(/accepted1510Ten\[(\w+)\]/g)].map(x=>x[1]))].sort();ck("donors.alias_set",eq(aliases,["actual_room_five_of_three","prefix_three_four"]),aliases);
 ck("donors.count",U.donors.length===10&&U.private_alias_count===2&&U.public_declared_donor_count===8,"two direct private/eight named public");
 for(const x of U.donors){const body=files[x.reference_path];ck(x.name+".whole_source",utf8(body).length===x.source.bytes&&sha256(body)===x.source.sha256,x.source);ck(x.name+".provider",eq(P.providers[x.module],x.original_qualified_provider),"whole original qualified record");ck(x.name+".declaration",body.includes(x.declaration_text)&&body.includes(x.raw_header),x.raw_header);ck(x.name+".access",x.kind==="official_private_alias"?x.raw_header.startsWith("private theorem "):x.raw_header.startsWith("theorem "),"correct export visibility");ck(x.name+".no_copy",!S.includes(x.declaration_text.trim())&&x.new_proof_credit===0,"direct reuse only");}
 ck("proof.room5",S.includes("actual_room_five_of_three] t n 1 5 10 d can head"),"both necessary reflection inequalities");
 ck("proof.one_same_predecessor",(S.match(/actual_head_one_growing_predecessor t n d positive/g)||[]).length===1,"same canonical r/R/full map");
 ck("proof.own_width",S.includes("have width : R+1=n")&&S.includes("growing_four_frame 1 5 10 (columnSum d n 3)"),"derived source room4");
 ck("proof.balances",S.includes("growing_source_balance 1 4 1 a z w")&&S.includes("growing_source_balance 4 6 z b w f"),"two accepted source balances");
 ck("proof.reverse_retained",S.includes("ha hz hw hy1 hv1 hy2")&&S.includes("hz hb hw hf hy2 hv2 hy3"),"reverse ports used in both balances");
 ck("proof.lower",S.includes("growing_output_bounds 6 w v c f hw hf hy3 hv3).1"),"accepted6<=v+1");
 ck("proof.terminal",S.includes("actual_one_five_ten_fourth_ge_five t n d can head3")&&S.includes("columnSum d n 3=4"),"contradiction with the actual same fourth");
 ck("dedup.distinct_scope",D.historical_scope.raw_type.includes("[1,5,10+b,2+2*b]")&&!P.target.imports.includes(D.historical_scope.module),"old b0=15102/b1=15114 scope, not assumed as new supplier");
 const solve=(new Function(files["checks/original_cells.js"]))(),E=J(files["scalar_evidence.json"]);
 for(const x of E.rows)ck("scalar.fourth"+x.fourth,eq(solve([1,5,10,x.fourth]),x.rows),"bounded original carry equations");
 ck("scalar.lower",E.rows.every(x=>x.fourth>=5||x.rows.length===0),"all four small values and zero absent locally");
 ck("scalar.terminal",E.terminal.length===0&&eq(solve([1,5,10,4]),E.terminal),"no original-cell predecessor");
 ck("scalar.other_arm_retained",eq(solve([2,11,0,9]),E.retained_parent.rows)&&E.retained_parent.rows.length===2,"both original parent arms preserved in evidence; only15104 excluded");
 ck("no_execution",["native_actions","accepted_dependency_rebuilds","accepted_dependency_replays","object_reads","object_acquisitions","restoration_actions","original_transition_queries"].every(k=>P[k]===0),"source-only author work");
 return {status:"AUTHOR_SOURCE_ONLY_CHECKS_PASS_NOT_INDEPENDENT_PEER_OR_NATIVE",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,accepted_dependency_replays:0};
};