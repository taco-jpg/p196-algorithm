function verify(d){
 const G=eval(d.git_source),H=eval(d.hash_source),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ck(name,JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)));
 const {source:s,api:a,dependencies:b,required:r,accepted_map:m,supplier_texts:t,pins}=d;
 eq("source complete identity",G.textPin(s),pins.source);eq("API source",a.source,pins.source);
 eq("two exact imports",s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),a.imports);eq("dependency direct imports",b.direct_imports,a.imports);
 ck("no new axioms or proof placeholders",!/(?:^|\n)\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide|unsafe)\b/.test(s));
 ck("five complete own declarations",a.own_declarations.length===5&&a.own_declarations.filter(x=>x.kind==="def").length===1&&a.own_declarations.filter(x=>x.kind==="theorem").length===4&&a.own_declarations.every(x=>!x.private));
 for(const x of a.own_declarations){ck("full own declaration slice "+x.name,s.slice(x.start,x.end).trimEnd().startsWith(x.full));ck("full own declaration hash "+x.name,G.textPin(x.full).sha256===x.sha256);}
 const names=a.own_declarations.filter(x=>x.kind==="theorem").map(x=>"NeutralNineCap.EightBulkUpperTailSeventhRefinement."+x.name);eq("exact endpoint set",names,a.public_endpoint_names);
 eq("exact four imported axiom selectors",s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),names);
 for(const x of a.own_declarations.filter(x=>x.kind==="theorem"))ck("same complete actual-return hypothesis header "+x.name,x.header.includes(d.common_header));
 ck("all source-only providers explicit",b.pending_source_dependencies.length===3&&b.pending_source_dependencies.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED")&&b.actual_combined_map===null&&b.pending_proofs_represented_as_accepted===false);
 for(const x of b.pending_source_dependencies){eq("full pending supplier identity "+x.module,G.textPin(t[x.module]),x.source);eq("pending actual import list "+x.module,t[x.module].split("\n").filter(y=>y.startsWith("import ")).map(y=>y.slice(7).trim()),x.imports);}
 for(const x of a.supplier_declarations){ck("entire supplier contract slice "+x.name,t[x.module].includes(x.full));ck("supplier full body identity "+x.name,G.textPin(x.full).sha256===x.sha256);ck("only public supplier "+x.name,x.private===false);}
 eq("all accepted prerequisite records preserved",b.accepted_records,r.records);eq("accepted dependency order preserved",b.accepted_order,r.ordered_required_modules);eq("actual accepted input identity",b.accepted_input.identity,r.input);eq("exact required105 locator",b.complete_accepted105,pins.required);
 const pending=new Map(b.pending_source_dependencies.map(x=>[x.module,x])),visited=new Set(),active=new Set();
 function walk(n){if(!n.startsWith("P196."))return;if(visited.has(n))return;ck("new closure acyclic "+n,!active.has(n));if(active.has(n))return;active.add(n);const x=pending.get(n)||m[n];ck("new closure provider present "+n,!!x);for(const i of x?.imports||[])walk(i);active.delete(n);visited.add(n);}
 for(const n of a.imports)walk(n);const accepted=[...visited].filter(n=>!pending.has(n)).sort();eq("new target accepted closure exact105",accepted,Object.keys(r.records).sort());eq("new target pending closure exact3",[...visited].filter(n=>pending.has(n)).sort(),[...pending.keys()].sort());ck("logical108 excludes target",visited.size===108&&!visited.has(a.module)&&b.logical_required_count===108&&b.logical_total_with_target===109);
 const main=a.own_declarations.find(x=>x.name==="returning_phase_nine_ten_seventh_profile").full;
 for(const [name,args] of [
 ["EightBulkUpperTailTenRefinement.returning_phase_nine_ten_sixth_refined","k R hk h hw6 ha hb hc hd hy"],
 ["EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten","k R hk h hw ha hb hc hd hy hq"],
 ["EightBulkUpperSeventhBounds.returning_phase_nine_ten_fourteen_seventh_bounds","k R hk h hw ha hb hc hd hy hq hf"],
 ["EightBulkUpperSeventhBounds.returning_phase_nine_ten_eighteen_seventh_le_eight","k R hk h hw ha hb hc hd hy hq he"]])ck("same actual caller and derived inlet "+name,main.includes(name)&&main.includes(args));
 ck("actual profile parameter order",main.includes("(capCell k R 9 6) (capCell k R 9 7)\n      (sixthLastLowAtNine k R) (sixthLastLowAtTen k R)\n      (fifthLastLowAtEleven k R)\n      (seventhLastLowAtNine k R) (seventhLastLowAtTen k R)"));
 ck("no private aliases or trace construction",!/^macro /m.test(s)&&!/^private (?:def|structure)/m.test(s));
 ck("zero compilation and acceptance claim",a.compiled===false&&a.new_accepted_theorems===0&&a.actual_runtime_input_selected===null&&b.accepted_sources_recompiled===false&&b.accepted_proofs_replayed===false);
 return{schema:"p196.e8.upper-tail-seventh-refinement-source01.author-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,logical_dependency_count:visited.size,accepted_dependency_count:accepted.length,pending_count:pending.size,compiled:false,new_kernel_results:0,finite_enumerations:0};
}
