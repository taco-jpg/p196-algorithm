function(I){
 const {H,declarations,binders,oldSource,newSource,thinSource,coreAudit,thinAudit,oldAPI,newAPI,delta,oldPeerText,oldPeerReturnedText,authorReturned,originalFailure}=I;
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a?.bytes===b?.bytes&&a?.git_blob===b?.git_blob&&a?.sha256===b?.sha256;
 check("whole_old_source",pin(H(oldSource),delta.old_source));
 check("whole_new_source",pin(H(newSource),delta.new_source));
 check("one_exact_repair_frame",oldSource.split(delta.frame.old).length===2);
 check("exact_original_plus_93_bytes",oldSource.replace(delta.frame.old,delta.frame.revised)===newSource&&H(newSource).bytes-H(oldSource).bytes===93);
 check("original_outer_cut_in_retained_history",oldSource.includes("(history : OverflowTail [4,3,w] s 9 0 1)")&&oldSource.includes("⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons history"));
 check("derived_actual_outer_bit",newSource.includes("  have zOne : z=1 := by\n    simp only [SevenColumn.carry] at hy\n    omega\n  rw [zOne] at hy2\n"));
 check("unchanged_original_output_bound_call",oldSource.includes("growing_output_bounds 5 1 3 b v\n    (by decide) hvbit hy2 hv2")&&newSource.includes("growing_output_bounds 5 1 3 b v\n    (by decide) hvbit hy2 hv2"));
 const before=declarations(oldSource),after=declarations(newSource),thin=declarations(thinSource);
 for(const d of before){
   const n=after.find(x=>x.name===d.name&&x.kind===d.kind);
   check("unchanged_header:"+d.name,n?.raw_type===d.raw_type&&n?.visibility===d.visibility);
   if(d.name!=="ten_four_three_growing_tail_impossible")check("unchanged_proof:"+d.name,n?.body===d.body);
 }
 check("same_declaration_set",same(before.map(d=>[d.name,d.kind,d.visibility]),after.map(d=>[d.name,d.kind,d.visibility])));
 check("literal_imports",same([...oldSource.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),[...newSource.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1])));
 check("no_new_placeholder",!/\b(sorry|admit|native_decide|axiom)\b/.test(newSource.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 for(let i=0;i<2;i++){
   const o=oldAPI.targets[i],n=newAPI.targets[i],S=i?thinSource:newSource,A=i?thinAudit:coreAudit,D=i?thin:after;
   check("target_identity:"+o.module,o.module===n.module);
   check("literal_target_source:"+o.module,pin(H(S),n.source));
   check("literal_unchanged_audit:"+o.module,pin(H(A),o.audit)&&pin(o.audit,n.audit));
   check("same_imports:"+o.module,same(o.imports,n.imports));
   check("same_predicates:"+o.module,same(o.definitions,n.definitions));
   check("same_public_interfaces:"+o.module,same(o.public_theorems,n.public_theorems));
   for(const e of n.public_theorems){
     const d=D.find(x=>x.name===e.name.split(".").pop());
     check("literal_type:"+e.name,d?.raw_type===e.raw_type);
     check("literal_body:"+e.name,d?.body===e.proof);
     check("ordered_callers:"+e.name,same(binders(e.raw_type).arguments,e.ordered_callers));
     check("full_imported_type_audit:"+e.name,A.includes("example"+e.raw_type+" :="));
     check("fully_qualified_axiom_query:"+e.name,A.includes("#print axioms "+e.name));
   }
 }
 check("unchanged_thin_source",pin(H(thinSource),oldAPI.targets[1].source));
 check("unchanged_original_contracts",same(oldAPI.complete_used_contracts,newAPI.complete_used_contracts));
 check("unchanged_inherited_definitions",same(oldAPI.complete_inherited_definitions,newAPI.complete_inherited_definitions));
 check("whole_prior_review_source_binding",oldPeerText.includes(delta.old_source.git_blob)&&oldPeerText.includes(oldAPI.targets[1].source.git_blob));
 check("whole_prior_returned_binding",oldPeerReturnedText.includes(H(oldPeerText).git_blob));
 check("author_fresh_scope",authorReturned.fresh.passed===89&&authorReturned.fresh.failed===0);
 check("author_returned_scope",authorReturned.literal_returned.passed===89&&authorReturned.literal_returned.failed===0&&authorReturned.literal_returned.identical_to_fresh===true);
 check("author_source_not_accepted",pin(authorReturned.source,H(newSource))&&authorReturned.accepted_object===null);
 const r=originalFailure.results[0];
 check("original_failure_exact_source",pin(r.source,H(oldSource))&&r.accepted===false&&r.status==="FAILED");
 check("original_failure_exact_audit",pin(r.audit,H(coreAudit)));
 check("original_failure_compile_only",r.stages.length===1&&r.stages[0].kind==="compile"&&r.stages[0].returncode===1);
 check("second_target_not_run",originalFailure.results.length===1);
 const diag=originalFailure.files.find(f=>f.path==="targets/TenFourThreeFiveBitExclusion/compile.stdout.log")?.content;
 check("literal_measured_carry_mismatch",diag?.includes("SevenColumn.carry 14 v = z")&&diag?.includes("SevenColumn.carry (5 + 9 * 1) v = 1"));
 check("original_failed_axioms_retained",diag?.includes("sorryAx")&&r.stages[0].only_permitted_axioms===false);
 return{passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,items:rows};
}
