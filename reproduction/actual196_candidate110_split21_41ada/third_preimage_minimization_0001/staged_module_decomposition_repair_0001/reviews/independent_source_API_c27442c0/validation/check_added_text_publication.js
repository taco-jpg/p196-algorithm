function checkThird40AddedTextAndPublication(o){
 const rows=[],canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const check=(name,a,b)=>{const pass=JSON.stringify(canon(a))===JSON.stringify(canon(b));const compact=v=>typeof v==="string"&&v.length>400?o.H.describe(v):v;rows.push({name,pass,actual:compact(a),expected:compact(b)});};
 const N=o.api.canonical_namespace;
 const pre=m=>m.direct_imports.map(x=>"import "+x).join("\n")+"\n\n/-! Staged source decomposition of the exact saved Third certificate.\nThis module is uncompiled. It asserts no runtime or memory improvement. -/\n\nnamespace "+N+"\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n";
 const end="\nend "+N+"\n", audit=m=>m.ordered_audit_constants.map(x=>"#print axioms "+x).join("\n");
 const tables=[
  ["originalTransitions","readOriginalTransitions","Array Nat","#[]",true],
  ["originalTerminalMasks","readOriginalTerminalMasks","Nat","0",false],
  ["stateMap","readStateMap","Nat","0",false],
  ["quotientTransitions","readQuotientTransitions","Array Nat","#[]",true],
  ["quotientTerminalMasks","readQuotientTerminalMasks","Nat","0",false]
 ];
 let matrixEq=0,scalarEq=0;
 for(const m of o.graph.modules){
  let expected;
  if(m.kind==="shared_literal_helpers"){
   expected=pre(m)+"<<state_counts>>namespace StagedData\n\n<<literal_generic>>#print axioms literal_read_eq\n#print axioms literal_read_getD_eq\n\nend StagedData\n"+end;
  }else if(m.kind==="literal_table"){
   const [name,read,type,fallback,matrix]=tables.find(x=>m.reviewed_export_names.includes(N+"."+x[0]));
   let wrapper="def "+read+" (s : Nat) : "+type+" :=\n  "+name+"_tree.read s "+fallback+"\n\n"+
    "theorem "+read+"_eq (s : Nat) :\n    "+read+" s = "+name+".getD s "+fallback+" :=\n  literal_read_eq "+name+"_tree s "+fallback+"\n";
   scalarEq++;
   if(matrix){wrapper+="\ntheorem "+read+"_getD_eq (s a : Nat) :\n    ("+read+" s).getD a 0 = ("+name+".getD s #[]).getD a 0 :=\n  congrArg (fun row : Array Nat => row.getD a 0) ("+read+"_eq s)\n";matrixEq++;}
   expected=pre(m)+"open StagedData\n\n<<table_"+name+">>\nnamespace StagedData\n\n"+wrapper+"\n"+audit(m)+"\n\nend StagedData\n"+end;
  }else if(m.kind==="public_run_semantics"){
   expected=pre(m)+"<<public_semantics>>\n"+audit(m)+"\n"+end;
  }else if(m.kind==="boolean_reflection_core"){
   expected=pre(m)+"open StagedData\n\nnamespace StagedCertificate\n\n<<reflection_core>>\n"+audit(m)+"\n\nend StagedCertificate\n"+end;
  }else if(m.kind==="bounded_certificate_block"){
   const id="block_"+m.module.split(".").at(-1).slice(5);
   expected=pre(m)+"namespace StagedCertificate\n\n<<"+id+">>\n"+audit(m)+"\n\nend StagedCertificate\n"+end;
  }else if(m.kind==="canonical_public_target"){
   expected=pre(m)+"open StagedCertificate\n\n<<canonical_assembly_and_public_proofs>>\n"+end;
  }
  check(m.module+" exhaustive added-text template",o.residuals.find(x=>x.module===m.module)?.residual,expected);
 }
 check("five new read wrapper equations",scalarEq,5);
 check("two new matrix element equations",matrixEq,2);
 check("all seven new read equations",scalarEq+matrixEq,7);
 const allOps=o.inverse.parts.flatMap(p=>p.inverse_literal_operations);
 check("inverse literal operation count",allOps.length,67);
 check("inverse literal substitution count",allOps.reduce((n,x)=>n+x.occurrences,0),68);
 check("exact seven generic visibility edits",o.inverse.parts.find(p=>p.id==="literal_generic").inverse_literal_operations.every(x=>x.after==="private "+x.before&&x.occurrences===1),true);
 const rr=o.inverse.parts.find(p=>p.id==="reflection_core").inverse_literal_operations;
 check("reflection visibility edits count",rr.filter(x=>x.after==="private "+x.before).length,18);
 check("reflection read bridge edits count",rr.filter(x=>x.after!=="private "+x.before).length,11);
 check("all block exports only remove private",o.inverse.parts.filter(p=>p.id.startsWith("block_")).every(p=>p.inverse_literal_operations.length===1&&p.inverse_literal_operations[0].after==="private "+p.inverse_literal_operations[0].before),true);
 const ex=o.execution;
 check("inert execution has no actual candidate/workflow/branch",[ex.actual_candidate,ex.workflow,ex.branch],[null,null,null]);
 check("execution disabled",[ex.execution_authorized,ex.activation_authorized,ex.subject_calls],[false,false,0]);
 check("no automatic retry",ex.automatic_retry,false);
 check("old accepted-source recompiles and finite replays",[ex.old_accepted_source_compilation,ex.old_finite_proof_replay],[0,0]);
 check("new cohort local status remains pending independent acceptance",ex.same_cohort_local_status,"LOCAL_STAGE_VALIDATED_PENDING_INDEPENDENT_ACCEPTANCE");
 check("future exact axiom observations remain absent",[ex.fresh_audit_policy.exact_expected_axiom_sets,ex.fresh_audit_policy.actual_axiom_observations],[null,[]]);
 check("future audit names match graph",ex.fresh_audit_policy.ordered_constants_by_module.map(x=>({module:x.module,constants:x.constants})),o.graph.modules.map(x=>({module:x.module,constants:x.ordered_audit_constants})));
 check("same proposed limits in execution request",ex.per_module_proposed_limits,o.api.proposed_per_module_resources);
 check("public final two theorem names exact",o.graph.modules.at(-1).ordered_audit_constants,o.api.ordered_canonical_endpoints);
 check("old pending objects not reused as accepted",o.graph.all_new_objects,null);
 check("source subject commit",o.commit.sha,o.publication.commit);
 check("source subject root tree",o.commit.tree.sha,o.publication.tree);
 check("source subject sole parent",o.commit.parents.map(x=>x.sha),[o.publication.parent]);
 check("source companion sole parent",o.companion.parents.map(x=>x.sha),[o.publication.commit]);
 check("source companion root tree",o.companion.tree.sha,"c2617394b1086818a0fb42081ec71426e3269040");
 check("author current text comparison count",o.authorChecks.successful_comparisons,184);
 check("author current rows count",o.authorChecks.checks.length,184);
 check("source/readback author scope states", [o.authorReadback.source_executed,o.authorReadback.old_finite_checks_replayed],[false,false]);
 for(const set of [o.subjectReadback,o.companionReadback]){
  check(set.commit+" exact path count",set.path_checks.length,set.paths);
  for(const r of set.path_checks)check(set.commit+" immutable path "+r.path,r.pass,true);
 }
 return{schema:"p196.independent.third40.added_text_and_publication_checks.v1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparison_count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,subject_evaluations:0};
}
