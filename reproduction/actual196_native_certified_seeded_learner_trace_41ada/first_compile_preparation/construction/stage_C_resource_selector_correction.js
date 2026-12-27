function finishCertifiedStageC(load,store,H){
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{check,put}=U;
 put("history/stage_C_resource_selector_failure.json",{schema:"p196-certified-author-source-comparison-correction-v1",failure:load("CST:stageCFailure"),cause:"The initial textual predicate required the decimal byte literal in every program. The unchanged accepted harness uses the exact expression 8*1024**3. This was an author metadata selector error, not a program or resource change.",passed_comparisons_retained_without_replay:true});
 const wr=load("CST:new:templates/official/run_same_object.py"),co=load("CST:new:templates/run_first_compile.py"),ha=load("CST:new:templates/compile_source/harness/compile_new_module.py"),rr=load("CST:new:templates/restore_inputs.py"),sp=load("CST:pin:source");
 const evidence={wrapper_decimal:wr.includes("8589934592"),coordinator_decimal:co.includes("8589934592"),harness_exact_limit:ha.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"),harness_exact_receipt:ha.includes('"virtual_memory_limit_bytes":8*1024**3'),all_stack_literal:[wr,co,ha].every(x=>x.includes("262144"))};
 check("C corrected exact stage resource representations",Object.values(evidence).every(Boolean),evidence,true);
 check("C complete current source identity in both consumers",wr.includes(sp.sha256)&&co.includes(sp.sha256)&&!wr.includes("6779")&&!co.includes("6779"),sp,null);
 check("C inert entrypoint blocks present",[wr,co,rr].every(x=>x.includes("raise RuntimeError('INERT Certified preparation:")),true,true);
 put("metadata/current_program_derivations.json",{schema:"p196-certified-source-only-program-derivations-v1",source_only:true,subject_invocations:0,derivatives:load("CST:derivations")});
 return {status:"STAGE_C_COMPLETE_SOURCE_ONLY",new_checks:3,total_records:load("CST:newChecks").length,retained_resolved_author_selector_failures:1};
}return finishCertifiedStageC;