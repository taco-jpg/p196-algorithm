function deriveNative26Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE24_ADOPTION_BINDINGS="));if(!line)throw Error("Missing closed Native24 bindings");
 edit("Isolate closed Native24 immutable bindings",line,"const __NATIVE26_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE24","NATIVE26");edit("Current entry and labels","Native24","Native26");edit("Current output authority keys","native24","native26");
 for(const[a,z]of [["prior163","prior164"],["actual163","actual164"],["baseline163","baseline164"],["first163","first164"],["First163","First164"],["Copy163","Copy164"],["current1080","current1084"],["prior1080","prior1084"],["baseline1080","baseline1084"],["PRIOR1080","PRIOR1084"]])edit("Exact retained-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b163\b|\b1080\b|\b84608296\b/.test(x))){const next=line.replace(/\b163\b/g,"164").replace(/\b1080\b/g,"1084").replace(/\b84608296\b/g,"84910496");edit("Exact adopted164 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual162","retained_actual163");
 edit("Immediate retained adoption","prior_actual162","prior_actual163");
 edit("Immediate retained manifest table","plan.baseline.actual162","plan.baseline.actual163");
 edit("Immediate retained table label","retained actual162","retained actual163");
 edit("Actual parent adoption reader","prior Native23 complete adoption","prior Native24 complete adoption");
 edit("Actual parent manifest authority","plan.baseline.native23_adoption","plan.baseline.native24_adoption");
 edit("Actual parent admission label","plan current Native23 admission","plan current Native24 admission");
 edit("Actual parent held-origin label","prior Native23 retained held admission","prior Native24 retained held admission");
 edit("Actual parent Native12 label","prior Native23 retained Native12 authority","prior Native24 retained Native12 authority");
 edit("Retain nested Native23 execution","exact(priorAdoption.observer_execution,B.prior_native23_observer_execution,","exact(priorAdoption.prior_native23_observer_execution,B.prior_native23_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native23 adoption","plan immediate Native24 adoption",true);
 edit("Immediate adopted ratification",'exact(plan.prior_actual_authority.ratification,B.prior_native23_ratification,"plan immediate Native23 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native24_ratification,"plan immediate Native24 ratification");',true);
 const before=[
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native23 exact mixed partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native23 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["4f0cafe32f7def1630d78e89a76d91d9431aa563"],"prior admitted Row25 identity");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305","prior rejected TwoCell identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected TwoCell consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac","prior uninvoked Primitive identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior Primitive has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native23 explicit empty scope "+k);'
 ].join("\n");
 const after=[
 '  exact(priorAdoption.observer_execution,B.prior_native24_observer_execution,"prior Native24 actual observer accounting");',
 '  exact([B.prior_native24_observer_execution.actual_observer_invocations,B.prior_native24_observer_execution.complete_results,B.prior_native24_observer_execution.original_job_log_requests],[1,1,1],"prior Native24 observer1 complete1 log1");',
 '  exact(priorAdoption.prior_native23_ratification,B.prior_native23_ratification,"prior adoption retains Native23 ratification");',
 '  exact(plan.prior_actual_authority.prior_native23_ratification,B.prior_native23_ratification,"plan retains Native23 ratification");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,4,3,0],"prior Native24 exact mixed partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED"],"prior Native24 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2"],"prior admitted corrected TwoCell identity");',
 '  exact(priorAdoption.rejected_sources.map(r=>r.source.git_blob),["7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"],"prior three rejected original identities");',
 '  exact(priorAdoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false],[true,false]],"prior source rejects consumed without admission");',
 '  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native24 explicit empty scope "+k);',
 '  const priorRatification=read(D.prior_ratification,"prior Native24 actual ratification",B.prior_native24_ratification);',
 '  exact([priorRatification.providers,priorRatification.current,priorRatification.adoption],[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual164/current1084 unchanged authority");',
 '  exact(plan.prior_actual_authority.native24_data_adopter_history,B.prior_native24_data_adopter_history,"plan retains exact Native24 reset recovery");',
 '  exact(plan.prior_actual_authority.native24_publication_history,B.prior_native24_publication_history,"prior Native24 publication origin preserved");',
 '  exact(priorRatification.execution,B.prior_native24_data_adopter_history.execution,"complete actual Native24 execution schema");',
 '  exact([priorRatification.execution.actual_adopter_invocations,priorRatification.execution.complete_adopter_results,priorRatification.execution.distinct_adopter_results],[2,2,1],"Native24 data evaluations2 completions2 one distinct result");',
 '  exact([priorRatification.adopter_actual_receipt,priorRatification.adopter_host_reset_history],[B.prior_native24_data_adopter_history.receipt,B.prior_native24_data_adopter_history.resolved_history],"exact resolved recovery custody");',
 '  const recoveryHistory=read(D.prior_data_adopter_history,"resolved Native24 data-only recovery history",B.prior_native24_data_adopter_history.resolved_history);',
 '  exact([recoveryHistory.total_data_builder_evaluations,recoveryHistory.completed_data_builder_evaluations,recoveryHistory.distinct_immutable_results,recoveryHistory.prior_result_whole_blob_present_before_recovery_write],[2,2,1,true],"truthful recovered original completed result");',
 '  exact(recoveryHistory.initial_history,B.prior_native24_data_adopter_history.initial_uncertainty,"retained initial uncertainty record");',
 '  const zero25=read(D.prior_zero_entry_closure,"Root Native25 zero-source-entry closure",B.prior_native25_zero_entry_history.closure);',
 '  exact(plan.prior_actual_authority.native25_zero_entry_history,B.prior_native25_zero_entry_history,"separate Native25 zero-entry plan history");',
 '  exact([zero25.schema,zero25.status,zero25.findings],["P196_NATIVE25_ROOT_ZERO_ENTRY_CLOSURE_V1","ROOT_CLOSED_ORIGINAL_TRANSPORT_FAILURE_ZERO_SOURCE_ENTRY",[]],"closed Native25 transport failure only");',
 '  exact(zero25.counts,B.prior_native25_zero_entry_history.counts,"Native25 exact zero-entry counts");',
 '  exact([zero25.counts.selected_sources,zero25.counts.consumed_sources,zero25.counts.source_compiler_invocations,zero25.counts.imported_type_compiler_invocations,zero25.counts.admitted_sources,zero25.counts.rejected_sources,zero25.counts.explicit_uninvoked_sources],[5,0,0,0,0,0,5],"no Native25 compilation consumption or admission");',
 '  exact(zero25.execution,B.prior_native25_zero_entry_history.execution,"separate Native25 execution accounting");',
 '  exact(zero25.execution.actual_adopter_invocations,0,"no Native25 data-adopter mutation");',
 '  exact(zero25.unchanged_authority,{providers:B.prior_providers,current:B.prior_consumption,adoption:B.prior_adoption,ratification:B.prior_native24_ratification},"Native25 preserved actual Native24 authority");',
 '  exact(zero25.source_dispositions,plan.targets.map(t=>({index:t.index,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",consumed:false})),"same five still-unconsumed identities after Native25");'
 ].join("\n");
 edit("Actual Native24 mixed authority and separate Native25 zero-entry history",before,after,true);
 const output='    prior_native23_observer_execution:copy(B.prior_native23_observer_execution),';
 edit("Preserve Native24 data recovery and separate Native25 no-entry history",output,[
 '    prior_native24_observer_execution:copy(B.prior_native24_observer_execution),',
 '    prior_native24_ratification:B.prior_native24_ratification,',
 '    prior_native24_data_adopter_history:copy(B.prior_native24_data_adopter_history),',
 '    prior_native24_publication_history:copy(B.prior_native24_publication_history),',
 '    prior_native25_zero_entry_history:copy(B.prior_native25_zero_entry_history),',
 output].join("\n"),true);
 edit("Exact current controls and pending actual evidence bindings","const __NATIVE26_BINDINGS_PLACEHOLDER__=null;","const NATIVE26_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE26_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("Complete exact reconstruction");
 return{...result,changes};
}