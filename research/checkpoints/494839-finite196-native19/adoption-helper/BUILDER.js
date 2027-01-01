function deriveNative19Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE18_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native18 immutable bindings",line,"const __NATIVE19_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE18","NATIVE19");
 edit("Current entry and labels","Native18","Native19");
 edit("Current output authority keys","native18","native19");
 for(const [a,z]of [["prior145","prior153"],["actual145","actual153"],["baseline145","baseline153"],["first145","first153"],["First145","First153"],["Copy145","Copy153"],["current1058","current1066"],["prior1058","prior1066"],["baseline1058","baseline1066"],["PRIOR1058","PRIOR1066"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b145\b|\b1058\b|\b79883880\b/.test(x))){const next=line.replace(/\b145\b/g,"153").replace(/\b1058\b/g,"1066").replace(/\b79883880\b/g,"82245984");edit("Exact adopted153 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual143","retained_actual145");
 edit("Immediate retained adoption","prior_actual143","prior_actual145");
 edit("Immediate retained manifest table","plan.baseline.actual143","plan.baseline.actual145");
 edit("Immediate retained table label","retained actual143","retained actual145");
 edit("Immediate parent adoption reader","prior Native17 complete adoption","prior Native18 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native17_adoption","plan.baseline.native18_adoption");
 edit("Immediate parent admission label","plan current Native17 admission","plan current Native18 admission");
 edit("Immediate parent held-origin label","prior Native17 retained held admission","prior Native18 retained held admission");
 edit("Immediate parent Native12 label","prior Native17 retained Native12 authority","prior Native18 retained Native12 authority");
 edit("Retain nested Native17 execution","exact(priorAdoption.observer_execution,B.prior_native17_observer_execution,","exact(priorAdoption.prior_native17_observer_execution,B.prior_native17_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native17 adoption","plan immediate Native18 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native17_ratification,"plan immediate Native17 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native18_ratification,"plan immediate Native18 ratification");',true);
 const anchor='  exact(plan.counts,B.expected_counts,"frozen selected counts");';
 const joins=[
 '  exact(priorAdoption.observer_execution,B.prior_native18_observer_execution,"prior Native18 exact adopted invocation accounting");',
 '  exact([B.prior_native18_observer_execution.actual_observer_invocations,B.prior_native18_observer_execution.complete_results,B.prior_native18_observer_execution.original_job_log_requests],[1,1,1],"prior Native18 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native17_ratification,B.prior_native17_ratification,"prior adoption retains exact Native17 ratification");',
 '  exact(plan.prior_actual_authority.prior_native17_ratification,B.prior_native17_ratification,"plan retains Native17 ratification");',
 '  for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native18 explicit empty scope "+k);',
 anchor].join("\n");
 edit("Join actual Native18 authority without empty-array indexing",anchor,joins,true);
 const output='    prior_native17_observer_execution:copy(B.prior_native17_observer_execution),';
 edit("Preserve Native18 history alongside Native17 and Native16",output,'    prior_native18_observer_execution:copy(B.prior_native18_observer_execution),\n    prior_native18_ratification:B.prior_native18_ratification,\n'+output,true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE19_BINDINGS_PLACEHOLDER__=null;","const NATIVE19_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE19_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return {...result,changes};
}