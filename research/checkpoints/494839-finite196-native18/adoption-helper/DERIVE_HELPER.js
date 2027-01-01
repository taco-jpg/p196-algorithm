function deriveNative18Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE17_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate immutable adopted-Native17 bindings",line,"const __NATIVE18_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE17","NATIVE18");
 edit("Current public entry and labels","Native17","Native18");
 edit("Current output authority keys","native17","native18");
 for(const [a,z]of [["prior143","prior145"],["actual143","actual145"],["baseline143","baseline145"],["first143","first145"],["First143","First145"],["Copy143","Copy145"],["current1053","current1058"],["prior1053","prior1058"],["baseline1053","baseline1058"],["PRIOR1053","PRIOR1058"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b143\b|\b1053\b|\b79250792\b/.test(x))){const next=line.replace(/\b143\b/g,"145").replace(/\b1053\b/g,"1058").replace(/\b79250792\b/g,"79883880");edit("Exact adopted145 numeric row",line,next,true);}
 edit("Immediate retained table source","retained_actual140","retained_actual143");
 edit("Immediate retained adoption source","prior_actual140","prior_actual143");
 edit("Immediate retained manifest table","plan.baseline.actual140","plan.baseline.actual143");
 edit("Immediate retained table label","retained actual140","retained actual143");
 edit("Immediate parent adoption reader","prior Native16 complete adoption","prior Native17 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native16_adoption","plan.baseline.native17_adoption");
 edit("Immediate parent admission label","plan current Native16 admission","plan current Native17 admission");
 edit("Immediate parent held-origin label","prior Native16 retained held admission","prior Native17 retained held admission");
 edit("Immediate parent Native12 label","prior Native16 retained Native12 authority","prior Native17 retained Native12 authority");
 edit("Preserve nested Native16 invocation history","exact(priorAdoption.observer_execution,B.prior_native16_observer_execution,","exact(priorAdoption.prior_native16_observer_execution,B.prior_native16_observer_execution,",true);
 edit("Preserve nested Native16 error-history path","plan.prior_actual_authority.observer_error_history","plan.prior_actual_authority.prior_native16_observer_error_history",true);
 edit("Preserve nested Native16 ratification path","plan.prior_actual_authority.ratification,B.prior_native16_observer_history.ratification","plan.prior_actual_authority.prior_native16_ratification,B.prior_native16_observer_history.ratification",true);

 const anchor='  exact(plan.counts,B.expected_counts,"frozen selected counts");';
 const joins=[
 '  exact(priorAdoption.observer_execution,B.prior_native17_observer_execution,"prior Native17 exact adopted invocation accounting");',
 '  exact([B.prior_native17_observer_execution.actual_observer_invocations,B.prior_native17_observer_execution.complete_results,B.prior_native17_observer_execution.original_job_log_requests],[1,1,1],"prior Native17 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"prior adoption retains exact Native16 host-error history");',
 '  exact(priorAdoption.prior_native16_ratification,B.prior_native16_observer_history.ratification,"prior adoption retains exact Native16 ratification");',
 '  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native17 adoption");',
 '  exact(plan.prior_actual_authority.ratification,B.prior_native17_ratification,"plan immediate Native17 ratification");',
 anchor].join("\n");
 edit("Current prior Native17 authority with Native16 history separate",anchor,joins,true);
 const out='    prior_native16_observer_execution:copy(B.prior_native16_observer_execution),';
 edit("Preserve Native17 execution alongside older Native16 history",out,'    prior_native17_observer_execution:copy(B.prior_native17_observer_execution),\n    prior_native17_ratification:B.prior_native17_ratification,\n'+out,true);
 edit("Bind exact current controls and pending actual-evidence slots","const __NATIVE18_BINDINGS_PLACEHOLDER__=null;","const NATIVE18_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE18_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("derivation reconstruction");
 return {...result,changes};
}