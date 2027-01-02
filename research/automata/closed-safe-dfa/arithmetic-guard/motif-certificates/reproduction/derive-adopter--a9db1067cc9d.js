function deriveNative20Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE19_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native19 immutable bindings",line,"const __NATIVE20_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE19","NATIVE20");edit("Current entry and labels","Native19","Native20");edit("Current output authority keys","native19","native20");
 for(const[a,z]of [["prior153","prior155"],["actual153","actual155"],["baseline153","baseline155"],["first153","first155"],["First153","First155"],["Copy153","Copy155"],["current1066","current1069"],["prior1066","prior1069"],["baseline1066","baseline1069"],["PRIOR1066","PRIOR1069"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b153\b|\b1066\b|\b82245984\b/.test(x))){const next=line.replace(/\b153\b/g,"155").replace(/\b1066\b/g,"1069").replace(/\b82245984\b/g,"82804432");edit("Exact adopted155 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual145","retained_actual153");
 edit("Immediate retained adoption","prior_actual145","prior_actual153");
 edit("Immediate retained manifest table","plan.baseline.actual145","plan.baseline.actual153");
 edit("Immediate retained table label","retained actual145","retained actual153");
 edit("Immediate parent adoption reader","prior Native18 complete adoption","prior Native19 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native18_adoption","plan.baseline.native19_adoption");
 edit("Immediate parent admission label","plan current Native18 admission","plan current Native19 admission");
 edit("Immediate parent held-origin label","prior Native18 retained held admission","prior Native19 retained held admission");
 edit("Immediate parent Native12 label","prior Native18 retained Native12 authority","prior Native19 retained Native12 authority");
 edit("Retain nested Native18 execution","exact(priorAdoption.observer_execution,B.prior_native18_observer_execution,","exact(priorAdoption.prior_native18_observer_execution,B.prior_native18_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native18 adoption","plan immediate Native19 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native18_ratification,"plan immediate Native18 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native19_ratification,"plan immediate Native19 ratification");',true);
 const oldEmpty='  for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native18 explicit empty scope "+k);';
 const actual19=[
 '  exact(priorAdoption.observer_execution,B.prior_native19_observer_execution,"prior Native19 exact adopted invocation accounting");',
 '  exact([B.prior_native19_observer_execution.actual_observer_invocations,B.prior_native19_observer_execution.complete_results,B.prior_native19_observer_execution.original_job_log_requests],[1,1,1],"prior Native19 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native18_ratification,B.prior_native18_ratification,"prior adoption retains exact Native18 ratification");',
 '  exact(plan.prior_actual_authority.prior_native18_ratification,B.prior_native18_ratification,"plan retains Native18 ratification");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length],[2,3,1],"prior Native19 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native19 complete dispositions");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"6ff2888213081747d3510d49b2939b748714f834","prior rejected Scalar identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected Scalar consumed but not qualified");',
 '  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native19 explicit empty scope "+k);'
 ].join("\n");
 edit("Exact Native19 two-pass one-rejection authority",oldEmpty,actual19,true);
 const output='    prior_native18_observer_execution:copy(B.prior_native18_observer_execution),';
 edit("Preserve Native19 history alongside Native18 Native17 and Native16",output,'    prior_native19_observer_execution:copy(B.prior_native19_observer_execution),\n    prior_native19_ratification:B.prior_native19_ratification,\n'+output,true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE20_BINDINGS_PLACEHOLDER__=null;","const NATIVE20_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE20_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return{...result,changes};
}