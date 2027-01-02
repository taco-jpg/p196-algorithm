function deriveNative23Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE22_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native22 immutable bindings",line,"const __NATIVE23_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE22","NATIVE23");edit("Current entry and labels","Native22","Native23");edit("Current output authority keys","native22","native23");
 for(const[a,z]of [["prior159","prior162"],["actual159","actual162"],["baseline159","baseline162"],["first159","first162"],["First159","First162"],["Copy159","Copy162"],["current1075","current1078"],["prior1075","prior1078"],["baseline1075","baseline1078"],["PRIOR1075","PRIOR1078"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b159\b|\b1075\b|\b83752408\b/.test(x))){const next=line.replace(/\b159\b/g,"162").replace(/\b1075\b/g,"1078").replace(/\b83752408\b/g,"84308200");edit("Exact adopted162 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual156","retained_actual159");
 edit("Immediate retained adoption","prior_actual156","prior_actual159");
 edit("Immediate retained manifest table","plan.baseline.actual156","plan.baseline.actual159");
 edit("Immediate retained table label","retained actual156","retained actual159");
 edit("Immediate parent adoption reader","prior Native21 complete adoption","prior Native22 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native21_adoption","plan.baseline.native22_adoption");
 edit("Immediate parent admission label","plan current Native21 admission","plan current Native22 admission");
 edit("Immediate parent held-origin label","prior Native21 retained held admission","prior Native22 retained held admission");
 edit("Immediate parent Native12 label","prior Native21 retained Native12 authority","prior Native22 retained Native12 authority");
 edit("Retain nested Native21 execution","exact(priorAdoption.observer_execution,B.prior_native21_observer_execution,","exact(priorAdoption.prior_native21_observer_execution,B.prior_native21_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native21 adoption","plan immediate Native22 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native21_ratification,"plan immediate Native21 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native22_ratification,"plan immediate Native22 ratification");',true);
 const before=[
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[3,4,1,1],"prior Native21 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native21 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["199a964556152aa0952395785abfef12d972d7cd","2d21128926d7e9cce7c44faf6c17b9f8bc449f43","c2d52d804dfb04275751cd47db49d3fdba660985"],"prior admitted CycleSign AllFrames ZeroEntry identities");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"632b057b73ea69c1a96ca35df6de3664f65d1dd3","prior rejected Trace identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected Trace consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"1846e2aa5790f1e9002725ce1625bd09feff71b2","prior uninvoked ActualEntry identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior ActualEntry has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native21 explicit empty scope "+k);'
 ].join("\n");
 const after=[
 '  exact(priorAdoption.observer_execution,B.prior_native22_observer_execution,"prior Native22 exact adopted invocation accounting");',
 '  exact([B.prior_native22_observer_execution.actual_observer_invocations,B.prior_native22_observer_execution.complete_results,B.prior_native22_observer_execution.original_job_log_requests],[1,1,1],"prior Native22 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native21_ratification,B.prior_native21_ratification,"prior adoption retains exact Native21 ratification");',
 '  exact(plan.prior_actual_authority.prior_native21_ratification,B.prior_native21_ratification,"plan retains Native21 ratification");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[3,3,0,0],"prior Native22 exact all-pass partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native22 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["a33c13f3bbfc9e8ad06f463e53ccf95de9cac552","1846e2aa5790f1e9002725ce1625bd09feff71b2","678b1b22b877a5b9346fedf92107d5d09971599d"],"prior admitted Trace ActualEntry SignFlip identities");',
 '  for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native22 explicit empty scope "+k);'
 ].join("\n");
 edit("Exact Native22 three-pass zero-rejection zero-uninvoked authority",before,after,true);
 const output='    prior_native21_observer_execution:copy(B.prior_native21_observer_execution),';
 edit("Preserve Native22 history alongside Native21 and older execution",output,'    prior_native22_observer_execution:copy(B.prior_native22_observer_execution),\n    prior_native22_ratification:B.prior_native22_ratification,\n'+output,true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE23_BINDINGS_PLACEHOLDER__=null;","const NATIVE23_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE23_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return{...result,changes};
}