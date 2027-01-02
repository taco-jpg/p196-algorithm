function deriveNative22Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE21_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native21 immutable bindings",line,"const __NATIVE22_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE21","NATIVE22");edit("Current entry and labels","Native21","Native22");edit("Current output authority keys","native21","native22");
 for(const[a,z]of [["prior156","prior159"],["actual156","actual159"],["baseline156","baseline159"],["first156","first159"],["First156","First159"],["Copy156","Copy159"],["current1071","current1075"],["prior1071","prior1075"],["baseline1071","baseline1075"],["PRIOR1071","PRIOR1075"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b156\b|\b1071\b|\b82999824\b/.test(x))){const next=line.replace(/\b156\b/g,"159").replace(/\b1071\b/g,"1075").replace(/\b82999824\b/g,"83752408");edit("Exact adopted159 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual155","retained_actual156");
 edit("Immediate retained adoption","prior_actual155","prior_actual156");
 edit("Immediate retained manifest table","plan.baseline.actual155","plan.baseline.actual156");
 edit("Immediate retained table label","retained actual155","retained actual156");
 edit("Immediate parent adoption reader","prior Native20 complete adoption","prior Native21 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native20_adoption","plan.baseline.native21_adoption");
 edit("Immediate parent admission label","plan current Native20 admission","plan current Native21 admission");
 edit("Immediate parent held-origin label","prior Native20 retained held admission","prior Native21 retained held admission");
 edit("Immediate parent Native12 label","prior Native20 retained Native12 authority","prior Native21 retained Native12 authority");
 edit("Retain nested Native20 execution","exact(priorAdoption.observer_execution,B.prior_native20_observer_execution,","exact(priorAdoption.prior_native20_observer_execution,B.prior_native20_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native20 adoption","plan immediate Native21 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native20_ratification,"plan immediate Native20 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native21_ratification,"plan immediate Native21 ratification");',true);
 const before=[
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native20 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"],"prior Native20 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions[0].source.git_blob,"6ce5a9e58079675f8c4295de0aa7123c8ea02588","prior admitted Scalar identity");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c","prior rejected AllFrames identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected AllFrames consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"c2d52d804dfb04275751cd47db49d3fdba660985","prior uninvoked consumer identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior consumer has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native20 explicit empty scope "+k);'
 ].join("\n");
 const after=[
 '  exact(priorAdoption.observer_execution,B.prior_native21_observer_execution,"prior Native21 exact adopted invocation accounting");',
 '  exact([B.prior_native21_observer_execution.actual_observer_invocations,B.prior_native21_observer_execution.complete_results,B.prior_native21_observer_execution.original_job_log_requests],[1,1,1],"prior Native21 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native20_ratification,B.prior_native20_ratification,"prior adoption retains exact Native20 ratification");',
 '  exact(plan.prior_actual_authority.prior_native20_ratification,B.prior_native20_ratification,"plan retains Native20 ratification");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[3,4,1,1],"prior Native21 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native21 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["199a964556152aa0952395785abfef12d972d7cd","2d21128926d7e9cce7c44faf6c17b9f8bc449f43","c2d52d804dfb04275751cd47db49d3fdba660985"],"prior admitted CycleSign AllFrames ZeroEntry identities");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"632b057b73ea69c1a96ca35df6de3664f65d1dd3","prior rejected Trace identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected Trace consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"1846e2aa5790f1e9002725ce1625bd09feff71b2","prior uninvoked ActualEntry identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior ActualEntry has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native21 explicit empty scope "+k);'
 ].join("\n");
 edit("Exact Native21 three-pass one-rejection one-uninvoked authority",before,after,true);
 const output='    prior_native20_observer_execution:copy(B.prior_native20_observer_execution),';
 edit("Preserve Native21 history alongside Native20 and older execution",output,'    prior_native21_observer_execution:copy(B.prior_native21_observer_execution),\n    prior_native21_ratification:B.prior_native21_ratification,\n'+output,true);
 edit("Exact actual Root custody physical-checkpoint field","custody.physical_commit","custody.physical_checkpoint",true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE22_BINDINGS_PLACEHOLDER__=null;","const NATIVE22_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE22_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return{...result,changes};
}