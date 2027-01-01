function deriveNative21Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE20_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native20 immutable bindings",line,"const __NATIVE21_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE20","NATIVE21");edit("Current entry and labels","Native20","Native21");edit("Current output authority keys","native20","native21");
 for(const[a,z]of [["prior155","prior156"],["actual155","actual156"],["baseline155","baseline156"],["first155","first156"],["First155","First156"],["Copy155","Copy156"],["current1069","current1071"],["prior1069","prior1071"],["baseline1069","baseline1071"],["PRIOR1069","PRIOR1071"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b155\b|\b1069\b|\b82804432\b/.test(x))){const next=line.replace(/\b155\b/g,"156").replace(/\b1069\b/g,"1071").replace(/\b82804432\b/g,"82999824");edit("Exact adopted156 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual153","retained_actual155");
 edit("Immediate retained adoption","prior_actual153","prior_actual155");
 edit("Immediate retained manifest table","plan.baseline.actual153","plan.baseline.actual155");
 edit("Immediate retained table label","retained actual153","retained actual155");
 edit("Immediate parent adoption reader","prior Native19 complete adoption","prior Native20 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native19_adoption","plan.baseline.native20_adoption");
 edit("Immediate parent admission label","plan current Native19 admission","plan current Native20 admission");
 edit("Immediate parent held-origin label","prior Native19 retained held admission","prior Native20 retained held admission");
 edit("Immediate parent Native12 label","prior Native19 retained Native12 authority","prior Native20 retained Native12 authority");
 edit("Retain nested Native19 execution","exact(priorAdoption.observer_execution,B.prior_native19_observer_execution,","exact(priorAdoption.prior_native19_observer_execution,B.prior_native19_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native19 adoption","plan immediate Native20 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native19_ratification,"plan immediate Native19 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native20_ratification,"plan immediate Native20 ratification");',true);
 const before=[
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length],[2,3,1],"prior Native19 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native19 complete dispositions");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"6ff2888213081747d3510d49b2939b748714f834","prior rejected Scalar identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected Scalar consumed but not qualified");',
 '  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native19 explicit empty scope "+k);'
 ].join("\n");
 const after=[
 '  exact(priorAdoption.observer_execution,B.prior_native20_observer_execution,"prior Native20 exact adopted invocation accounting");',
 '  exact([B.prior_native20_observer_execution.actual_observer_invocations,B.prior_native20_observer_execution.complete_results,B.prior_native20_observer_execution.original_job_log_requests],[1,1,1],"prior Native20 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native19_ratification,B.prior_native19_ratification,"prior adoption retains exact Native19 ratification");',
 '  exact(plan.prior_actual_authority.prior_native19_ratification,B.prior_native19_ratification,"plan retains Native19 ratification");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native20 exact partial-success partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"],"prior Native20 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions[0].source.git_blob,"6ce5a9e58079675f8c4295de0aa7123c8ea02588","prior admitted Scalar identity");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c","prior rejected AllFrames identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected AllFrames consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"c2d52d804dfb04275751cd47db49d3fdba660985","prior uninvoked consumer identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior consumer has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native20 explicit empty scope "+k);'
 ].join("\n");
 edit("Exact Native20 one-pass one-rejection one-uninvoked authority",before,after,true);
 const output='    prior_native19_observer_execution:copy(B.prior_native19_observer_execution),';
 edit("Preserve Native20 history alongside Native19 Native18 Native17 and Native16",output,'    prior_native20_observer_execution:copy(B.prior_native20_observer_execution),\n    prior_native20_ratification:B.prior_native20_ratification,\n'+output,true);
 edit("Exact actual Root member-readback schema","P196_FINITE196_NATIVE21_FULL_CURRENT_MEMBER_READBACK_V1","P196_NATIVE21_CURRENT_MEMBER_READBACK_V1",true);
 edit("Exact actual Root member-readback success status","ALL_CURRENT_MEMBER_BYTES_HASH_MATCH","ALL_WHOLE_ORIGINAL_CURRENT_MEMBERS_MATCH",true);
 edit("Exact actual Root member-readback trailing-slash prefix",'plan.checkpoint_root+"/original/raw"','plan.checkpoint_root+"/original/raw/"',true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE21_BINDINGS_PLACEHOLDER__=null;","const NATIVE21_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE21_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return{...result,changes};
}