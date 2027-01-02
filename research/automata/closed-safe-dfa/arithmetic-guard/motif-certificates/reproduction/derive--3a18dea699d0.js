function deriveNative24Adopter(oldSource,b,H,D){
 const changes=[];let text=oldSource;
 function edit(label,before,after,once=false){const count=text.split(before).length-1;if(!count||(once&&count!==1))throw Error(label+": occurrence count "+count);changes.push({label,before,after,once});text=text.split(before).join(after);}
 const line=text.split("\n").find(x=>x.startsWith("const NATIVE23_ADOPTION_BINDINGS="));if(!line)throw Error("missing inherited bindings");
 edit("Isolate adopted Native23 immutable bindings",line,"const __NATIVE24_BINDINGS_PLACEHOLDER__=null;",true);
 edit("Current schema identifiers","NATIVE23","NATIVE24");edit("Current entry and labels","Native23","Native24");edit("Current output authority keys","native23","native24");
 for(const[a,z]of [["prior162","prior163"],["actual162","actual163"],["baseline162","baseline163"],["first162","first163"],["First162","First163"],["Copy162","Copy163"],["current1078","current1080"],["prior1078","prior1080"],["baseline1078","baseline1080"],["PRIOR1078","PRIOR1080"]])edit("Exact prior-scope label "+a,a,z);
 for(const line of text.split("\n").filter(x=>/\b162\b|\b1078\b|\b84308200\b/.test(x))){const next=line.replace(/\b162\b/g,"163").replace(/\b1078\b/g,"1080").replace(/\b84308200\b/g,"84608296");edit("Exact adopted163 numeric row",line,next,true);}
 edit("Immediate retained table","retained_actual159","retained_actual162");
 edit("Immediate retained adoption","prior_actual159","prior_actual162");
 edit("Immediate retained manifest table","plan.baseline.actual159","plan.baseline.actual162");
 edit("Immediate retained table label","retained actual159","retained actual162");
 edit("Immediate parent adoption reader","prior Native22 complete adoption","prior Native23 complete adoption");
 edit("Immediate parent manifest authority","plan.baseline.native22_adoption","plan.baseline.native23_adoption");
 edit("Immediate parent admission label","plan current Native22 admission","plan current Native23 admission");
 edit("Immediate parent held-origin label","prior Native22 retained held admission","prior Native23 retained held admission");
 edit("Immediate parent Native12 label","prior Native22 retained Native12 authority","prior Native23 retained Native12 authority");
 edit("Retain nested Native22 execution","exact(priorAdoption.observer_execution,B.prior_native22_observer_execution,","exact(priorAdoption.prior_native22_observer_execution,B.prior_native22_observer_execution,",true);
 edit("Immediate adopted authority label","plan immediate Native22 adoption","plan immediate Native23 adoption",true);
 edit("Immediate ratification selection",'exact(plan.prior_actual_authority.ratification,B.prior_native22_ratification,"plan immediate Native22 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native23_ratification,"plan immediate Native23 ratification");',true);
 const before=[
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[3,3,0,0],"prior Native22 exact all-pass partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native22 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["a33c13f3bbfc9e8ad06f463e53ccf95de9cac552","1846e2aa5790f1e9002725ce1625bd09feff71b2","678b1b22b877a5b9346fedf92107d5d09971599d"],"prior admitted Trace ActualEntry SignFlip identities");',
 '  for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native22 explicit empty scope "+k);'
 ].join("\n");
 const after=[
 '  exact(priorAdoption.observer_execution,B.prior_native23_observer_execution,"prior Native23 exact adopted invocation accounting");',
 '  exact([B.prior_native23_observer_execution.actual_observer_invocations,B.prior_native23_observer_execution.complete_results,B.prior_native23_observer_execution.original_job_log_requests],[1,1,1],"prior Native23 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native22_ratification,B.prior_native22_ratification,"prior adoption retains exact Native22 ratification");',
 '  exact(plan.prior_actual_authority.prior_native22_ratification,B.prior_native22_ratification,"plan retains Native22 ratification");',
 '  exact(plan.prior_actual_authority.native23_publication_history,B.prior_native23_publication_history,"exact prior Native23 publication history");',
 '  exact([B.prior_native23_publication_history.publisher_invocations,B.prior_native23_publication_history.actual_native_activations],[2,1],"prior publisher2 produced one actual native activation");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native23 exact mixed partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native23 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["4f0cafe32f7def1630d78e89a76d91d9431aa563"],"prior admitted Row25 identity");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305","prior rejected TwoCell identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected TwoCell consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac","prior uninvoked Primitive identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior Primitive has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native23 explicit empty scope "+k);'
 ].join("\n");
 edit("Exact Native23 one-pass one-rejected one-uninvoked authority",before,after,true);
 const output='    prior_native22_observer_execution:copy(B.prior_native22_observer_execution),';
 edit("Preserve Native23 mixed history alongside Native22 and older execution",output,'    prior_native23_observer_execution:copy(B.prior_native23_observer_execution),\n    prior_native23_ratification:B.prior_native23_ratification,\n    prior_native23_publication_history:copy(B.prior_native23_publication_history),\n'+output,true);
 edit("Exact actual Native24 readback schema and status",'["P196_NATIVE24_CURRENT_MEMBER_READBACK_V1","ALL_WHOLE_ORIGINAL_CURRENT_MEMBERS_MATCH",refs.inventory]','["P196_FINITE196_NATIVE24_FULL_MEMBER_READBACK_V1","ALL_CURRENT_MEMBER_BYTES_MATCH",refs.inventory]',true);
 edit("Exact actual per-member whole-read marker",'exact(row.status,"WHOLE_CURRENT_BYTES_MATCH","Root complete actual-byte match "+row.path);','exact(row.whole_read,true,"Root complete actual-byte match "+row.path);',true);
 edit("Exact controls and pending actual-evidence bindings","const __NATIVE24_BINDINGS_PLACEHOLDER__=null;","const NATIVE24_ADOPTION_BINDINGS="+JSON.stringify(b)+";",true);
 const result=D.exactTextDerivative(oldSource,changes,"P196_FINITE196_NATIVE24_ADOPTION_WHOLE_INVERSE_V1",H);
 if(result.source!==text)throw Error("whole exact reconstruction");
 return{...result,changes};
}