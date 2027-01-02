function deriveNative29Adopter(previous,bindings){
  const marker="const NATIVE28_ADOPTION_BINDINGS=",fnMarker="\nfunction buildFinite196Native28Adoption";
  const p=previous.indexOf(marker),q=previous.indexOf(fnMarker);
  if(p<0||q<p)throw Error("exact closed Native28 source layout");
  const edits=[];
  let s=previous.slice(q+1);
  const once=(before,after,label)=>{
    if(s.split(before).length!==2)throw Error("nonunique derivation region: "+label);
    s=s.replace(before,after);edits.push({label,before,after,occurrences:1});
  };
  const all=(before,after,label)=>{
    const n=s.split(before).length-1;if(n===0)throw Error("absent derivation token: "+label);
    s=s.split(before).join(after);edits.push({label,before,after,occurrences:n});
  };
  const hstart=s.indexOf("  exact(priorAdoption.observer_execution,B.prior_native27_observer_execution");
  const hend=s.indexOf("  const historical24Adoption=",hstart);
  if(hstart<0||hend<hstart)throw Error("closed Native27 historical region");
  const h27=s.slice(hstart,hend);
  let historical27="  const historical27Adoption=read(D.historical_native27_adoption,\"historical Native27 complete adoption\",B.historical_native27_adoption);\n"+h27;
  historical27=historical27.replaceAll("priorAdoption","historical27Adoption")
    .replaceAll("priorRatification","historical27Ratification").replaceAll("priorDataReceipt","historical27DataReceipt")
    .replaceAll("D.prior_ratification","D.historical_native27_ratification")
    .replaceAll("D.prior_data_adopter_receipt","D.historical_native27_data_adopter_receipt")
    .replaceAll("B.prior_adoption","B.historical_native27_adoption")
    .replaceAll("B.prior_providers","plan.baseline.actual171")
    .replaceAll("B.prior_consumption","plan.baseline.current1093")
    .replace("actual171/current1093 immediate authority","actual171/current1093 historical authority");
  once(h27,"  /* NATIVE29_HISTORICAL27_AND_CURRENT28 */\n","retain full Native27 gates under historical selectors");
  for(const [a,b,l]of[["Native28","Native29","current mixed-case namespace"],["NATIVE28","NATIVE29","current uppercase namespace"],["native28","native29","current lowercase namespace"]])all(a,b,l);
  once('read(D.prior_adoption,"prior Native27 complete adoption",B.prior_adoption)','read(D.prior_adoption,"prior Native28 complete adoption",B.prior_adoption)',"immediate Native28 adoption");
  once('exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native27 adoption");','exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native28 adoption");',"current plan adoption identity");
  once('exact(plan.prior_actual_authority.ratification,B.prior_native27_ratification,"plan immediate Native27 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native28_ratification,"plan immediate Native28 ratification");',"current plan ratification identity");
  once('exact(plan.baseline.native27_adoption,B.prior_adoption,"plan current Native27 admission");','exact(plan.baseline.native28_adoption,B.prior_adoption,"plan current Native28 admission");',"current baseline adoption selector");
  once('exact(prior.retained_actual168,plan.baseline.actual168,"literal retained actual168 authority");','exact(prior.retained_actual171,plan.baseline.actual171,"literal retained actual171 authority");',"current retained predecessor");
  once('exact(priorAdoption.prior_actual168,prior.retained_actual168,"prior adoption retained actual168");','exact(priorAdoption.prior_actual171,prior.retained_actual171,"prior adoption retained actual171");',"current adoption retained predecessor");
  const protectedLines=[
    'exact(prior.retained_actual171,plan.baseline.actual171,"literal retained actual171 authority");',
    'exact(priorAdoption.prior_actual171,prior.retained_actual171,"prior adoption retained actual171");'
  ];
  protectedLines.forEach((v,i)=>once(v,`/* NATIVE29_RETAINED_BASELINE_${i} */`,"protect historical prior171 "+i));
  for(const [a,b]of[["actual171","actual173"],["current1093","current1099"],["prior171","prior173"],["first171","first173"],["First171","First173"],["Copy171","Copy173"],["baseline171","baseline173"],["baseline1093","baseline1099"],["PRIOR1093","PRIOR1099"]])if(s.includes(a))all(a,b,"current baseline spelling "+a);
  for(const [a,b]of[["171","173"],["1093","1099"],["88723552","90506944"]]){
    const re=new RegExp("\\b"+a+"\\b","g"),n=[...s.matchAll(re)].length;
    if(!n)throw Error("absent baseline integer "+a);s=s.replace(re,b);edits.push({label:"current baseline integer "+a,before:a,after:b,occurrences:n,match:"whole decimal token"});
  }
  protectedLines.forEach((v,i)=>once(`/* NATIVE29_RETAINED_BASELINE_${i} */`,v,"restore retained literal prior171 "+i));
  const h28=`  exact(priorAdoption.observer_execution,B.prior_native28_observer_execution,"prior Native28 exact adopted observer execution");
  exact([B.prior_native28_observer_execution.actual_observer_invocations,B.prior_native28_observer_execution.complete_results,B.prior_native28_observer_execution.original_job_log_requests],[1,1,1],"prior Native28 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native28_data_adopter_history,B.prior_native28_data_adopter_history,"complete prior Native28 data-adopter history");
  exact(plan.prior_actual_authority.native28_publication_history,B.prior_native28_publication_history,"complete prior Native28 publication history");
  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[2,6,4,0],"prior Native28 complete mixed partition");
  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native28 complete dispositions");
  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","1f68aee102f7a7c3d552bfda2a1feb42135fb7d8"],"prior Native28 exact two admitted identities");
  exact(priorAdoption.rejected_sources.map(r=>r.source.git_blob),["c9eb9ddf6b9bd02b2ec4041dd475eb4f660c1b85","a5f3e3a1314b54de4ed3019d5c373a7847b8607a","9a7409aa62fba779b23b69220bc9e69917a811c8","613616b29c9dc7ad944b621a1d1eb85c39612791"],"prior Native28 exact four rejected identities");
  exact(priorAdoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false],[true,false],[true,false]],"prior Native28 rejections consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native28 explicit empty scope "+k);
  const priorRatification=read(D.prior_ratification,"prior Native28 actual ratification",B.prior_native28_ratification);
  exact([priorRatification.schema,priorRatification.status],["P196_NATIVE28_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE28_SOURCE_AND_IMPORTED_TYPES"],"prior Native28 exact ratification schema");
  exact([priorRatification.providers,priorRatification.current,priorRatification.adoption],[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual173/current1099 immediate authority");
  exact(priorRatification.prior,{providers:plan.baseline.actual171,current:plan.baseline.current1093,adoption:B.historical_native27_adoption,ratification:B.prior_native27_ratification},"prior Native28 retains exact Native27 authority");
  exact([priorRatification.execution.actual_observer_invocations,priorRatification.execution.complete_observer_results,priorRatification.execution.original_log_requests,priorRatification.execution.actual_adopter_invocations,priorRatification.execution.complete_adopter_results,priorRatification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native28 exact original and data execution");
  exact([priorRatification.execution.actual_native_activations,priorRatification.execution.publisher_invocations,priorRatification.execution.prior_provider_or_type_replays,priorRatification.execution.old_original_endpoint_requests],[1,1,0,0],"prior Native28 original publication without replay");
  exact(priorRatification.adopter_actual_receipt,B.prior_native28_data_adopter_history.receipt,"exact prior Native28 actual data receipt");
  const priorDataReceipt=read(D.prior_data_adopter_receipt,"prior Native28 actual data receipt",B.prior_native28_data_adopter_history.receipt);
  exact([priorDataReceipt.schema,priorDataReceipt.status],["P196_FINITE196_NATIVE28_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native28 exact data receipt schema");
  exact(priorDataReceipt.documents,{adoption:B.prior_adoption,current:B.prior_consumption,providers:B.prior_providers},"prior Native28 actual output document pins");
  exact([priorDataReceipt.actual_adopter_invocations,priorDataReceipt.complete_adopter_results,priorDataReceipt.distinct_adopter_results],[1,1,1],"prior Native28 data evaluations1 completions1 distinct1");
  exact([priorDataReceipt.original_log_requests,priorDataReceipt.actual_observer_invocations,priorDataReceipt.complete_observer_results,priorDataReceipt.actual_native_activations,priorDataReceipt.publisher_invocations],[1,1,1,1,1],"prior Native28 actual publication and observation");
  exact([priorDataReceipt.prior_provider_or_type_replays,priorDataReceipt.old_original_endpoint_requests],[0,0],"prior Native28 no prior proof or original replay");
  for(const k of ["prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(priorAdoption[k],B[k],"prior Native28 retained history "+k);
`;
  once("  /* NATIVE29_HISTORICAL27_AND_CURRENT28 */\n",historical27+h28,"historical27 and genuine current28 authority blocks");
  once('["P196_NATIVE29_WHOLE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBERS_HASH_MATCHED",refs.inventory]','["P196_NATIVE29_ROOT_WHOLE_MEMBER_READBACK_V1","ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH",refs.inventory]',"actual29 readback schema and status");
  once('exact(custody.source_peer,B.observer_peer,"exact Root observer source peer in custody");','exact(observerReceipt.source_peer,B.observer_peer,"exact Root observer source peer in authenticated actual receipt");',"actual29 source peer receipt selector");
  all("rb.physical_checkpoint.commit","rb.physical_checkpoint","actual29 readback physical commit string");
  all("custody.physical_checkpoint.commit","custody.physical_checkpoint","actual29 custody physical commit string");
  once('exact([physicalReadback.commit,physicalReadback.tree,physicalReadback.parent,physicalReadback.paths],[rb.physical_checkpoint,rb.physical_checkpoint.tree,rb.physical_checkpoint.parent,rb.physical_checkpoint.paths],"exact physical checkpoint readback origin");',
    'exact([physicalReadback.commit,physicalReadback.tree,physicalReadback.parent,physicalReadback.paths],[B.actual_physical_checkpoint.commit,B.actual_physical_checkpoint.tree,B.actual_physical_checkpoint.parent,B.actual_physical_checkpoint.paths],"exact bound physical checkpoint readback origin");\n  exact(physicalReadback.commit,rb.physical_checkpoint,"physical readback commit matches whole member custody");',"actual29 complete physical checkpoint bound separately");
  once('["P196_NATIVE29_ACTUAL_OBSERVER_RECEIPT_V1","ACTUAL_ORIGINAL_EVIDENCE_OBSERVER_COMPLETED"]','["P196_NATIVE29_ROOT_ACTUAL_OBSERVER_RECEIPT_V1","ONE_ORIGINAL_AWAITED_OBSERVATION_COMPLETED"]',"actual29 observer receipt schema and status");
  once("observerReceipt.input,observerReceipt.result,observerReceipt.whole_member_readback","observerReceipt.input,observerReceipt.complete_results,observerReceipt.whole_member_readback","actual29 complete result pin selector");
  once('exact([observerReceipt.run_id,observerReceipt.job_id,observerReceipt.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual observer receipt original origin");',
    'exact([rb.run_id,rb.job_id,rb.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual whole member receipt original origin");\n  exact(observerReceipt.physical_checkpoint,B.actual_evidence.physical_commit,"actual observer receipt physical commit");',"actual29 origin authenticated through whole result and member readback");
  once('exact([observerReceipt.comparisons,observerReceipt.findings],[obs.comparisons,[]],"actual observer receipt complete verified result");',
    'exact(observerReceipt.complete_results,D.observation.pin,"actual observer receipt exact complete result bytes");',"actual29 result checks bound by exact complete result pin");
  once("observerReceipt.actual_observer_invocations,observerReceipt.complete_results,custody.original_job_log_requests","observerReceipt.actual_observer_invocations,observerReceipt.actual_observer_completions,custody.original_job_log_requests","actual29 separate result pin and completion count");
  once('exact([observerReceipt.actual_adopter_invocations,observerReceipt.native_invocations,observerReceipt.provider_invocations,observerReceipt.original_endpoint_requests,observerReceipt.ref_actions],[0,0,0,0,0],"actual observer receipt precedes data adoption without replay");',
    `exact(observerReceipt.actual_adopter_invocations,0,"actual observer receipt precedes data adoption");
  exact([observerReceipt.original_job_log_requests,rb.original_job_log_requests,custody.original_job_log_requests],[1,1,1],"same sole original log in all current custody records");
  exact([observerReceipt.publisher_invocations,observerReceipt.actual_native_activations,custody.publisher_invocations,custody.actual_native_activations],[2,1,2,1],"actual current publication2 native1");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"exact reviewed pure-observer result records no execution or endpoint replay");
  exact(plan.current_publication_history,B.current_native29_publication_history,"complete current publication history retained");
  const publicationReceipt=read(D.current_publication_receipt,"current original activation receipt",B.current_native29_publication_history.activation_receipt);
  const publicationFailure=read(D.current_publication_failure,"first read-only publisher failure",B.current_native29_publication_history.first_publisher_preentry_failure);
  const publicationSuccess=read(D.current_publication_success,"second successful original publication",B.current_native29_publication_history.second_publisher_result);
  exact([publicationReceipt.schema,publicationReceipt.status],["P196_NATIVE29_ROOT_ACTIVATION_RECEIPT_V1","ONE_ORIGINAL_NATIVE_ACTIVATION_REGISTERED"],"current activation receipt schema");
  exact([publicationReceipt.run_id,publicationReceipt.job_id,publicationReceipt.head,publicationReceipt.stage],[B.origin.run_id,B.origin.job_id,B.origin.head,B.origin.stage],"current publication exact origin");
  exact([publicationReceipt.publisher_invocations,publicationReceipt.actual_native_activations,publicationReceipt.first_publisher_activation_creations,publicationReceipt.first_publisher_ref_actions],[2,1,0,0],"two publication calls one actual activation");
  exact([publicationReceipt.activation,publicationReceipt.first_publisher_preentry_failure,publicationReceipt.second_publisher_result],[refs.activation,D.current_publication_failure.pin,D.current_publication_success.pin],"current publication exact immutable history");
  exact([publicationFailure.schema,publicationFailure.status],["P196_NATIVE29_PUBLISHER_PREENTRY_PATH_FAILURE_V1","READ_ONLY_PARENT_CHECK_FAILED_BEFORE_ACTIVATION_CREATION"],"first publication read-only path failure");
  exact([publicationFailure.actual_activation_created,publicationFailure.actual_activation_tree_created,publicationFailure.actual_activation_commit_created,publicationFailure.publisher_ref_actions,publicationFailure.native_invocations,publicationFailure.source_compiler_invocations,publicationFailure.original_endpoint_requests],[false,false,false,0,0,0,0],"failed first publication created no activation or native entry");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success],[B.origin.stage,B.origin.head,refs.activation,true],"sole actual original activation succeeded");`,"actual29 authentic execution and publication receipt gates");
  once("    prior_native27_observer_execution:copy(B.prior_native27_observer_execution),",
    `    current_native29_publication_history:copy(B.current_native29_publication_history),
    actual_observer_receipt:D.observer_receipt.pin,
    prior_native28_observer_execution:copy(B.prior_native28_observer_execution),
    prior_native28_ratification:B.prior_native28_ratification,
    prior_native28_data_adopter_history:copy(B.prior_native28_data_adopter_history),
    prior_native28_publication_history:copy(B.prior_native28_publication_history),
    prior_native27_observer_execution:copy(B.prior_native27_observer_execution),`,"output preserves current publication and entire prior28 history");
  once('const rawPrefix=plan.checkpoint_root+"/raw/";','const rawPrefix=plan.checkpoint_root+"/original/";\n  exact(rawPrefix,B.actual_member_prefix,"exact Root physical original-member prefix");',"actual29 original placement prefix");
  once("exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).length,inv.file_count,\"exact raw-prefix physical cardinality\");","const originalCompanions={\"RUN.json\":refs.run,\"JOBS.json\":refs.jobs,\"ORIGINAL_JOB_LOG.txt\":custody.original_job_log,\"NATIVE_RESULT.json\":refs.result,\"INVENTORY.json\":refs.inventory};\n  for(const [name,pin] of Object.entries(originalCompanions)){require(!inv.files.some(r=>r.path===name),\"external original metadata distinct from inventory \"+name);exact(physicalPaths.get(rawPrefix+name),pin.git_blob,\"exact physical original metadata \"+name);}\n  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),[...inv.files.map(r=>rawPrefix+r.path),...Object.keys(originalCompanions).map(name=>rawPrefix+name)].sort(),\"exact original-prefix inventory plus five authenticated metadata files\");","actual29 original prefix includes five exact original metadata companions");
  const source=previous.slice(0,p)+"const NATIVE29_ADOPTION_BINDINGS="+JSON.stringify(bindings)+";\n"+s;
  return{source,logical_edits:edits,historical27_before:h27,historical27_after:historical27,current28_block:h28};
}
