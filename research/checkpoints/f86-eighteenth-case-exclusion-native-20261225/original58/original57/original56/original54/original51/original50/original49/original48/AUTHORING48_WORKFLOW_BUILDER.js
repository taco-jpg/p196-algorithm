function buildTwelveFourteenWorkflow(input,H) {
  let source=input.baseline;const original=source,groups=[];
  const replace=(id,before,after)=>{const occurrences=source.split(before).length-1;if(!occurrences)throw Error(id+" absent");source=source.split(before).join(after);groups.push({id,before,after,occurrences});};
  replace("fresh_branch_packet_workflow_concurrency_and_artifact_route","f86-eight17-qfour-qonetwo-retry1","f86-eight17-twelve-fourteen");
  replace("fresh_native_bootstrap_cache_evidence_paths_and_receipt_schemas","r64-eight17-qfour-qonetwo","r64-eight17-twelve-fourteen");
  replace("current48_bootstrap_display","forty-six-input","forty-eight-input");
  replace("current_gate_display","QFour/QOneTwo same-history gate","Twelve/Fourteen same-history gate");
  replace("quoted_current_two_target_step","Verify QFour then QOneTwo: two new modules and two complete endpoints","Verify Twelve then Fourteen: two new modules and two complete endpoints");
  const oldTargets=input.old_targets;
  for(let i=0;i<2;i++){
    const old=oldTargets[i],now=input.targets[i];
    replace("target_"+i+"_exact_module_paths",old.module.split(".").pop(),now.module.split(".").pop());
    for(const role of ["source","audit"]){
      replace("target_"+i+"_"+role+"_postseal_projection_identity",
        JSON.stringify({bytes:old[role+"_bytes"],sha256:old[role+"_sha256"]}),
        JSON.stringify({bytes:now[role+"_bytes"],sha256:now[role+"_sha256"]}));
    }
  }
  let inverse=source;for(const g of groups.slice().reverse()){if(inverse.split(g.after).length-1!==g.occurrences)throw Error(g.id+" inverse");inverse=inverse.split(g.after).join(g.before);}
  if(inverse!==original)throw Error("whole workflow inverse");
  if(!source.includes('- name: "Verify Twelve then Fourteen: two new modules and two complete endpoints"'))throw Error("quoted colon step");
  if(source.indexOf("with zipfile.ZipFile(out,'w'")>=source.indexOf("# Read-only byte projection after"))throw Error("archive seal order");
  return{source,delta:{schema:1,status:"EXACT_FORWARD_AND_INVERSE_SOURCE_EDITS",before:H.pins(original),after:H.pins(source),groups,whole_inverse_passed:true,
    outer_timeout_minutes:150,bootstrap_metadata_check_before_runtime:true,original_archive_sealed_before_projection:true,
    live_workflow_activation:false,author_workflow_execution:false}};
}
