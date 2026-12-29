function buildCurrent234RepairController(B,C,H){
 const before=B["HOSTED_RUNNER.py"], beforeWorkflow=B["HOSTED_WORKFLOW.yml.txt"];
 const targetLine=before.split("\n").find(s=>s.startsWith("TARGETS = "));
 const oldTargets=JSON.parse(targetLine.slice(10)), targets=JSON.parse(JSON.stringify(oldTargets)),t=targets[0];
 t.source_origin_commit=C.repair_publication;
 t.source_origin_handoff_status="Retained original Cap source handoff; current Root repair source is separately pinned by source_repair_publication.";
 t.source_repair_publication=C.repair_publication;
 t.source_review_blob=C.repair_peer.git_blob_sha1;
 t.source_peer_descriptor=C.repair_peer_descriptor.git_blob_sha1;
 t.source_peer_readback=C.repair_peer_readback.git_blob_sha1;
 t.source_review_scope="Genuine focused audit_existing61 comparisons/9 assessments approve only Root's two explicit Nat.add_right_cancel proof expressions. Original Cap source and full18/17 audit retain genuine141/18 authority; all public contracts, imports and 4+4 ordered queries are exact. Source234repair01 remains uncompiled; original234 failed source compilation without replay, audit or admission.";
 t.source_pin=[C.current_source.bytes,C.current_source.sha256];
 t.source_git_sha1=C.current_source.git_blob_sha1;
 t.source_peer_carrier=C.repair_peer_carrier.git_blob_sha1;
 t.source_review_publication_status="Root published the complete focused61/9 repair peer at"+C.repair_peer_publication+" under "+C.repair_peer_path+". Original141/18 peer remains exact in retained references.";
 t.source_review_publication=C.repair_peer_publication;
 t.original_source_git_sha1=oldTargets[0].source_git_sha1;
 t.original_source_review_blob=oldTargets[0].source_review_blob;
 t.original_source_review_publication=oldTargets[0].source_review_publication;
 t.source_repair_delta="69124865a701d8f1a2fe41033254c68791fc941f";
 const py=JSON.stringify(targets).replace(/":/g,'": ').replace(/,"/g,', "').replace(/,\[/g,', [').replace(/,"/g,', "');
 const runnerOps=[
 {id:"docstring",before:before.split("\n")[1],after:'"""Sole generic234repair01 five/thirteen-nine successor with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""',count:1},
 {id:"fresh_packet",before:'PACKET = "'+C.baseline_root+'"',after:'PACKET = "'+C.root+'"',count:1},
 {id:"repaired_target_and_source_authority",before:targetLine,after:"TARGETS = "+py,count:1},
 {id:"fresh_result_schema",before:"p196-small-five-thirteen-nine-successor-native234-result-v1",after:"p196-small-five-thirteen-nine-successor-native234repair01-result-v1",count:1},
 {id:"fresh_success_label",before:"PASS_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_CORE",after:"PASS_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_REPAIR01_CORE",count:1},
 {id:"fresh_activation_label",before:"ROOT_APPROVED_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY",after:"ROOT_APPROVED_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY",count:1}];
 const apply=(s,ops,inverse=false)=>{for(const op of inverse?[...ops].reverse():ops){const a=inverse?op.after:op.before,b=inverse?op.before:op.after;const n=s.split(a).length-1;if(n!==op.count)throw Error("Exact span "+op.id+" count "+n);s=s.split(a).join(b);}return s;};
 const runner=apply(before,runnerOps),runnerPin=H.fingerprint(runner),oldRunnerPin=H.fingerprint(before);
 const workflowOps=[
 {id:"title",before:"name: P196 sole small five thirteen nine successor with admitted228 reuse",after:"name: P196 sole small five thirteen nine successor repair01 with admitted228 reuse",count:1},
 {id:"fresh_packet_paths",before:C.baseline_root,after:C.root,count:2},
 {id:"fresh_concurrency",before:"p196-small-five-thirteen-nine-successor-core-single-root-custody",after:"p196-small-five-thirteen-nine-successor-core-repair01-single-root-custody",count:1},
 {id:"step_description",before:"Verify the exact activated runner and the sole small five thirteen nine successor core",after:"Verify the exact activated runner and the sole small five thirteen nine successor repair01 core",count:1},
 {id:"fresh_workdir",before:"p196-small-five-thirteen-nine-successor-core-hosted",after:"p196-small-five-thirteen-nine-successor-core-repair01-hosted",count:2},
 {id:"current_runner_pin",before:oldRunnerPin.sha256,after:runnerPin.sha256,count:2},
 {id:"fresh_workflow_path",before:C.baseline_workflow,after:C.workflow,count:1},
 {id:"fresh_artifact_name",before:"p196-small-five-thirteen-nine-successor-core-native-",after:"p196-small-five-thirteen-nine-successor-core-repair01-native-",count:1}];
 const workflow=apply(beforeWorkflow,workflowOps);
 if(apply(runner,runnerOps,true)!==before||apply(workflow,workflowOps,true)!==beforeWorkflow)throw Error("Whole inverse");
 return {runner,workflow,targets,oldTargets,delta:{schema:"p196-sole234repair01-exact-controller-delta-v1",baseline:{runner:oldRunnerPin,workflow:H.fingerprint(beforeWorkflow),actual_head:C.baseline_head,actual_run:C.baseline_run,status:"ACTUALLY_EXECUTED_ORIGINAL234_SOURCE_COMPILE_FAILED_NO_ADMISSION"},current:{runner:runnerPin,workflow:H.fingerprint(workflow)},runner:runnerOps,workflow:workflowOps,runner_group_count:runnerOps.length,workflow_group_count:workflowOps.length,whole_forward_inverse:true,source_proof_changed_by_adapter:false,engine_resource_runtime_parser_helper_or_provider_changes:false}};
}