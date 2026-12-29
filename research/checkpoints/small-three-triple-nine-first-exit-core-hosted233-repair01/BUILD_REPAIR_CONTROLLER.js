function buildRepair233Controllers(base,workflow,target,H){
 let runner=base,w=workflow;const rg=[],wg=[];
 function set(kind,id,before,after,count=1){let s=kind==="runner"?runner:w;if(s.split(before).length-1!==count)throw Error(id+" occurrence");s=s.split(before).join(after);(kind==="runner"?rg:wg).push({id,before,after,occurrences:count});if(kind==="runner")runner=s;else w=s;}
 set("runner","current_repair_description",base.split("\n")[1],'"""Sole233repair01 private-proof successor;36 original accepted providers; no provider rebuild/replay or old-source repeat."""');
 set("runner","fresh_repair_packet",'PACKET = "research/checkpoints/small-three-triple-nine-first-exit-core-hosted233"','PACKET = "research/checkpoints/small-three-triple-nine-first-exit-core-hosted233-repair01"');
 set("runner","current_repaired_source_and_composite_authority",base.match(/^TARGETS = .+$/m)[0],"TARGETS = "+JSON.stringify([target]));
 set("runner","distinct_result_schema",'"p196-small-three-triple-nine-first-exit-native233-result-v1"','"p196-small-three-triple-nine-first-exit-native233repair01-result-v1"');
 set("runner","distinct_success_status",'"PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE"','"PASS_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE"');
 set("runner","fresh_repair_activation_status",'"ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_CORE_ACCEPTED_OBJECTS_ONLY"','"ROOT_APPROVED_SMALL_THREE_TRIPLE_NINE_FIRST_EXIT_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY"');
 set("workflow","repair_title","P196 sole small three triple nine first exit with admitted228 reuse","P196 sole small three triple nine first exit repair01 with admitted228 reuse");
 set("workflow","fresh_packet_paths","research/checkpoints/small-three-triple-nine-first-exit-core-hosted233","research/checkpoints/small-three-triple-nine-first-exit-core-hosted233-repair01",2);
 set("workflow","fresh_concurrency","p196-small-three-triple-nine-first-exit-core-single-root-custody","p196-small-three-triple-nine-first-exit-core-repair01-single-root-custody");
 set("workflow","repair_step_description","Verify the exact activated runner and the sole small three triple nine first exit core","Verify the exact activated runner and the sole small three triple nine first exit repair01 core");
 set("workflow","fresh_work_directory","p196-small-three-triple-nine-first-exit-core-hosted","p196-small-three-triple-nine-first-exit-core-hosted-repair01",2);
 set("workflow","current_runner_hash",H.fingerprint(base).sha256,H.fingerprint(runner).sha256,2);
 set("workflow","new_workflow_path",".github/workflows/p196-small-three-triple-nine-first-exit-core.yml",".github/workflows/p196-small-three-triple-nine-first-exit-core-repair01.yml");
 const line=workflow.split("\n").find(x=>x.startsWith("          name: p196-small-three-triple-nine-first-exit-core-native-"));
 set("workflow","fresh_artifact_name",line,line.replace("p196-small-three-triple-nine-first-exit-core-native-","p196-small-three-triple-nine-first-exit-core-repair01-native-"));
 for(const [s,ops,old]of [[runner,rg,base],[w,wg,workflow]]){let t=s;for(const o of [...ops].reverse()){if(t.split(o.after).length-1!==o.occurrences)throw Error("inverse "+o.id);t=t.split(o.after).join(o.before);}if(t!==old)throw Error("whole inverse");}
 return{runner,workflow:w,delta:{schema:"p196-233repair01-exact-controller-delta-v1",baseline_runner:H.fingerprint(base),current_runner:H.fingerprint(runner),baseline_workflow:H.fingerprint(workflow),current_workflow:H.fingerprint(w),runner_groups:rg,workflow_groups:wg,whole_forward_inverse:true,qualification:"Only current source/provenance pins and distinct repair scope/status/path/hash bindings change. Full native/runtime/provider/query/helper/resource/cleanup code is unchanged."}};
}
