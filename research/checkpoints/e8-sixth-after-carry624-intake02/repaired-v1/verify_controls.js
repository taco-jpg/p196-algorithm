function(input){
 const checks=[];const ck=(id,pass,detail)=>{checks.push({id,result:pass?"PASS":"FAIL",...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
 const eq=(a,b)=>JSON.stringify(input.canon(a))===JSON.stringify(input.canon(b));
 const generated=input.generate({outer:input.baseline.outer,workflow:input.baseline.workflow,plan:input.baseline.plan,currentPlan:input.baseline.currentPlan,current:input.currentPin,outputBaseline:input.outputBaseline,partsBaseline:input.partsBaseline,pin:input.pin});
 for(const field of ["outer","workflow","plan","currentPlan","outputTransport","resultParts"])ck("exact_reproduction."+field,generated[field]===input.selected[field]&&eq(input.pin(generated[field]),generated.pins[field]));
 ck("validator_exact_approved_source",input.currentPin.git_blob==="279f66538bac846a5d49278ae81989fc8f0a1c80"&&input.currentPin.bytes===95776&&input.currentPin.sha256==="20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8");
 ck("source_adoption_bound",input.sourceAdoptionPin.git_blob==="899c263d9e2a821c70ea4b24154b794d39ad1e20");
 const old=JSON.parse(input.baseline.plan),now=JSON.parse(input.selected.plan),oldCurrent=JSON.parse(input.baseline.currentPlan),newCurrent=JSON.parse(input.selected.currentPlan),oldSHA="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858";
 for(const key of ["schema","binding_status","repository","source","accepted_parent","expected_result","limits"])ck("immutable_plan."+key,eq(old[key],now[key]));
 const originalOld={...old.original_intake,plan:{...old.original_intake.plan,path:now.original_intake.plan.path}};
 ck("historical_original_intake",eq(originalOld,now.original_intake)&&now.original_intake.controller_sha256===oldSHA);
 ck("new_controller_binding",now.result_intake.controller_sha256===input.currentPin.sha256&&now.result_intake.controller_bytes===input.currentPin.bytes);
 ck("new_current_plan_binding",now.result_intake.plan.sha256===input.pin(input.selected.currentPlan).sha256&&now.result_intake.plan.bytes===input.pin(input.selected.currentPlan).bytes);
 ck("current_plan_only_controller_identity",eq({...oldCurrent,intake_sha256:input.currentPin.sha256},newCurrent));
 ck("current_plan_self_path_retained",newCurrent.intake_path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py");
 for(const name of ["PARENT_INTAKE","RESULT_INTAKE"])ck("immutable_global."+name,input.selected.outer.includes(name+' = "'+oldSHA+'"'));
 ck("current_global",input.selected.outer.includes('CURRENT_RESULT_INTAKE = "'+input.currentPin.sha256+'"'));
 ck("c6b_adjacent",now.helpers.historical_parent_reuse_intake.path===generated.identities.history.path&&now.helpers.historical_parent_reuse_intake.sha256===oldSHA&&now.helpers.historical_parent_reuse_intake.bytes===90387);
 ck("c458_adjacent",now.helpers.historical_result_intake.sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"&&now.helpers.historical_result_intake.bytes===78898);
 for(const a of generated.api){ck("signature."+a.name,a.header.startsWith("def "+a.name+"("));ck("body."+a.name,a.body_unchanged||a.name==="common"&&a.fixed_namespace_only);}
 for(const [kind,api]of [["output_transport",generated.outputAPI],["reassembler",generated.partsAPI]])for(const row of api)ck(kind+".body."+row.name,row.body_unchanged&&eq(row.before,row.after));
 ck("output_transport_intake_contract",input.selected.outputTransport.includes('INTAKE_SHA = "'+input.currentPin.sha256+'"')&&now.helpers.result_content.sha256===input.pin(input.selected.outputTransport).sha256&&input.selected.outer.includes('OUTPUT_TRANSPORT = "'+input.pin(input.selected.outputTransport).sha256+'"'));
 ck("input_transport_historical_contract",now.helpers.delta_content.sha256===input.pin(input.outputBaseline).sha256&&input.selected.outer.includes('INPUT_TRANSPORT = "'+input.pin(input.outputBaseline).sha256+'"')&&input.runtime.controls.find(x=>x.path.endsWith("/restore_carry624.py")).sha==="7616c6ee75a99366641e653bddb7cc6bd848b454");
 ck("result_reassembler_directory_contract",input.selected.resultParts.includes('DIRECTORY_REL="'+generated.identities.newPrefix+'/ORIGINAL_ARCHIVE_DIRECTORY.json"')&&now.helpers.result_parts.sha256===input.pin(input.selected.resultParts).sha256&&input.selected.workflow.includes('--directory "$GITHUB_WORKSPACE/$CONTROL_REL/ORIGINAL_ARCHIVE_DIRECTORY.json"'));
 ck("reassembler_all_archive_guards_preserved",input.selected.resultParts.replace(generated.identities.newPrefix,generated.identities.oldPrefix)===input.partsBaseline);
 ck("31_top_level_functions",generated.api.length===31&&generated.api.filter(x=>x.body_unchanged).length===30);
 ck("no_old_dispatch_namespace",!input.selected.outer.includes(generated.identities.oldPrefix)&&!input.selected.workflow.includes(generated.identities.oldSlug));
 ck("one_CPU_eight_GiB_unchanged",now.limits.cpu_affinity_count===1&&now.limits.address_space_bytes===8589934592&&now.limits.cpu_seconds===1200&&now.limits.wall_seconds===1260&&now.limits.intake_wall_seconds===3600);
 ck("accepted_sixth_identity_preserved",now.expected_result.pairs===625&&now.expected_result.reused_existing_pair_count===624&&now.expected_result.accepted_target_count===1&&now.expected_result.accepted_endpoint_count===1&&now.expected_result.native_run_id==="e8-native-fixed-carry624-sixth03-52173257909");
 ck("132_exact_checkout",eq(generated.checkout.after,input.runtime.bindings.map(x=>x.path))&&new Set(generated.checkout.after).size===132);
 for(const b of input.runtime.bindings){ck("runtime."+b.path,b.selected.type==="blob"&&b.selected.mode==="100644"&&/^[a-f0-9]{40}$/.test(b.selected.sha)&&Number.isSafeInteger(b.selected.bytes)&&b.selected.bytes>0);if(!b.from_overlay)ck("inherited_runtime."+b.path,b.baseline.entry.sha===b.root154.entry.sha&&b.baseline.entry.size===b.root154.entry.size);if(b.opaque)ck("opaque_metadata_only."+b.path,b.body_fetched===false);}
 for(const[sha,tree]of Object.entries(input.runtime.complete_trees))ck("canonical_tree."+sha,tree.sha===sha&&!tree.truncated&&input.treeHash(tree.tree)===sha);
 ck("22_full_ordinary_payloads",input.runtime.ordinary_readbacks.length===22&&input.runtime.ordinary_readbacks.reduce((s,x)=>s+x.bytes,0)===1121545);
 ck("no_runtime_or_original_requests",input.runtime.runtime_actions===0&&input.runtime.original_downloads===0&&input.runtime.opaque_body_reads===0&&input.runtime.accepted_proof_actions===0);
 return {schema:"p196.e8.sixth-intake02.repaired-author-static-checks.v1",status:"PASS_SOURCE_AND_CONTROL_ONLY_UNEXECUTED",check_count:checks.length,checks,actual625:null,accepted_new_theorems:0,P196:"UNDECIDED"};
}
