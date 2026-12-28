function checkTask32Binding(binding,commit,files,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("actual source commit",commit.sha===binding.source_commit&&commit.sha==="eac327f582057008697fae421763e798745e72f1");
 ck("actual source tree",commit.tree.sha===binding.source_tree&&binding.source_tree==="655b7a7c9d5d762708584865af39e2b00de94fc4");
 ck("actual sole approved parent",eq(commit.parents.map(x=>x.sha),[binding.source_parent])&&binding.source_parent==="e6cb43efbe2b8d7cb680ce05884324ed6953cc7a");
 ck("all seventeen source files",binding.source_file_count===17&&Object.keys(binding.source_files).length===17&&Object.keys(files).length===17);
 ck("actual delta seventeen additions only",binding.actual_git_delta.length===17&&binding.actual_git_delta.every(x=>x.change==="ADD"&&x.before===null&&x.after.mode==="100644"&&x.after.type==="blob"));
 for(const[name,origin]of Object.entries(binding.source_files)){
  const pin=H(files[name]),leaf=binding.actual_git_delta.find(x=>x.path===origin.path);
  ck("whole bound source "+name,origin.commit===binding.source_commit&&origin.path===binding.prefix+"/"+name&&origin.bytes===pin.bytes&&origin.sha256===pin.sha256&&origin.git_blob===pin.git_blob);
  ck("actual Git leaf "+name,!!leaf&&leaf.after.sha===pin.git_blob&&leaf.after.size===pin.bytes);
 }
 for(const[key,name]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){const p=H(files[name]);ck("current exact "+key,binding[key].bytes===p.bytes&&binding[key].sha256===p.sha256&&binding[key].git_blob===p.git_blob);}
 ck("current standard control schema",binding.report_schema==="p196-one-bundle-task32-receiver-control-review-v1");
 ck("actual excluded author",binding.source_author==="Native117 /root/native117_retry");
 ck("current source checks",binding.source_author_checks===392&&binding.source_author_checks_failed===0);
 ck("current exact scope",binding.scope.selected_module_count===1&&binding.scope.full_endpoint_count===1&&binding.scope.selected_member_count===10&&binding.scope.original_stage_receipts===3&&binding.scope.historical_provider_count===123&&binding.scope.prospective_provider_count===124);
 ck("archive unrequested",binding.archive_latch.state==="UNREQUESTED0"&&binding.archive_latch.requests===0&&binding.archive_requests===0);
 ck("original parser channel closed",binding.original_terminal_latch==="CLOSED_SPENT1"&&binding.saved_parser_latch==="CLOSED_SPENT1"&&binding.original_parser_invocations===0);
 ck("controls and activation pending",binding.controls_pending===true&&binding.activated===false&&binding.retention_performed===false);
 ck("no new proof/object/ref work",binding.native_processes===0&&binding.accepted_proof_replays===0&&binding.opaque_body_reads===0&&binding.ref_mutations===0);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-task32-receiver-binding-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks};
}
if(typeof module!=="undefined")module.exports={checkTask32Binding};
