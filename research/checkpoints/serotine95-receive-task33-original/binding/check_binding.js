
function checkTask33Binding(binding,commit,diff,contract,files,H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("actual current source",binding.source_commit==="ad540eef1ea5bcb46e234195f0e766388e5df70d"&&commit.sha===binding.source_commit);
 ck("actual source tree",commit.tree.sha===binding.source_tree&&binding.source_tree==="b0155afe3b5a738eeabee9b6210f4cd2513a7cf7");
 ck("actual sole inactive parent",commit.parents.length===1&&commit.parents[0].sha===binding.source_parent&&binding.source_parent==="8ad092ac887f074ac67b2ac5408bb18bb44848a8");
 ck("exact eighteen additive paths",diff.length===18&&diff.every(x=>x.status==="ADD"&&x.before===null)&&Object.keys(files).length===18);
 const actual=Object.fromEntries(diff.map(x=>[x.path,x.after]));
 for(const [n,p]of Object.entries(binding.files)){
  const h=H(files[n]),leaf=actual[p.path];
  ck("whole current file "+n,p.commit===binding.source_commit&&p.path===binding.source_prefix+"/"+n&&p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===h.git_blob);
  ck("actual Git leaf "+n,!!leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===h.git_blob&&leaf.size===h.bytes);
 }
 ck("complete whole readbacks",binding.readback_count===18&&binding.all_complete_readbacks_exact===true);
 for(const [k,n]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){
  const p=binding[k],h=H(files[n]);ck("actual control "+k,p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===h.git_blob&&contract[k].sha256===h.sha256);
 }
 ck("current bound contract",contract.reviewed_source_commit===binding.source_commit&&contract.reviewed_source_tree===binding.source_tree&&contract.reviewed_source_subtree===binding.source_subtree);
 ck("current exact report schema",contract.report_schema===binding.current_control_schema&&contract.report_schema==="p196-one-bundle-task33-receiver-control-review-v1");
 ck("bound prepared contract pin",contract.prepared_contract_origin.commit===binding.source_commit&&contract.prepared_contract_origin.sha256===H(files["REVIEW_CONTRACT.json"]).sha256);
 ck("current author excluded and distinct controls",contract.author==="V1 /root/v1_minimal_review"&&binding.two_distinct_non_author_controls_required===true&&contract.two_distinct_non_author_reviewers_required===true);
 ck("four endpoints three receipts",binding.selected_module_count===1&&binding.full_endpoint_count===4&&binding.selected_member_count===10&&binding.original_stage_receipts===3);
 ck("actual124 before prospective125",binding.historical_provider_count===124&&binding.prospective_provider_count===125&&binding.retention_performed===false&&binding.ready_to_activate===false);
 ck("exact six activation fields",same(binding.activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
 ck("no payload proof workflow or ref action",["original_log_requests","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"].every(k=>binding[k]===0)&&binding.artifact_metadata_reads===1);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-task33-receiver-actual-binding-checks-v1",source_commit:binding.source_commit,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks};
}
if(typeof module!=="undefined")module.exports={checkTask33Binding};
