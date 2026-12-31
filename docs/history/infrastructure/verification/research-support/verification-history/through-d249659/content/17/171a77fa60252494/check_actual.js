function verify(X,H) {
 const checks=[]; function ok(name,value){checks.push({name,passed:!!value});}
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x; const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const C="d134080f0b5ec0757be56e360a0a78642388fd5c",M="d84d3159d57225eef6a2940feebff8eb64b28911",T="73da782f885cb08b7357ee093b5ed7e4bf17ab44";
 const pin={bytes:42505068,sha256:"c73a213b13585f79eaca44be33c745262071912ca16eda60956d43f10c579e86",git_blob:"e00539a1bf4aafd88ddd473e78fc7b32e30d89e8"};
 const R=X.receipts;
 ok("Actual original run identity",X.run.id===52823058056&&X.run.head_sha===C&&X.run.event==="push"&&X.run.run_attempt===1&&X.run.run_number===10&&X.run.workflow_id===474274915);
 ok("Original run terminal success",X.run.status==="completed"&&X.run.conclusion==="success");
 const J=X.jobs.jobs;
 ok("Exactly one original publication job",J.length===1&&J[0].id===163513415860&&J[0].name==="publish_original_maintenance");
 ok("All actual job steps succeeded",J[0].status==="completed"&&J[0].conclusion==="success"&&J[0].steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
 ok("Original artifact bound without download",X.artifacts.artifacts.length===1&&X.artifacts.artifacts[0].id===18271160723&&X.artifacts.artifacts[0].name==="terminal-exact-original-git-52823058056-1"&&X.artifacts.artifacts[0].size_in_bytes===92293);
 ok("All eight exact original receipt frames",eq(Object.keys(R).sort(),["BOOTSTRAP.json","ACTIVATION.detached.json","ACTIVATION_BINDING.json","PURE_CHECKS.json","GIT_PUBLICATION.json","TREE_COMMIT_PREDICTION.json","PRE_PUSH_HOOK.json","COLLECTION.json"].sort())&&X.decoded_set.files===8&&X.decoded_set.raw_bytes===91221);
 ok("Original full log pin",H.pin(X.log).git_blob==="b2cb790326fd0ab5e8733c3c59fb8603c5f042e4"&&H.pin(X.log).bytes===153844);
 ok("Frozen manifest whole byte equality",X.receipt_bodies["ACTIVATION.detached.json"]===X.final_manifest_raw);
 const B=R["ACTIVATION_BINDING.json"],P=R["GIT_PUBLICATION.json"],Q=R["PURE_CHECKS.json"],K=R["PRE_PUSH_HOOK.json"],D=R["TREE_COMMIT_PREDICTION.json"];
 ok("Original manifest guard PASS",B.status==="PASS"&&B.commit===C&&B.mode==="maintenance_only"&&B.manifest.git_blob==="e35f2c5f6b5a1d810a1e66c5e7fbaf46370e3056");
 ok("All original nine tests passed",Q.status==="PASS"&&Q.original9.tests===9&&Q.original9.failures===0&&Q.original9.errors===0&&Q.original9.skips===0);
 ok("All sixteen bounded actual checks passed",Q.passed===16&&Q.failed===0&&Q.checks.length===16&&Q.checks.every(c=>c.passed));
 ok("Actual tests before network had no side effects",Q.network_actions===0&&Q.post_actions===0&&Q.ref_mutations===0&&Q.native_actions===0);
 ok("Exact actual publication identity",P.run_id==="52823058056"&&P.run_attempt==="1"&&P.head===C&&P.repository==="taco-jpg/p196-algorithm");
 ok("Complete terminal publication",P.status==="GIT_PUBLICATION_CONFIRMED_WHOLE_MEMBER_READBACK_VERIFIED"&&P.phase==="COMPLETE");
 ok("Exact predicted and observed M",P.expected_before===C&&P.remote_before===C&&P.remote_immediately_before_push===C&&P.expected_after===M&&P.remote_after===M&&P.expected_after_tree===T);
 ok("One successful ordinary push with no retry",P.push_attempts===1&&P.push_exit_code===0&&P.automatic_retries===0&&P.ref_mutations===1);
 ok("Exact ordinary push command",eq(P.push_argv,["push","--porcelain","--no-force","--no-follow-tags","https://github.com/taco-jpg/p196-algorithm.git",M+":refs/heads/research/direct196-terminal-three-5c8c"]));
 ok("No blob POST or workflow/native/provider actions",P.Git_blob_POST===0&&P.workflow_dispatches===0&&P.workflow_file_changes_by_job===0&&P.maintenance_actions===0&&P.native_actions===0&&P.provider_actions===0);
 ok("No source regeneration or gzip recompression",P.source_regenerations===0&&P.original_gzip_recompressions===0);
 for(const field of ["original_member","original_member_complete","original_member_remote_readback"])
   ok("Full original42.5MB identity: "+field,eq(P[field],pin));
 ok("All original21 chunk rows retained",P.original_chunk_count===21&&P.original_chunks.length===21&&P.original_chunks.every((x,i)=>x.index===i&&x.offset===i*2097152&&eq(x.original_member,pin)));
 ok("Original raw chunk total",P.original_chunks.reduce((s,x)=>s+x.raw_chunk.bytes,0)===pin.bytes);
 ok("Exact hook accepted old/new existing ref",K.status==="PASS_EXACT_EXPECTED_OLD_NEW_EXISTING_REF"&&K.expected_old===C&&K.expected_new===M&&K.force===false&&K.updates===1&&K.ref===P.ref&&K.remote===P.push_argv[4]);
 ok("Hook had no network/native/ref actions",K.network_actions===0&&K.native_actions===0&&K.ref_mutations_by_hook===0);
 ok("Hook receipt identity is bound by publication",eq(H.pin(X.receipt_bodies["PRE_PUSH_HOOK.json"]),P.actual_pre_push_hook));
 ok("Prepush deterministic commit/tree matches final prediction",D.after_commit===M&&D.after_tree===T&&D.sole_parent===C&&D.activation_head===C&&D.changed_paths===15&&D.workflow_changed===false&&D.source_status_changes===0);
 const commitRaw=H.utf8("commit "+H.utf8(D.raw_commit).length+"\0"+D.raw_commit);
 ok("Actual raw commit computes exact M",H.sha1(commitRaw)===M&&H.sha256(H.utf8(D.raw_commit))===D.raw_commit_sha256);
 ok("Exact final preactivation expectation matches observed M",X.final_prediction.required_M.commit===M&&X.final_prediction.required_M.tree===T&&eq(X.final_prediction.required_M.parents,[C])&&X.final_prediction.required_M.raw_commit===D.raw_commit);
 ok("Actual commit API confirms sole parent/tree",X.commit.sha===M&&X.commit.tree.sha===T&&X.commit.parents.length===1&&X.commit.parents[0].sha===C);
 ok("Read-only live ref confirms M",X.ref.ref===P.ref&&X.ref.object.sha===M&&X.ref.object.type==="commit");
 ok("Compare contains exactly15 changed leaves, one commit",X.compare.status==="ahead"&&X.compare.ahead_by===1&&X.compare.total_commits===1&&X.compare.files.length===15);
 const targets=P.verified_targets,actual=X.compare.files;
 ok("Actual selected total bytes",targets.length===15&&targets.reduce((n,x)=>n+x.bytes,0)===92347182&&P.target_raw_bytes===92347182);
 for(const target of targets){
  const item=actual.find(x=>x.filename===target.path),leaf=D.leaf_changes[target.path];
  ok("Actual selected leaf: "+target.path,!!item&&item.sha===target.git_blob&&leaf?.new.git_blob===target.git_blob&&leaf.new.mode==="100644");
 }
 ok("Expected compare path set",eq(actual.map(x=>x.filename).sort(),Object.keys(D.leaf_changes).sort()));
 ok("No actual workflow leaf changed",actual.every(x=>!x.filename.startsWith(".github/")));
 ok("Artifact download and local/native actions by collector remain zero",X.collector_actions.artifact_downloads===0&&X.collector_actions.native===0&&X.collector_actions.ref_mutations===0&&X.collector_actions.pushes===0&&X.collector_actions.POSTs===0);
 return {schema:"p196.original-run10-custody-checks.v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks};
}
return verify;