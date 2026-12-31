"use strict";
return function run(input, H) {
  const rows=[];
  function check(name,ok,detail=null){rows.push({name,pass:!!ok,detail});}
  function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  const F=Object.fromEntries(Object.entries(input.files).map(([k,v])=>[k,v.body]));
  for(const [path,p]of Object.entries(input.files))check("whole_input:"+path,equal(H.pin(p.body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
  const policy=JSON.parse(F["ARTIFACT_RELAY_POLICY.json"]);
  const A=JSON.parse(F["activation.review-only.json"]),old=JSON.parse(F["activation.original.json"]);
  const result=JSON.parse(F["RESULT.original.json"]),commit=JSON.parse(F["commit.actual.json"]);
  const compare=JSON.parse(F["compare.actual.json"]),base=JSON.parse(F["base.actual.json"]),ref=JSON.parse(F["ref.actual.json"]);
  const source=F["artifact_relay.py"],workflow=F["workflow.yml"],P="research/checkpoints/direct196-5c8c/terminal-three-ci";
  const W=".github/workflows/p196-terminal-three.yml",B="b17954655d27d61c8d9c8d4d22b6bb3502d89309";
  check("base_identity",base.sha===B&&base.tree.sha==="3352f9547b473825e9ddf3775ddcaf36b1da0918");
  check("current_ref_observed",ref.ref==="refs/heads/research/direct196-terminal-three-5c8c"&&ref.object.sha===B);
  check("candidate_sole_parent",equal(commit.parents.map(x=>x.sha),[B]));
  check("candidate_tree",commit.tree.sha==="8c2216685cb727c9bd9b46db4e68b8b1105df2c3");
  check("manifest_pointer",commit.message.split("\n").filter(x=>x.startsWith("Terminal-CI-Manifest: ")).join("\n")==="Terminal-CI-Manifest: "+H.pin(F["activation.review-only.json"]).git_blob);
  check("activation_parent_base_event",A.base_commit===B&&A.event_before===B&&equal(A.parents,[B]));
  check("review_pending_cannot_acquire",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING"&&A.independent_control_review.map===null&&source.includes('review.get("status") == "PASS"'));
  check("three_changed_paths",equal(compare.files.map(x=>x.filename).sort(),[W,P+"/artifact_relay.py",P+"/ARTIFACT_RELAY_POLICY.json"].sort())&&compare.total_commits===1);
  check("no_deletion_or_rename",compare.files.every(x=>["added","modified"].includes(x.status)&&!x.previous_filename));
  check("delta_count",A.delta.length===3);
  for(const d of A.delta){
    const c=compare.files.find(x=>x.filename===d.path);
    check("delta_new:"+d.path,!!c&&c.sha===d.new.git_blob&&d.new.mode==="100644");
    check("delta_old:"+d.path,equal(d.old,old.reviewed_files[d.path]?{mode:old.reviewed_files[d.path].mode,git_blob:old.reviewed_files[d.path].git_blob}:null));
  }
  check("reviewed64",Object.keys(A.reviewed_files).length===64);
  for(const [path,pin]of Object.entries(old.reviewed_files))if(path!==W)check("literal_original_input:"+path,equal(pin,A.reviewed_files[path]));
  check("literal5_maintenance",equal(A.reviewed_maintenance_files,old.reviewed_maintenance_files)&&Object.keys(A.reviewed_maintenance_files).length===5);
  check("literal10_policy",equal(A.unchanged_policy_files,old.unchanged_policy_files)&&Object.keys(A.unchanged_policy_files).length===10);
  check("unchanged_generated_scope",equal(A.reviewed_generated_outputs,old.reviewed_generated_outputs));
  check("unknown_runs_untouched",equal(A.unknown_prior_runs_untouched,["6697","30107","8810"]));
  check("four_originals_preserved",A.preserved_prior_attempts.length===4&&equal(A.preserved_prior_attempts.slice(0,3),old.preserved_prior_attempts));
  check("fourth_original_failure",A.preserved_prior_attempts[3].run_id===52763589711&&A.preserved_prior_attempts[3].native_actions===0&&A.preserved_prior_attempts[3].failed_command==="references-write");
  for(const [path,name]of [[P+"/artifact_relay.py","artifact_relay.py"],[P+"/ARTIFACT_RELAY_POLICY.json","ARTIFACT_RELAY_POLICY.json"],[W,"workflow.yml"],[P+"/guard.py","guard.original.py"],[P+"/native_common.py","native_common.original.py"]]){
    check("selected_body:"+path,equal(A.reviewed_files[path],{mode:"100644",...H.pin(F[name])}));
  }
  check("original_result_pin",equal(H.pin(F["RESULT.original.json"]),policy.original.result_pin));
  check("original_result_failure",result.status==="FAILED_MAINTENANCE"&&result.failure==="Required maintenance command failed: references-write"&&result.native_actions===0&&result.run_id==="52763589711"&&result.commit===B);
  check("successful_original_checks",["evidence-refs","tooling-tests","catalog-write-initial"].every(n=>result.commands.some(c=>c.label===n&&c.returncode===0)));
  check("reference_original_failure",result.commands.some(c=>c.label==="references-write"&&c.returncode===1));
  const expected=[{path:"RESULT.json",...policy.original.result_pin},...result.commands.map(x=>x.log),...result.generated_changes.map(x=>({...x,path:"generated/"+x.path}))];
  check("complete44_inventory",expected.length===44&&policy.selected_members.length===44);
  check("unique_member_paths",new Set(policy.selected_members.map(x=>x.path)).size===44);
  for(const row of policy.selected_members){const e=expected.find(x=>x.path===row.path);check("original_member:"+row.path,!!e&&["bytes","sha256","git_blob"].every(k=>e[k]===row[k]));}
  const generated=policy.selected_members.filter(x=>x.role==="actual_generated_file");
  check("generated12_complete",generated.length===12&&generated.reduce((n,x)=>n+x.bytes,0)===91801209&&generated.every(x=>x.path==="generated/"+x.target_path&&x.mode==="100644"));
  check("all31_command_logs",policy.selected_members.filter(x=>x.role==="original_command_log").length===31);
  check("exact_artifact_scope",policy.original.artifact_id===18247170934&&policy.original.artifact_bytes===91947377&&policy.original.artifact_sha256==="641731f3f32316a785df21beda9d55616bf77eb16cee0e82fd2bb23e0af2b48f"&&policy.original.observed_uploaded_files===50);
  check("original_source_base",policy.activation_base===B&&policy.original.head_sha===B);
  check("bounds_memory_cpu",policy.limits.memory_bytes===8589934592&&policy.limits.cpu_count===1&&policy.limits.cpu_seconds===600&&policy.limits.wall_seconds===900);
  check("bounds_archive",policy.limits.download_bytes===104857600&&policy.limits.zip_member_count===128&&policy.limits.zip_member_bytes===67108864&&policy.limits.zip_total_bytes===134217728);
  check("bounds_log_shards",policy.limits.raw_chunk_bytes===2097152&&policy.limits.shard_json_bytes===4194304&&policy.limits.shard_count===64&&policy.limits.all_shard_bytes===201326592&&policy.limits.per_job_log_bytes===8388608);
  check("workflow_only_two_custody_jobs",equal([...workflow.slice(workflow.indexOf("\njobs:\n")).matchAll(/^  ([a-z_]+):$/gm)].map(x=>x[1]),["capture","export_original_shard"]));
  check("read_only_permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!/contents:\s*write|actions:\s*write|id-token:\s*write/.test(workflow));
  check("push_exact_branch",workflow.includes("on:\n  push:\n    branches:\n      - research/direct196-terminal-three-5c8c\n")&&!/workflow_dispatch|schedule:|pull_request/.test(workflow));
  check("fixed_concurrency",workflow.includes("group: p196-terminal-three-new-math-5c8c")&&workflow.includes("cancel-in-progress: false"));
  check("bounded_dynamic_matrix",workflow.includes("max-parallel: 4")&&workflow.includes("needs: capture")&&workflow.includes("if: needs.capture.result == 'success'"));
  check("one_prepare_one_emit",workflow.split('artifact_relay.py" prepare').length===2&&workflow.split('artifact_relay.py" emit').length===2);
  check("checkout_depth8_both",workflow.split("fetch-depth: 8").length===3&&workflow.split("persist-credentials: false").length===3);
  check("no_native_or_generation_command",!/run_native\.py|maintenance\.py|leanchecker|research_catalog\.py|check_references\.py|lake build/.test(workflow));
  const expectedHashes={"native_common.py":H.pin(F["native_common.original.py"]).sha256,"guard.py":H.pin(F["guard.original.py"]).sha256,"artifact_relay.py":H.pin(source).sha256};
  const hashes=[...workflow.matchAll(/"(native_common\.py|guard\.py|artifact_relay\.py)":"([a-f0-9]{64})"/g)];
  check("all6_bootstrap_occurrences",hashes.length===6);
  for(let i=0;i<hashes.length;i++)check("bootstrap_hash:"+i,hashes[i][2]===expectedHashes[hashes[i][1]]);
  const actionPins={checkout:"11d5960a326750d5838078e36cf38b85af677262","upload-artifact":"ea165f8d65b6e75b540449e92b4886f43607fa02","download-artifact":"d3f86a106a0bac45b974a628896c90dbdf5c8093"};
  for(const m of workflow.matchAll(/uses: actions\/([^@\s]+)@([^\s]+)/g))check("fixed_action:"+m[1]+":"+m.index,actionPins[m[1]]===m[2]);
  check("original_acquisition_single_call",source.split("zip_pin = download_original(").length===2&&!source.slice(source.indexOf("def emit(")).includes("download_original("));
  check("no_subprocess_or_extraction",!/\b(?:subprocess|eval|exec|pickle)\b|os\.system|extractall|extract\(/.test(source));
  for(const [name,fragment]of Object.entries({
    wholeZip:'total == SOURCE_ZIP_BYTES and digest.hexdigest() == SOURCE_ZIP_SHA',
    wholeResult:'equal_pin(result_raw, original["result_pin"])',
    safeNames:'safe_member(checked)',
    noDuplicate:'name not in seen and name.casefold() not in folded',
    noLink:'not stat.S_ISLNK(mode)',
    noEncrypted:'not info.flag_bits & 1',
    exact50:'policy["original"]["observed_uploaded_files"]',
    selectedOnly:'set(actual) == set(expected)',
    exactMember:'pin = equal_pin(raw, row)',
    stripsToken:'next_request.remove_header("Authorization")',
    manifestIdentity:'manifest_pin["sha256"] == expected_sha',
    shardIdentity:'equal_pin(raw, selected)',
    currentAttempt:'manifest["relay_run_attempt"] == "1"',
    fixedLog:'limits["per_job_log_bytes"] - 65536',
    failureEvidence:'"status": "FAILED_RELAY_PRESERVED"',
    safeDiagnostics:'"failure_locations":',
    noRegen:'"original_regeneration": False',
    noUnknownExport:'"unselected_members_exported": False'
  }))check("source_boundary:"+name,source.includes(fragment));
  function validFrozenMember(row){const e=policy.selected_members.find(x=>x.path===row.path);return !!e&&["bytes","sha256","git_blob"].every(k=>row[k]===e[k]);}
  const good={...policy.selected_members.find(x=>x.role==="actual_generated_file")};
  check("positive_exact_member_join",validFrozenMember(good));
  for(const [label,mut]of [["wrong_byte_count",{...good,bytes:good.bytes+1}],["wrong_hash",{...good,sha256:"0".repeat(64)}],["unknown_path",{...good,path:"generated/../../secret"}],["wrong_git_blob",{...good,git_blob:"0".repeat(40)}]])check("negative_member_join:"+label,!validFrozenMember(mut));
  const failed=rows.filter(x=>!x.pass);
  return {schema:"p196.original-generated-relay.author-checks.v1",status:failed.length?"FINDINGS":"PASS_STATIC_METADATA_AND_SOURCE_CHECKS",passed:rows.length-failed.length,failed:failed.length,rows,qualifications:["Actual V8 comparisons only; no Python syntax execution, ZIP download, archive extraction, maintenance regeneration, native execution or ref action.","Negative checks exercise exact original member joins; they do not claim to execute the Python archive parser.","Actual original job/result evidence is retained. Derived outputs do not exist until the reviewed relay actually succeeds."]};
};
