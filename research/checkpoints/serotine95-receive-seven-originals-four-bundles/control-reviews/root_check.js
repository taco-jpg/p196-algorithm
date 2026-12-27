function checkRootReceiver(files,H) {
  const checks=[],j=p=>JSON.parse(files[p]),check=(id,pass,evidence=null)=>checks.push({id,pass:!!pass,evidence});
  const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
  const same=(a,b)=>stable(a)===stable(b), flat=s=>s.replace(/\s+/g,"");
  const plan=j("RECEIVE_PLAN.json"),contract=j("CURRENT_REVIEW_CONTRACT.json");
  const receiver=files["receive_originals.py"],validator=files["validate_originals.py"],workflow=files["workflow_candidate.yml.txt"];
  const blocks=s=>{const hits=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(hits.map((h,i)=>[h[1],s.slice(h.index,i+1<hits.length?hits[i+1].index:s.length)]));};
  const r=blocks(receiver),v=blocks(validator);
  const includes=(s,need)=>need.every(x=>s.includes(x));
  check("current_source_binding",contract.reviewed_source_commit==="92b631b115190544f79873c93784caa0ca68be52");
  check("four_exact_executable_pins",same(H(receiver),contract.receiver_pin)&&same(H(validator),contract.validator_pin)&&same(H(workflow),contract.workflow_pin)&&same(H(files["RECEIVE_PLAN.json"]),contract.prepared_plan_pin));
  check("unarmed_plan",plan.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
  check("repository_branch_output",plan.repository==="taco-jpg/p196-algorithm"&&plan.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&plan.output_prefix==="research/checkpoints/serotine95-received-seven-originals-four-bundles");
  check("fixed_batch_counts",plan.group_count===4&&plan.selected_module_count===7&&plan.selected_member_count===61);
  check("one_shot_no_proof",plan.original_download_limit===4&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true);
  check("only_immutable_git_writes",same(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&includes(r.api,['method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")','"Forbidden API operation"']));
  check("two_distinct_current_controls",includes(r.review_gate,['for role in ("root_review", "independent_review")','report["source_commit"] == source','report["checks_failed"] == 0','report["checks_passed"] > 0','report["reviewer"] != "Incoming / incoming_repair_gate"','len(reviewers) == 2']));
  check("six_activation_fields_only",r.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')&&r.review_gate.includes('"Only six binding fields may change"'));
  check("head_parent_attempt_gate",includes(r.review_gate,['os.environ.get("GITHUB_RUN_ATTEMPT") == "1"','os.environ.get("GITHUB_SHA") == head','[row["sha"] for row in commit["parents"]] == [config["activation_base"]]','"Receiving output already exists in current owner ancestry"']));
  check("unchanged_code_plan_workflow_gate",includes(r.review_gate,['git_show(source, PREFIX + "/" + name) == raw','sha(prepared) == config["prepared_plan_sha256"]','pins(workflow_raw) == config["workflow_pin"]','"Another native/receiving workflow is still active"']));
  check("token_free_signed_redirect",includes(r.api,['parsed.scheme == "https"','not parsed.username','not parsed.password','parsed.port in (None, 443)','anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})','"Anonymous original transfer failed; no retry"']));
  check("metadata_before_single_zip",r.receive.indexOf("verify_original_metadata(case, work)")<r.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')&&r.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<r.receive.indexOf('with api("actions/artifacts/"')&&(r.receive.match(/with api\("actions\/artifacts\//g)||[]).length===1);
  check("zip_tar_exact_pins",includes(r.receive,['len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]','len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]','len(regular) == 1','regular[0].filename == original["tar_member"]']));
  check("bounded_regular_unique_members",includes(r.receive,['"Duplicate ZIP name"','"Special/encrypted ZIP member"','"ZIP uncompressed cap"','"Duplicate tar member"','item.isfile() and not item.issparse() and not item.linkname','"Tar member bounds"','"Selected aggregate cap"','set(members) == set(wanted)']));
  check("validate_before_publish",r.main.indexOf("members, verified, work = receive(case, validator)")<r.main.indexOf("parent = publish_group(config, case, members, verified, work, parent)")&&r.main.indexOf("parent = publish_group")<r.main.indexOf("publish_batch(config, cases, parent)"));
  check("publish_each_group_before_next",includes(r.publish_group,['core = publish_files(parent','group_state["data_core_commit"] = core["sha"]','"format": "immutable-git-members"','{prefix + "/VERIFIED_ORIGINALS.json": raw}','"CLOSED_VERIFIED_PUBLISHED"','return published["sha"]']));
  check("publication_real_objects_no_overwrite",includes(r.publish_files,['tree_lookup(base_tree, path, cache) is None','"parents": [parent]','[p["sha"] for p in actual["parents"]] == [parent]','leaf["sha"] == pins(raw)["git_blob"]','leaf["size"] == len(raw)']));
  check("partial_failure_custody",includes(r.main,['"FAILED_BEFORE_ORIGINAL_REQUEST"','"CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"','"CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED"','"UNKNOWN_NO_RETRY"','"FAILED_NO_AUTOMATIC_RETRY"','"retained_zip"','"retained_tar_gzip"']));
  check("batch_requires_four_closed_once",includes(r.publish_batch,['STATE["original_download_requests"] == 4','len(STATE["published_groups"]) == 4','row["original_download_requests"] == 1','"selected_module_count": 7','"selected_member_count": 61','"native_processes": 0','"ref_mutations": 0']));
  check("portable_descriptor_full_origin",includes(r.publish_group,['"p196-verified-original-modules-receiving-v2"','"original_partition": case["original_partition"]','"full_public_types":','"dependency_context_sha256":','"expected_old_objects":','"case_origin":','"received_original_requests": 1','"canonical_keys": {module: None for module in verified}']));
  check("workflow_preserves_data_on_failure",includes(workflow,["if: always()","actions/upload-artifact@v4","include-hidden-files: true","persist-credentials: false","cancel-in-progress: false","ulimit -v 1048576","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600","python3 -m py_compile"]));
  check("validator_full_context",includes(v.validate_original_members,['set(context["dependencies"]) == set(case["expected_old_objects"])','context["source_object_files"] == 2 * case["original_old_module_count"]','"Exact complete historical context hash"','"Original official runtime pins"']));
  check("validator_source_object_audit",includes(v.validate_original_members,['pins(members[paths[role]]) == provider[role]','pair(pins(members[paths["object"]])) == provider["object"]','record == provider["accepted_record"] == accepted[module]','"Complete endpoint count"']));
  check("validator_full_original_stages",includes(v.validate_original_members,['stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes','stage["object_hashes_before"] == (before if kind == "compile" else after)','stage["object_hashes_after"] == after','stage["command"] == command','stage["direct_dependency_bindings"] == {dep: available[dep]["object"] for dep in imports}']));
  check("validator_axioms_failure_resources",includes(v.validate_original_members,['set(values) <= ALLOWED','stage["status"] == "PASS" and stage["returncode"] == 0','stage["warning_seen"] is False','stage["timed_out"] is False','stage["interrupted"] is False','"Original environment key set"','"Original resource limits"']));
  const frozen=[
    [51978201218,160708341596,"d9e88079dab5227496c6b6d4f5de5edb4e7d059f",17924315699,10208647,"260850199e5fe28b78cc3f9ea7e203b98238fffbcbe7ec7ba50e480f06500d5f",10243350,"896a02f4b9d683383fad4367823999238139cfaf0f4a165a53ba5f3e33528c4c"],
    [51965385590,160667835078,"bda6834349bca46fe73503262309820cd64a463d",17918488547,13578964,"154ffe972645e14eec48cefdd0ddd26df5e38cc3a1a341c46129ea9ae03dd864",13640377,"3ca4e327b78d9f9f1b18b3f49fe6c73efca775d8743080bf98e0ee550275026e"],
    [52119975011,161162338463,"23037a5addc429ad0e9b5c5aac136cce4a4fdf1c",17979653518,8829775,"55097b4dc8e9a23f747d88fdc8fe28a0b76432fe6be611903aa81bb02f5f54e2",8844304,"67b727d3ccffee5ae6660ae66bc0c682d2a1911403d83179aa983abe44fbd5bd"],
    [52137135594,161217276519,"2cacf814ba5c5fdae4a1326eb3d4b724cafd99f5",17986867919,8459111,"4ffcf7532b29a812b0d830b22a39f1ad6159784e441ac74d7b3983460af02ee1",8471676,"d441d715c0265ca7ff50485668bd6c37ea426a1c2d8e7d8d65397f4a975b0109"]
  ];
  const modules=[],types=[],memberCounts=[];
  check("all_twenty_two_live_input_pins",Object.keys(plan.input_pins).length===22&&Object.entries(plan.input_pins).every(([p,pin])=>same(H(files[p]),pin)));
  for(let i=0;i<4;i++){
    const row=plan.cases[i],c=j(row.path),o=c.original,id=c.case_id;
    check(id+"_whole_original_identity",same([o.run_id,o.job_id,o.head,o.artifact_id,o.zip_bytes,o.zip_sha256,o.tar_bytes,o.tar_sha256],frozen[i])&&o.run_attempt===1);
    check(id+"_owner_latches",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
    const scopeRaw=files["cases/"+id+"/ORIGINAL_SCOPE.json"];
    check(id+"_exact_scope",same(H(scopeRaw),c.original_scope_pin)&&same(JSON.parse(scopeRaw),c.original_scope)&&same(H(files[row.path]),row.pin));
    check(id+"_historical_context_membership",Object.keys(c.expected_old_objects).length===c.original_old_module_count&&c.original_scope.old_module_count===c.original_old_module_count);
    check(id+"_partition_accepted_only",c.providers.every(p=>c.original_partition.accepted.includes(p.module)&&!c.original_partition.failed.includes(p.module)&&!c.original_partition.unattempted.includes(p.module)));
    check(id+"_bounded_group_selection",c.selected_member_count===3+7*c.providers.length&&c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes))&&c.limits.max_zip_bytes===o.zip_bytes&&c.limits.max_tar_gzip_bytes===o.tar_bytes);
    const saved=id==="run-52137135594"?j("saved-six-result/ACCEPTED_THEOREMS.json").map(p=>p.original_acceptance):(()=>{const x=j("saved-inputs/accepted-evidence/"+id+"/ORIGINAL_ACCEPTANCE.json");return x.original_full_receipts||x.accepted;})();
    check(id+"_saved_acceptance_equal",c.providers.every(p=>same(p.accepted_record,saved.find(x=>x.module===p.module))));
    for(const p of c.providers){
      const n=p.module.split(".").pop(),src=files["cases/"+id+"/sources/"+n+".lean.txt"],audit=files["cases/"+id+"/audits/"+n+".lean.txt"];
      check(n+"_literal_source_audit",same(H(src),p.source)&&same(H(audit),p.audit));
      check(n+"_exact_imports",same([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.imports)&&same(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
      check(n+"_accepted_object_and_stages",same(p.accepted_record.object,p.object)&&p.accepted_record.stage_receipts.length===3&&p.accepted_record.stage_receipts.every(x=>x.status==="PASS")&&p.accepted_record.canonical_replay_key===null);
      const as=[...audit.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>flat(x[1]));
      check(n+"_complete_source_and_audit_types",same(Object.keys(p.full_type.full_public_types).sort(),[...p.endpoints].sort())&&as.length===p.endpoints.length&&p.endpoints.every(e=>{const name=e.split(".").pop(),hit=new RegExp("^theorem "+name+"\\b([\\s\\S]*?)\\s*:=","m").exec(src);const t=flat(p.full_type.full_public_types[e]);return !!hit&&flat(hit[1])===t&&as.includes(t)&&audit.includes("#print axioms "+e);}));
      modules.push(p.module);types.push(...p.endpoints);
    }
    memberCounts.push(c.selected_member_count);
  }
  check("literal_seven_module_order",same(modules,plan.module_order)&&new Set(modules).size===7);
  check("nine_full_endpoints_twenty_one_stages",types.length===9&&new Set(types).size===9&&modules.length*3===21&&memberCounts.reduce((a,b)=>a+b,0)===61);
  check("accepted174_separate",j(plan.cases[3].path).purpose==="remaining-five-accepted174-provider"&&plan.cases.slice(0,3).every(x=>j(x.path).purpose==="four-composition-missing-imports"));
  check("no_historical_native_credit",receiver.includes('"accepted_proof_processes": 0')&&receiver.includes('"original196_status": "UNDECIDED"')&&validator.includes('record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0'));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-root-seven-receiver-independent-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Independent static source/data review. No Python, original archive, original terminal, compiler or proof replay is executed by this checker."};
}
