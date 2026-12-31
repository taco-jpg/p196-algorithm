return function verify(i,H) {
const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(a,b)=>canon(a)===canon(b);const pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const m=JSON.parse(i.selected.manifest),old=JSON.parse(i.previous.manifest),inv=JSON.parse(i.selected.inventory),prefix="research/checkpoints/direct196-5c8c/terminal-three-ci/";
const base="b77b2393a5e7f2bac85af81eaa2f2c3232e19ad3",archive="eadf4c258aa93e8424d0f3a04b1db9ff8dbdf152",tree="99e63bc71a2372c3acdc8120ca084bd6d02ebf4c",candidate="a2197c469979ab21f68ec732bae32852615f878e";
add("candidate_exact",i.actual_commit.sha===candidate&&i.actual_commit.tree.sha===tree);
add("ordered_original_parents",eq(i.actual_commit.parents.map(x=>x.sha),[base,archive])&&eq(m.parents,[base,archive]));
add("normal_expected_first_parent",m.base_commit===base&&m.event_before===base);
add("pending_distinct_review",m.independent_control_review.status==="PENDING");
add("maintenance_only",m.mode==="maintenance_only"&&m.diagnostic_only===true);
add("literal_native_false",i.selected.workflow.includes("false &&")&&i.selected.workflow.match(/false &&/g).length===i.previous.workflow.match(/false &&/g).length);
add("tree_five_paths",m.delta.length===5&&i.actual_compare.files.length===5&&eq(i.actual_compare.files.map(x=>x.filename).sort(),m.delta.map(x=>x.path).sort()));
add("comparison_exact_base_head",i.actual_compare.base_commit.sha===base&&i.actual_compare.merge_base_commit.sha===base&&i.actual_compare.status==="ahead"&&i.actual_compare.behind_by===0&&i.actual_compare.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/compare/"+base+"..."+candidate&&i.actual_commit.sha===candidate);
for(const d of m.delta){const f=i.actual_compare.files.find(x=>x.filename===d.path);add("tree_mode_blob:"+d.path,!!f&&f.sha===d.new.git_blob&&d.new.mode==="100644"&&f.status===(d.old?"modified":"added"));}
const selectedPaths={guard:prefix+"guard.py",maintenance:prefix+"maintenance.py",workflow:".github/workflows/p196-terminal-three.yml",caller:prefix+"prepare_a0_pure.py",inventory:prefix+"a0_pure_inputs.json"};
for(const[k,p]of Object.entries(selectedPaths)){const pin=H.pin(i.selected[k]),delta=m.delta.find(x=>x.path===p);add("selected_actual_blob:"+k,pin.git_blob===delta.new.git_blob);if(m.reviewed_files[p])add("selected_full_binding:"+k,pinEq(pin,m.reviewed_files[p]));}
for(const key of ["reviewed_maintenance_files","unchanged_policy_files","reviewed_generated_outputs"]){add("unchanged_entire_binding:"+key,eq(m[key],old[key]));}
add("binding_counts",Object.keys(m.reviewed_files).length===77&&Object.keys(m.reviewed_maintenance_files).length===20&&Object.keys(m.unchanged_policy_files).length===9);
const changed=new Set(m.delta.map(x=>x.path));for(const[p,v]of Object.entries(old.reviewed_files)){if(!changed.has(p))add("unchanged_execution:"+p,eq(v,m.reviewed_files[p]));}
const allowed=new Set(["base_commit","parents","event_before","independent_control_review","reviewed_files","delta","activation_scope","reviewed_policy_changes","checkout_depth_binding"]);
for(const[k,v]of Object.entries(old)){if(!allowed.has(k))add("preserved_prior_manifest:"+k,eq(v,m[k]));}
const replaceExact=(body,edits,direction,label)=>{let s=body;for(const [j,d]of edits.entries()){const before=direction==="forward"?d.before:d.after,after=direction==="forward"?d.after:d.before;const count=s.split(before).length-1;add(label+":"+direction+":"+j+":occurrences",count===(d.count??1));s=s.split(before).join(after);}return s;};
for(const k of ["guard","maintenance","workflow"]){const ds=i.deltas.changes.filter(d=>d.file.startsWith(k+"."));add("whole_forward:"+k,replaceExact(i.previous[k],ds,"forward",k)===i.selected[k]);add("whole_inverse:"+k,replaceExact(i.selected[k],[...ds].reverse(),"inverse",k)===i.previous[k]);}
const cs=i.deltas.a0_caller_status_successor;add("caller_original_pin",pinEq(H.pin(i.selected.initial_caller),cs.original));add("caller_selected_pin",pinEq(H.pin(i.selected.caller),cs.selected));add("caller_reporting_forward",replaceExact(i.selected.initial_caller,cs.changes,"forward","caller")===i.selected.caller);add("caller_reporting_inverse",replaceExact(i.selected.caller,[...cs.changes].reverse(),"inverse","caller")===i.selected.initial_caller);
add("inventory_exact_external_pin",pinEq(H.pin(i.selected.inventory),m.diagnostic14_preparation.a0_inventory));
add("caller_exact_external_pin",pinEq(H.pin(i.selected.caller),m.diagnostic14_preparation.a0_caller));
add("original_manifest_whole_pin",pinEq(H.pin(i.original_a0_manifest_text),inv.manifest_pin)&&pinEq(H.pin(i.original_a0_manifest_text),i.original_a0_manifest_observed_pin)&&pinEq(H.pin(i.original_a0_manifest_text),m.diagnostic14_preparation.original_a0_manifest));
add("original_manifest_actual_json",eq(JSON.parse(i.original_a0_manifest_text),i.original_a0_manifest));
add("inventory_authority",inv.source_commit===archive&&inv.source_packet_tree==="2053a56e85d957783bd5414b32eb0fe3728a6715"&&inv.source_prefix==="research/checkpoints/direct196-5c8c/root172/a0ReceiverPacket");
add("actual_packet_tree",i.source_tree.sha===inv.source_packet_tree&&i.source_tree.truncated===false);
add("inventory_exact24",inv.entries.length===24&&new Set(inv.entries.map(x=>x.name)).size===24&&inv.input_count===24);
add("inventory_exact_bytes",inv.entries.reduce((s,x)=>s+x.pin.bytes,0)===3270655&&inv.total_bytes===3270655);
add("original_manifest23literal",eq(inv.entries.filter(x=>x.name!=="MANIFEST.json").map(({name,mode,pin})=>({name,mode,pin})),i.original_a0_manifest.files));
for(const row of inv.entries){const archived=["MANIFEST.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json"].includes(row.name)?row.name+".txt":row.name;const e=i.source_tree.tree.find(x=>x.path===archived);add("source_alias:"+row.name,row.stored_path===inv.source_prefix+"/"+archived);add("source_actual_tree:"+row.name,!!e&&e.type==="blob"&&e.mode===row.mode&&e.mode==="100644"&&e.sha===row.pin.git_blob&&e.size===row.pin.bytes);add("source_text_bounds:"+row.name,Number.isInteger(row.pin.bytes)&&row.pin.bytes>=0&&row.pin.bytes<=2*1024**2&&/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256));}
add("manifest_self_row",pinEq(inv.entries.find(x=>x.name==="MANIFEST.json").pin,H.pin(i.original_a0_manifest_text)));
const ancestry=i.original_m203_ancestry;add("original_m203_ancestor",ancestry.status==="ahead"&&ancestry.ahead_by===45&&ancestry.behind_by===0&&ancestry.merge_base_commit.sha==="01d0d35da774b830313f7a4b0f15cb5c2c220a06");
add("original_m203_exact_root172",ancestry.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/compare/01d0d35da774b830313f7a4b0f15cb5c2c220a06..."+archive&&i.actual_source_commit.sha===archive&&i.actual_source_commit.tree.sha==="ff779f5456165a24f2607b7c99fc6ed2ab6389f4");
add("no_archive_tree_merge",i.actual_compare.files.length===5&&!i.actual_compare.files.some(x=>x.filename.startsWith("research/checkpoints/direct196-5c8c/root172/")));
add("depth14_firstparent",m.checkout_depth_binding.direct_successor_minimum_depth===14&&m.checkout_depth_binding.actual_commits_oldest_first.length===13&&m.checkout_depth_binding.actual_commits_oldest_first.at(-1)===base&&i.selected.workflow.includes("fetch-depth: 14"));
const policy=m.reviewed_policy_changes["tools/audit_checkpoints.py"];add("policy_original_current_distinct",policy.original.git_blob==="0a63d61147b036cd45114cb4a88f05101e750d63"&&policy.original_base_commit==="7feadee7413e13b89e1b0fdcb0c8e2247c650328"&&policy.current_base.git_blob==="7369703abba747d41bd4f098297948c4630bbe83"&&eq(policy.current_base,policy.selected));
const caller=i.selected.caller;const tokens={
outside_checkout:'not out.is_relative_to(root)',
no_original_overwrite:'not out.exists() and not out.is_symlink()',
new_write_only:'path.open("xb")',
whole_write_readback:'regular(path, max(MAX_FILE_BYTES, MAX_LOG_BYTES)) == raw',
actual_source_object:'preparation.check_object(root, SOURCE_COMMIT + "^{commit}")',
actual_source_root_tree:'== SOURCE_TREE',
actual_packet_tree:'"040000 tree " + PACKET_TREE',
actual_tree_api:'evidence.lookup(root, SOURCE_COMMIT, row["stored_path"])',
actual_tree_return:'== (row["mode"], row["pin"]["git_blob"])',
actual_whole_text:'identity(raw) == row["pin"]',
strict_utf8:'raw.decode("utf-8", errors="strict")',
same_original_preparer:'str(packet / "prepare_receiver.py")',
same_manifest_hash:'"--manifest-sha256", MANIFEST_PIN["sha256"]',
disabled_config:'config["enabled"] is False and config["task"] is None',
null_current_review:'config["current_control_review_pin"] is None',
bounded_process:'timeout=180, check=False',
actual_result_file:'out / "stage/evidence/PREPARATION.json"',
actual_log_file:'out / "stage/evidence/PREPARATION_TESTS.log"',
actual_original_status:'value["status"] == "PASS_PURE_PREPARATION_UNACTIVATED"',
actual_zero_exit:'value["test_exit_code"] == 0',
actual_log_pin:'value["test_output_pin"] == identity(tests_raw)',
actual_nine:'== [b"9"]',
actual_ok:'== [b"OK"]',
post_execution_rehash:'identity(regular(packet / row["name"], MAX_FILE_BYTES)) == row["pin"]',
staged_config_literal:'== config, "Original staged configuration must remain exactly unactivated"',
no_false_entry_status:'ORIGINAL_PREPARATION_STARTED_TEST_OUTCOME_PENDING',
producer_status_observed:'report["original_producer_status"] = value.get("status")',
producer_exit_observed:'report["original_test_exit_code"] = value.get("test_exit_code")',
preserve_fail_status:'report["status"] = "FAILED_PURE_PREPARATION"',
diagnostic_native_false:'and activation.get("diagnostic_only") is True'
};for(const[k,t]of Object.entries(tokens))add("caller_control:"+k,caller.includes(t));
add("no_token_environment",!caller.includes('"GITHUB_TOKEN"')&&!caller.includes('"GH_TOKEN"')&&!caller.includes("os.environ.copy()"));
add("helper_actual_API",i.original_git_helper.includes("def lookup(root, commit, path):")&&i.original_git_helper.includes("return mode, blob"));
add("original_a0_scope",inv.provider_count===124&&inv.target_count===1&&["native_actions","provider_downloads","provider_builds","provider_replays"].every(k=>inv[k]===0));
add("test_before_metadata",i.selected.maintenance.indexOf('("a0-original-nine-pure-tests"')<i.selected.maintenance.indexOf('("closed-provider-ref-tests"'));
add("original_failure_retained",m.preserved_run13.run===52854798857&&m.preserved_run13.git_exit===128&&i.original_run13_custody.actual_results.failure.git_exit===128&&i.original_run13_custody.actual_results.original12_gates==="NOT_RUN");
add("native_execution_unclaimed",m.diagnostic14_preparation.a0_status==="NOT_RUN_UNACTIVATED_PURE_PREPARATION_ONLY"&&m.diagnostic14_preparation.native_hard_disabled===true);
return {schema:"p196.diagnostic14.root-distinct-review-checks.v1",candidate,tree,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Actual pure JavaScript source, exact bytes, immutable Git metadata and whole inverse checks only. Candidate Python, original9 tests, Git advertised-history availability and native remain NOT_RUN; no ref mutation."};
}