"use strict";
function verifyCase59ActiveInputBinding(files,H) {
 const checks=[],same=(a,b)=>H.canon(a)===H.canon(b),add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pin=H.fingerprint(files["ACTIVE_GATE_PINS.json"]),active=JSON.parse(files["ACTIVE_GATE_PINS.json"]),base=JSON.parse(files["preparation/reference/gate_pins.json"]);
 const raw=JSON.parse(files["ACTUAL_FINALIZATION_COMMIT.json"]),normal=JSON.parse(files["ACTUAL_FINALIZATION_METADATA.json"]),tree=JSON.parse(files["ACTUAL_ACTIVE_PACKET_TREE.json"]),prior=JSON.parse(files["REVIEWED_PACKET_TREE.json"]);
 const receipt=JSON.parse(files["preparation/authority/INDEPENDENT_CONTROL_REVIEW.json"]),context=JSON.parse(files["preparation/CONTEXT.json"]),template=JSON.parse(files["ROOT_INPUT_TEMPLATE.json"]),handoff=JSON.parse(files["ROOT_IDENTITY_HANDOFF.json"]);
 const root="research/checkpoints/f86-eighteenth-case-exclusion-native-20261225",head="d115e80eb59ea19bcaf54b9acd0de6490143a257";
 add("raw.exact_head",raw.sha===head);
 add("raw.exact_tree",raw.tree.sha==="4e8b573910f0342eb26a76f8a7f1586ab313b5d3");
 add("raw.sole_genuine_control_parent",same(raw.parents.map(p=>p.sha),["c321ccebab63efcba54c352ef7743e0c1127a60f"]));
 add("normal.exact_head_and_parent",normal.sha===head&&same(normal.parents.map(p=>p.sha),raw.parents.map(p=>p.sha)));
 add("pins.whole_UTF8_identity",pin.bytes===749446&&pin.sha256==="6bcf3a4b1df17bf519a8de684d3dd1f1c25e98e5c8f0c21d989827899ab9da39"&&pin.git_blob_sha1==="62b39f58bab763cc2417cd394c64463e9d76297f");
 const normalized=JSON.parse(JSON.stringify(active));
 normalized.enabled=base.enabled;normalized.activation_blockers=base.activation_blockers;normalized.control_review=base.control_review;normalized.files["INDEPENDENT_CONTROL_REVIEW.json"]=base.files["INDEPENDENT_CONTROL_REVIEW.json"];
 add("pins.exact_permitted_finalization_inverse",same(normalized,base));
 add("pins.enabled_with_empty_blockers",active.enabled===true&&same(active.activation_blockers,[]));
 const reviewPin=H.fingerprint(files["preparation/authority/INDEPENDENT_CONTROL_REVIEW.json"]);
 add("review.genuine_complete_identity",reviewPin.bytes===776320&&reviewPin.sha256==="30c0ec9c77738fce29a5c4eaa761fed85faa3fb38ac05fef23558aba9673f450"&&reviewPin.git_blob_sha1==="118353e39aba80e90bdc4cf037a5eb579b57d992");
 add("review.strict_current_descriptor",same(active.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:reviewPin.sha256})&&active.files["INDEPENDENT_CONTROL_REVIEW.json"]===reviewPin.sha256);
 add("review.current_status",receipt.status==="PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE");
 add("review.current_candidate",receipt.candidate.commit==="37d2becedd6edf10264de8d01178f8a08c0bff0a");
 add("tree.complete",tree.truncated===false&&Array.isArray(tree.tree));
 add("tree.actual_packet_identity",tree.sha==="d49651a5cca7a9e45214344b76ceb9e24e0a4557");
 const leaves=tree.tree.filter(r=>r.type==="blob"),old=prior.tree.filter(r=>r.type==="blob"),oldMap=new Map(old.map(r=>[r.path,r]));
 add("tree.full_leaf_counts",leaves.length===3644&&old.length===3644&&tree.tree.length===4397);
 add("tree.unique_leaf_paths",new Set(leaves.map(r=>r.path)).size===3644&&oldMap.size===3644);
 const expectedChanges={"gate_pins.json":pin,"INDEPENDENT_CONTROL_REVIEW.json":reviewPin};
 const mismatches=[],changes=[];
 for(const row of leaves){const previous=oldMap.get(row.path),expected=expectedChanges[row.path];
  if(!previous){mismatches.push({path:row.path,reason:"absent_from_reviewed_packet"});continue;}
  if(row.sha!==previous.sha||row.mode!==previous.mode||row.size!==previous.size)changes.push(row.path);
  const want=expected?{sha:expected.git_blob_sha1,mode:"100644",size:expected.bytes}:previous;
  if(row.sha!==want.sha||row.mode!==want.mode||row.size!==want.size)mismatches.push({path:row.path,reason:"mode_size_blob_mismatch"});
 }
 add("tree.all3644_exact_current_bindings",mismatches.length===0,{mismatches,changed_paths:changes});
 add("tree.only_two_packet_replacements",same(changes.sort(),Object.keys(expectedChanges).sort()));
 const rebuilt=H.buildGitTree(leaves.map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha})),H);
 add("tree.recomputed_root",rebuilt.sha===tree.sha);
 const subtreeMap=new Map(rebuilt.trees.map(r=>[r.path,r.sha]));
 add("tree.every_actual_subtree",tree.tree.filter(r=>r.type==="tree").every(r=>subtreeMap.get(r.path)===r.sha));
 const wantedChanges=[
 {filename:".github/workflows/research-f86-eighteenth-case-exclusion-native-20261225.yml",status:"added",sha:"be76f9d246848b25dad2ee7fd74df5da5efdc5ad"},
 {filename:root+"/INDEPENDENT_CONTROL_REVIEW.json",status:"modified",sha:reviewPin.git_blob_sha1},
 {filename:root+"/gate_pins.json",status:"modified",sha:pin.git_blob_sha1}];
 add("commit.exact_three_changed_paths",same(normal.files.map(f=>({filename:f.filename,status:f.status,sha:f.sha})).sort((a,b)=>a.filename.localeCompare(b.filename)),wantedChanges.sort((a,b)=>a.filename.localeCompare(b.filename))));
 add("workflow.installed_whole_identity_matches_reviewed",oldMap.get("WORKFLOW.yml").sha===wantedChanges.find(f=>f.filename.startsWith(".github/")).sha);
 add("scope.unchanged59_1_1_3",same(context.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3})&&same(active.new_scope,base.new_scope));
 add("context.historical_actual_nulls_retained",Object.values(context.actual).every(v=>v===null));
 add("context.historical_activation_null_retained",context.authority.activation===null);
 add("verifier.unchanged_frozen_identity",H.fingerprint(files["preparation/VERIFY_CASE59_ORIGINAL.js"]).sha256==="8e7d4766ae0ee7f52ede65ea8dac7b5e31159d5652df4248bda4e66a2df3e43b");
 add("decoder.unchanged_reviewed_identity",H.fingerprint(files["preparation/COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 const ids={head,run_id:52072942298,job_id:161011695880,attempt:1,workflow_id:470011819};
 add("run.Root_supplied_identity_only",Object.entries(ids).every(([k,v])=>handoff.identity[k]===v&&template.actual[k]===v));
 add("run.metadata_and_results_remain_unknown",template.required_saved_originals.original_log===null&&template.required_saved_originals.run_metadata===null&&template.required_saved_originals.job_metadata===null&&template.actual.original_log_binding===null&&handoff.native_result===null&&handoff.new_object===null);
 add("run.active_pins_binding",same(template.actual.active_pins_binding,pin));
 add("run.control_binding",template.actual.control_review_binding.sha256===reviewPin.sha256&&template.control_review_commit==="c321ccebab63efcba54c352ef7743e0c1127a60f");
 add("phase.current_run_identified_not_original_review",template.phase==="ROOT_RUN_IDENTIFIED_AWAITING_COMPLETE_ORIGINAL_EVIDENCE"&&handoff.original_evidence_review_executed===false&&handoff.original_endpoint_requests_by_reviewer===0);
 const failed=checks.filter(c=>!c.pass);
 return {schema:1,status:failed.length?"REJECTED_ACTIVE_CASE59_INPUT_BINDING":"PASS_CASE59_ACTIVE_HEAD_INPUT_BINDING_AWAITING_ORIGINAL_EVIDENCE",check_count:checks.length,failed,checks,head,run_identity:ids,original_evidence_review_executed:false,native_acceptance:false,original_endpoint_requests:0,project_processes_executed:0};
}
