"use strict";
function verifyTwentiethCaseFinalizedContext(files,H){
 const records=[],ck=(id,pass)=>records.push({id,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),read=p=>{if(typeof files[p]!=="string")throw Error("missing exact DATA "+p);return files[p];},json=p=>JSON.parse(read(p)),J=x=>JSON.stringify(x,null,2)+"\n";
 const recipe=json("CURRENT_CONTEXT_INPUT_RECIPE.json");
 for(const r of recipe.inputs){const p=H.fingerprint(read(r.path));ck("whole_"+r.path,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1);}
 const b=json("CONTEXT_BINDING.json"),g=json("ACTUAL_GIT_EVIDENCE.json"),delta=json("PIN_FINALIZATION_DELTA.json"),old=json("prepared/gate_pins.json"),now=json("finalized/gate_pins.json"),review=json("finalized/INDEPENDENT_CONTROL_REVIEW.json"),req=json("prepared/CONTROL_REVIEW_REQUIREMENTS.json"),pres=json("prepared/BASELINE59_PRESERVATION.json"),raw=g.raw_finalized_commit,tree=g.raw_finalized_packet;
 ck("exact_preparation_remains_frozen",b.twentieth_preparation.commit==="71de5542ca77ad63a2b02209901631d47ef8ca0a"&&b.twentieth_preparation.readback==="1e2f972317efcb1880c84f01c3b695328b46e5fe"&&b.twentieth_preparation.source_controller_workflow_unchanged===true);
 ck("actual_finalized_head_tree_parent",raw.sha==="d115e80eb59ea19bcaf54b9acd0de6490143a257"&&raw.tree.sha==="4e8b573910f0342eb26a76f8a7f1586ab313b5d3"&&raw.parents.length===1&&raw.parents[0].sha==="c321ccebab63efcba54c352ef7743e0c1127a60f");
 ck("actual_packet_identity",tree.sha==="d49651a5cca7a9e45214344b76ceb9e24e0a4557"&&tree.truncated===false);
 let expectedTree=raw.tree.sha;for(const [i,r] of g.actual_head_path_spine.entries()){ck("actual_path_spine_"+i,r.parent_tree===expectedTree&&r.entry.type==="tree");expectedTree=r.entry.sha;}
 ck("three_level_packet_spine",g.actual_head_path_spine.length===3&&expectedTree===tree.sha);
 const expectedDiff=[{path:".github/workflows/research-f86-eighteenth-case-exclusion-native-20261225.yml",status:"added"},{path:"research/checkpoints/f86-eighteenth-case-exclusion-native-20261225/INDEPENDENT_CONTROL_REVIEW.json",status:"modified"},{path:"research/checkpoints/f86-eighteenth-case-exclusion-native-20261225/gate_pins.json",status:"modified"}];
 ck("exact_three_actual_finalization_changes",same(g.raw_finalization_compare.files.map(r=>({path:r.filename,status:r.status})).sort((x,y)=>x.path.localeCompare(y.path)),expectedDiff.sort((x,y)=>x.path.localeCompare(y.path))));
 const oldPin=H.fingerprint(read("prepared/gate_pins.json")),newPin=H.fingerprint(read("finalized/gate_pins.json")),reviewPin=H.fingerprint(read("finalized/INDEPENDENT_CONTROL_REVIEW.json"));
 ck("actual_new_pins_complete",newPin.bytes===749446&&newPin.sha256==="6bcf3a4b1df17bf519a8de684d3dd1f1c25e98e5c8f0c21d989827899ab9da39"&&newPin.git_blob_sha1==="62b39f58bab763cc2417cd394c64463e9d76297f");
 ck("actual_genuine_review_complete",reviewPin.bytes===776320&&reviewPin.sha256==="30c0ec9c77738fce29a5c4eaa761fed85faa3fb38ac05fef23558aba9673f450"&&reviewPin.git_blob_sha1==="118353e39aba80e90bdc4cf037a5eb579b57d992");
 ck("actual_workflow_complete",H.fingerprint(read("finalized/WORKFLOW.yml")).bytes===17644&&H.fingerprint(read("finalized/WORKFLOW.yml")).sha256==="e7a1054e55342160673bc6547d7daa84c0bb7fac710ab55da25433b3df154825");
 ck("four_pin_changes_only",delta.groups.length===4&&same(delta.groups.map(r=>r.keys),[["enabled"],["control_review","sha256"],["activation_blockers"],["files","INDEPENDENT_CONTROL_REVIEW.json"]]));
 const set=(o,ks,v)=>{let p=o;for(const k of ks.slice(0,-1))p=p[k];p[ks.at(-1)]=v;};
 const get=(o,ks)=>ks.reduce((v,k)=>v[k],o);
 const fwd=JSON.parse(read("prepared/gate_pins.json"));for(const [i,r] of delta.groups.entries()){ck("pin_before_"+i,same(get(fwd,r.keys),r.before));set(fwd,r.keys,r.after);}
 ck("whole_pins_forward_exact",J(fwd)===read("finalized/gate_pins.json"));
 for(const [i,r] of [...delta.groups].reverse().entries()){ck("pin_after_"+i,same(get(fwd,r.keys),r.after));set(fwd,r.keys,r.before);}
 ck("whole_pins_inverse_exact",J(fwd)===read("prepared/gate_pins.json"));
 ck("enabled_only_at_finalized_Case_layer",old.enabled===false&&now.enabled===true&&same(now.activation_blockers,[]));
 ck("operative_genuine_review_descriptors",now.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&now.control_review.sha256===reviewPin.sha256&&now.files["INDEPENDENT_CONTROL_REVIEW.json"]===reviewPin.sha256);
 const rows=pres.rows.map(r=>r.path==="gate_pins.json"?{path:r.path,...newPin}:r.path==="INDEPENDENT_CONTROL_REVIEW.json"?{path:r.path,...reviewPin}:r),expected=new Map(rows.map(r=>[r.path,r])),leaves=tree.tree.filter(r=>r.type==="blob");
 ck("all3644_current_file_identities",rows.length===3644&&leaves.length===3644&&leaves.every(r=>{const e=expected.get(r.path);return e&&e.bytes===r.size&&e.mode===r.mode&&e.git_blob_sha1===r.sha;}));
 ck("complete_current_packet_reconstructed",H.buildGitTree(rows,H).sha===tree.sha);
 ck("complete_original_disabled_packet_bound",pres.prepared_candidate==="37d2becedd6edf10264de8d01178f8a08c0bff0a"&&H.buildGitTree(pres.rows,H).sha==="f797a8e07a9e52def5eb61b5f80e5f8712f76a30");
 ck("all3642_other_file_records_unchanged",rows.filter(r=>!["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(r.path)).every(r=>same(r,pres.rows.find(o=>o.path===r.path)))&&b.unchanged_packet_file_count===3642);
 ck("current_case_controller_unchanged",expected.get("run_gate.py").sha256==="4003bdcecb1f01971d09f45d6deb262db1e785f1959ea9f55689070f88095a68");
 ck("current_case_workflow_unchanged",expected.get("WORKFLOW.yml").sha256===H.fingerprint(read("finalized/WORKFLOW.yml")).sha256);
 ck("all3643_operative_pins",Object.keys(now.files).length===3643&&rows.every(r=>r.path==="gate_pins.json"||now.files[r.path]===r.sha256));
 ck("genuine_control_scope_limits",review.status==="PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&same(review.approved_scope,now.new_scope)&&same(review.approved_limits,now.limits));
 ck("genuine_whole_code_map",same(review.approved_code_sha256,req.approved_code_sha256)&&Object.keys(review.approved_code_sha256).length===10);
 ck("genuine_immutable_map",same(review.approved_immutable_input_sha256,Object.fromEntries(Object.entries(now.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json")))&&Object.keys(review.approved_immutable_input_sha256).length===3642);
 ck("genuine_workflow_handoff",review.approved_workflow_sha256===now.files["WORKFLOW.yml"]&&review.approved_input_handoff_sha256===now.files["ACCEPTED59_HANDOFF.json"]);
 ck("genuine_review_is_not_native_admission",review.native_acceptance===null&&review.new_object===null&&review.activation_performed===false);
 ck("same59_only_current_accepted_context",b.currently_accepted_input_count===59&&same(now.new_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3})&&b.prospective_Twentieth_scope.accepted_inputs===60);
 for(const k of ["actual_Case_run","actual_Case_job","actual_Case_object","actual_Case_Root_admission"])ck("still_unknown_"+k,b[k]===null);
 ck("no_accepted60_manifest_or_activation_inference",b.accepted60_manifest_present===false&&b.activation_by_this_lane===false&&b.finalized_Case59.activation_observed===false);
 ck("no_execution_or_original_action",b.native_execution===0&&b.original_endpoint_requests===0&&b.ref_changes===0);
 return {schema:1,status:records.every(r=>r.pass)?"PASS_BOUNDED_TWENTIETH60_CASE59_FINALIZED_CONTEXT":"FAIL_BOUNDED_TWENTIETH60_CASE59_FINALIZED_CONTEXT",check_count:records.length,failed:records.filter(r=>!r.pass).length,records,execution:{pure_JavaScript_DATA:true,controller:0,helper:0,AST:0,Lean:0,model:0,original_endpoint_requests:0,ref_actions:0},qualification:"This is an additive context join to a Root-finalized immutable head. It does not mutate the Twentieth preparation, launch Case59, or admit its as-yet unknown native object. Historical DATA suites are not reexecuted."};
}
