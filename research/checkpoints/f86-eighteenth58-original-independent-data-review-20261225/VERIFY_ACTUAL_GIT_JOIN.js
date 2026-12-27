"use strict";
function verifyEighteenthActualGitJoin(I,H){
 const checks=[],same=(a,b)=>H.canon(a)===H.canon(b),ck=(name,passed)=>checks.push({name,passed:!!passed}),R=I.report,C=I.custody_tree,A=I.active_tree,cb=Object.fromEntries(C.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),ab=Object.fromEntries(A.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),db=Object.fromEntries(I.disabled_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("custody_exact_four_parents",I.custody_raw.sha==="e48bb97cb258188291ec7fc0ca1c70918d2192f9"&&I.custody_raw.tree.sha==="2b3fee859c113198e9c5eed15c8295d4da0e5d0f"&&same(I.custody_raw.parents.map(x=>x.sha),["5612974443bd9191dcbc5f43bc05e3c87a273f20","a54daaf7a6e881b8a67867ac3dac4729c051a347","b0eb2f1e308970b2b295c200a3d33de019c7e21b","3604b7aaad9df5795280cf369838378b9b8c1c80"]));
 ck("custody_tree24_complete",C.sha==="539c836728def675788272558e102ab1df8cb010"&&C.truncated===false&&Object.keys(cb).length===24);
 ck("custody_exact24_additions",I.custody_delta.length===24&&I.custody_delta.every(x=>x.status==="added"&&x.filename.startsWith(I.custody_root+"/")&&cb[x.filename.slice(I.custody_root.length+1)]?.sha===x.sha));
 ck("active_exact_genuine_parent",I.active_raw.sha===R.actual.head&&I.active_raw.tree.sha==="0af4a7018306653ed09a321a80cb75aa617da1cd"&&same(I.active_raw.parents.map(x=>x.sha),["b22d60e9d99faf365c398d714c27ced2e4930f53"]));
 ck("active_complete_packet3373",A.sha==="1674a4b75ca961547330a4408e3d18c21d5d7263"&&A.truncated===false&&Object.keys(ab).length===3373&&same(Object.keys(ab).sort(),Object.keys(db).sort()));
 const changed=Object.keys(ab).filter(p=>ab[p].sha!==db[p].sha||ab[p].size!==db[p].size||ab[p].mode!==db[p].mode).sort();
 ck("active_only_two_permitted_replacements",same(changed,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"]));
 ck("active_saved_pins_and_genuine_control",ab["gate_pins.json"].sha===cb["active_gate/gate_pins.json"].sha&&ab["INDEPENDENT_CONTROL_REVIEW.json"].sha===cb["active_gate/INDEPENDENT_CONTROL_REVIEW.json"].sha);
 for(const x of I.text_readbacks)ck("custody_complete_text:"+x.path,cb[x.path]?.sha===x.git_blob_sha1&&cb[x.path]?.size===x.bytes&&cb[x.path]?.mode===x.mode);
 ck("all23_text_paths_covered",I.text_readbacks.length===23&&new Set(I.text_readbacks.map(x=>x.path)).size===23);
 for(const x of R.projection.files){const p="selected_originals/"+x.path;ck("decoded_original_physical_leaf:"+p,cb[p]?.sha===x.git_blob_sha1&&cb[p]?.size===x.bytes&&cb[p]?.mode==="100644");}
 ck("object_whole_recovered_not_fetched",R.new_object.bytes===8725072&&R.new_object.sha256==="7a0acc21bc0a073102f3e4aa07975d5467702081d188ff696831d50747422411"&&R.new_object.git_blob_sha1==="a4d8337cf3f6da712fdadad1b9d1af91a48ee42a"&&R.new_object.crc32==="fa1ea61a"&&R.new_object.original_zip_mode_raw===33188&&R.new_object.original_permission_mode===420&&I.direct_binary_Git_requests===0);
 ck("single_actual_DATA_invocation",I.invocation.invocations===1&&I.invocation.frozen_checker_sha256==="0ab78098d7f49dab8759d371cc9cbf6aff389cfcea4572050b3c6c72ea96df36"&&R.status==="PASS_EIGHTEENTH58_ORIGINAL_DATA_FOR_ROOT_ADMISSION_REVIEW"&&R.check_count===12254&&R.failed.length===0);
 ck("actual_phase_no_admission",I.invocation.phase==="ACTUAL_ORIGINAL_DATA_VERIFICATION"&&R.native_acceptance===false&&R.archive_full_inflation_claimed===false&&R.original_endpoint_requests===0);
 return{schema:1,status:checks.every(x=>x.passed)?"PASS_ACTUAL_EIGHTEENTH_CUSTODY_GIT_JOIN":"FAIL_ACTUAL_EIGHTEENTH_CUSTODY_GIT_JOIN",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,whole_binary_recovered_from_saved_log:true,direct_binary_Git_requests:0,original_provider_requests:0,native_acceptance:false};
}
