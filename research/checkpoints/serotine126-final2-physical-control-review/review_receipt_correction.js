function reviewFinal2Correction(input,H) {
 const checks=[];
 const check=(name,condition,detail={})=>{checks.push({name,passed:!!condition,detail});if(!condition)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const before='"old_source_object_files_unchanged":16',after='"old_source_object_files_unchanged":14';
 check("actual_corrected_controller_pin",eq(H.pin(input.current),input.expectedPin));
 check("actual_corrected_controller_git_blob",H.pin(input.current).git_blob_sha1===input.actualControllerGitBlob);
 check("exact_single_receipt_literal_forward",input.old.split(before).length===2&&input.old.replace(before,after)===input.current);
 check("exact_single_receipt_literal_inverse",input.current.split(after).length===2&&input.current.replace(after,before)===input.old);
 check("actual_fourteen_old_source_object_files",input.scope.old_module_count===7&&input.scope.selected_old_modules.length===7&&input.current.includes(after));
 check("cumulative_controller_count23",input.delta.controller_patch_count===23&&input.delta.controller_patches.length===23);
 check("original22_controller_patches_preserved",eq(input.delta.controller_patches.slice(0,22),input.oldDelta.controller_patches));
 check("workflow6_patches_unchanged",input.delta.workflow_patch_count===6&&eq(input.delta.workflow_patches,input.oldDelta.workflow_patches));
 for(const item of [["controller",input.baseline,input.current,input.delta.controller_patches],["workflow",input.baselineWorkflow,input.workflow,input.delta.workflow_patches]]){
  const [kind,base,target,patches]=item;let text=base;
  for(let i=0;i<patches.length;i++){const p=patches[i];check(kind+"_forward_occurrences_"+(i+1),text.split(p.before).length-1===p.count,{expected:p.count});text=text.split(p.before).join(p.after);}
  check(kind+"_whole_forward",text===target);
  for(let i=patches.length-1;i>=0;i--){const p=patches[i];check(kind+"_inverse_occurrences_"+(i+1),text.split(p.after).length-1===p.count,{expected:p.count});text=text.split(p.after).join(p.before);}
  check(kind+"_whole_inverse",text===base);
 }
 const blocks=(s,re)=>{const out={};const found=[...s.matchAll(re)];for(let i=0;i<found.length;i++)out[found[i][1]]=s.slice(found[i].index,i+1<found.length?found[i+1].index:s.length);return out;};
 const oldBlocks=blocks(input.old,/^(?:def|class)\s+([A-Za-z_]\w*)/gm),newBlocks=blocks(input.current,/^(?:def|class)\s+([A-Za-z_]\w*)/gm);
 check("same32_top_level_names",Object.keys(oldBlocks).length===32&&eq(Object.keys(oldBlocks),Object.keys(newBlocks)));
 const spans=[];
 for(const name of Object.keys(oldBlocks)){const same=oldBlocks[name]===newBlocks[name];check("correction_block_"+name,name==="NativeGate"?newBlocks[name]===oldBlocks[name].replace(before,after):same);spans.push({name,unchanged:same,before:H.pin(oldBlocks[name]),after:H.pin(newBlocks[name])});}
 const om=blocks(oldBlocks.NativeGate,/^    def\s+([A-Za-z_]\w*)/gm),nm=blocks(newBlocks.NativeGate,/^    def\s+([A-Za-z_]\w*)/gm);
 check("same7_native_methods",Object.keys(om).length===7&&eq(Object.keys(om),Object.keys(nm)));
 const methods=[];
 for(const name of Object.keys(om)){const same=om[name]===nm[name];check("correction_native_method_"+name,name==="execute"?nm[name]===om[name].replace(before,after):same);methods.push({name,unchanged:same,before:H.pin(om[name]),after:H.pin(nm[name])});}
 const expected=["CHECKPOINT.md","CONTROL_DELTA.json","READINESS.json","RECEIPT_COUNT_CORRECTION.json","RECEIPT_COUNT_CORRECTION_READBACK.json","RECEIPT_COUNT_CORRECTION_VALIDATION.json","check_receipt_count_correction.js","prepare_final2_physical_gate.py"].sort();
 const changed=input.compare.files.filter(x=>x.filename.startsWith(input.prefix+"/")).map(x=>x.filename.slice(input.prefix.length+1)).sort();
 check("actual_packet_exact_eight_path_delta",eq(expected,changed));
 check("other_changes_only_separate_q9_review_documents",input.compare.files.filter(x=>!x.filename.startsWith(input.prefix+"/")).every(x=>x.filename.startsWith("research/checkpoints/serotine95-q9-only-r2-independent-control-review/")));
 check("actual_compare_old_base_and_mergebase",input.compare.base_commit.sha===input.oldRef&&input.compare.merge_base_commit.sha===input.oldRef&&input.compare.status==="ahead");
 check("source_audit_reviews_workflow_scope_custody_unchanged",!changed.some(p=>p.startsWith("sources/")||p.startsWith("reviews/")||p.startsWith("original_")||["scope.json","SOURCE_MANIFEST.json","ADDITIONAL_INTAKES.json","DEPENDENCY_CLOSURE.json","CUSTODY_BINDING_DELTA.json","research-serotine95-final2-physical.yml.txt"].includes(p)));
 check("actual_corrected_commit_sole_parent_text_snapshot",input.commit.sha===input.ref&&input.commit.parents.length===1&&input.commit.parents[0].sha==="83136ab0a71c0a2e90455092f3c8cfa700e97a46");
 check("current_controller_delta_pin",input.delta.current.controller.sha256===H.pin(input.current).sha256&&input.delta.current.controller.bytes===H.pin(input.current).bytes&&input.delta.current.controller.git_blob===H.pin(input.current).git_blob_sha1);
 check("current_workflow_delta_pin",input.delta.current.workflow.sha256===H.pin(input.workflow).sha256&&input.delta.current.workflow.git_blob===H.pin(input.workflow).git_blob_sha1);
 check("source_snapshot_remains_actual8f70",input.scope.source_snapshot_commit==="8f70e56493f7bc6705bdbfbf07b3a74cb2dc33e7"&&input.delta.current.source_snapshot===input.scope.source_snapshot_commit);
 check("scope_counts_remain2_2_6_7",input.scope.new_module_count===2&&input.scope.new_endpoint_count===2&&input.scope.new_native_stage_count===6&&input.scope.old_module_count===7);
 check("genuine_unfrozen_activation_fields",input.scope.status==="UNFROZEN"&&input.scope.activation_base===null&&input.scope.root_control_review===null);
 check("no_old_native_work_or_synthetic_records",input.scope.old_builds===0&&input.scope.old_replays===0&&input.scope.new_tool_builds===0&&input.scope.new_trace_files===0&&input.scope.new_ledger_entries===0);
 check("readiness_pins_actual_corrected_controller",input.readiness.receipt_count_correction.controller.sha256===H.pin(input.current).sha256&&input.readiness.receipt_count_correction.controller.git_blob===H.pin(input.current).git_blob_sha1);
 check("readiness_retains_native_pending",input.readiness.new_native_acceptance===null&&input.readiness.new_objects===null&&input.readiness.activation_base===null&&input.readiness.root_control_review===null);
 check("readiness_all_seven_original_inputs_present",input.readiness.existing_original_inputs_bound===7&&input.readiness.pending_original_byte_inputs===0&&input.readiness.existing_archives_materialized===5&&input.readiness.all_required_archives_materialized===true);
 check("correction_document_exact_patch",input.correction.patch.before===before&&input.correction.patch.after===after&&input.correction.patch.occurrences===1&&input.correction.patch.zero_based_utf8_offset===H.utf8(input.old.slice(0,input.old.indexOf(before))).length);
 for(const f of input.receipt.files){const key=f.path.slice(input.prefix.length+1),a=input.fetchedFiles[key];check("actual_correction_document_pin_"+key,!!a&&f.bytes===H.pin(a.content).bytes&&f.sha256===H.pin(a.content).sha256&&f.git_blob_sha1===a.sha);}
 check("actual_receipt_pin",H.pin(input.receiptText).sha256==="054ac87ee5797549853cc049d3d283fc9a2f46a3cf844adc5c5c41fcdea3e235");
 check("documentary_checker_not_called_from_gate",!input.current.includes("check_receipt_count_correction")&&!input.workflow.includes("check_receipt_count_correction"));
 return {schema:"p196-independent-final2-receipt-correction-checks-v1",status:"PASS",reviewed_commit:input.ref,checks_total:checks.length,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,correction_top_level_spans:spans,correction_native_method_spans:methods,reviewer_native_calls:0,reviewer_payload_downloads:0,reviewer_original_validator_invocations:0,author_checker_executed_by_reviewer:false};
}
