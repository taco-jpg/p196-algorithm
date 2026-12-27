/* Focused optional companion delta only; no previous host/component/native suite rerun. */
function verifyN4CompactCompanionDelta(input,U) {
 const checks=[],need=(c,s)=>{if(!c)throw Error("Companion delta: "+s);checks.push({check:s,status:"PASS"});};
 const ident=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const files={};
 for(const p of input.inverse.files){
   let b=p.before===null?"":p.before.body;
   if(p.before!==null){U.assertIdentity(ident(b),p.before.record);need(true,"complete before "+p.path);}
   U.assertIdentity(ident(p.after.body),p.after.record);need(true,"complete after "+p.path);
   for(const s of p.stages){need(b.slice(s.position_utf16,s.position_utf16+s.before.length)===s.before,"exact positioned forward "+s.label);b=b.slice(0,s.position_utf16)+s.after+b.slice(s.position_utf16+s.before.length);}
   need(b===p.after.body,"whole forward "+p.path);
   for(const s of p.stages.slice().reverse()){need(b.slice(s.position_utf16,s.position_utf16+s.after.length)===s.after,"exact positioned inverse "+s.label);b=b.slice(0,s.position_utf16)+s.before+b.slice(s.position_utf16+s.after.length);}
   need(b===(p.before===null?"":p.before.body),"whole inverse "+p.path);files[p.path]=p.after;
 }
 const d=input.directory,selector=files[d+"/compact_companion.py"].body,wf=files[d+"/workflow.inactive.yml"].body,activation=JSON.parse(files[d+"/run-activation.json"].body);
 for(const[k,v]of Object.entries(input.unchanged)){U.assertIdentity(ident(v.body),v.record);need(true,"literal donor "+k);}
 const host=input.unchanged.host.body,spec=JSON.parse(input.unchanged.spec.body),component=input.unchanged.component.body;
 need(input.inverse.file_pairs===3&&input.inverse.creations===1&&input.inverse.changed===2&&input.inverse.stages===13&&input.inverse.positions===13,"three-file/thirteen-span delta including startup repair and optional job budget");
 need(input.unchanged.host.record.computed_git_blob==="f510460da9e85db9a31a61a0c7183eae51700035"&&input.unchanged.spec.record.computed_git_blob==="b7de3050e3af59d0a1e0d006a964f9cd7b006274","frozen current329 host/spec unchanged");
 need(input.unchanged.component.record.computed_git_blob==="a28b31b54072046def6b68ccf7a9bbf61a966e19"&&input.unchanged.scope.record.computed_git_blob==="03d79e54bf631bbcd67315577418bbf428cd5405","frozen retry component/scope unchanged");
 need(selector.includes(input.inverse.literal_donor.body)&&host.includes(input.inverse.literal_donor.body),"byte-exact verified-module loader donor");
 need(!selector.includes("TRANSPORT")&&!/^h = verified_module/m.test(selector),"unused undefined donor bootstrap removed");
 need(selector.includes('host = verified_module(HERE / "n4_spatial_host.py", HOST,')&&selector.includes("    h = host.h"),"only the authenticated frozen host supplies transport APIs");
 const oldwf=input.inverse.files.find(p=>p.path===d+"/workflow.inactive.yml").before.body;
 const delta=input.inverse.files.find(p=>p.path===d+"/workflow.inactive.yml").stages;
 need(delta.length===6&&delta[0].before.endsWith("n4_spatial_host.py preflight\n")&&delta[1].before===""&&delta.slice(2).every(x=>x.before.length===40&&x.after.length===40),"preflight addon pin, optional append and exact correction propagation");
 const primaryMarker="      - name: Upload complete primary custody";
 const oldPrimary=oldwf.slice(oldwf.indexOf(primaryMarker));
 need(wf.slice(wf.indexOf(primaryMarker),wf.indexOf("      - name: Select bounded companion")).trimEnd()===oldPrimary.trimEnd(),"ordinary complete primary upload remains literal");
 need(wf.includes("if: \u0024{{ always() && steps.primary.outcome == 'success' }}"),"selector only after successful primary upload");
 need(wf.includes("if: \u0024{{ always() && steps.primary.outcome == 'success' && steps.compact.outputs.selected == 'true' }}"),"companion upload only after complete selection");
 need((wf.match(/continue-on-error: true/g)||[]).length===2&&(wf.match(/timeout-minutes: 5/g)||[]).length===2,"both optional steps bounded5min and nonblocking");
 need(wf.includes("name: n4-spatial-compact329-")&&wf.includes("name: n4-spatial-retained329-"),"distinct companion and preserved primary artifact names");
 need((wf.match(/include-hidden-files: true/g)||[]).length===2&&(wf.match(/compression-level: 0/g)||[]).length===2,"both complete uploads preserve hidden bytes");
 need(wf.includes("PRIMARY_ARTIFACT_ID: \u0024{{ steps.primary.outputs.artifact-id }}")&&wf.includes("PRIMARY_ARTIFACT_DIGEST: \u0024{{ steps.primary.outputs.artifact-digest }}"),"primary action identity recorded without provider request");
 const selectorPin=files[d+"/compact_companion.py"].record.computed_git_blob;
 need(wf.split(selectorPin).length-1===2,"exact selector identity checked before intake and before selection");
 const oldAct=JSON.parse(input.inverse.files.find(p=>p.path===d+"/run-activation.json").before.body),expectedAct={...oldAct,workflow_git_blob:files[d+"/workflow.inactive.yml"].record.computed_git_blob};
 need(equal(activation,expectedAct),"activation changes only workflow identity");
 need(["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>activation[k]===null),"activation controls remain NULL");
 need(activation.controller_git_blob===input.unchanged.host.record.computed_git_blob&&activation.spec_git_blob===input.unchanged.spec.record.computed_git_blob,"no controller/spec repin");
 need(selector.includes("MAX_SELECTED_BYTES = 1610612736")&&selector.includes("MAX_FILES = 1024")&&selector.includes("MAX_WALL_SECONDS = 240"),"1.5GiB/1024-files/240s selector bounds");
 need(selector.includes('host.expected_record(jobs_record, files[jobs_name], "original job metadata for optional deadline")')&&selector.includes('datetime.fromisoformat(job_meta["started_at"].replace("Z", "+00:00"))')&&selector.includes("3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60"),"optional steps reserve upload time inside unchanged60-minute job");
 need(selector.includes('PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")'),"exact full current evidence/context/source prefix set");
 need(selector.includes('name == spec["paths"]["compact_archive"] or name.startswith(PREFIXES)'),"whole exact prefix selection without truncation");
 need(selector.includes('spec["paths"]["archive"] not in selected_names')&&selector.includes('spec["paths"]["partial"] not in selected_names'),"whole current329 and partial archive excluded");
 need(selector.includes('len(selected_names) + 2 <= MAX_FILES')&&selector.includes('total + len(raw) <= MAX_SELECTED_BYTES'),"count and byte caps include both original binding and new manifest");
 need(selector.includes('selected[root_prefix + spec["paths"]["binding"]] = binding_record'),"complete raw primary binding included");
 need(selector.includes('"complete_artifact_regular_files": len(selected) + 1')&&selector.includes('"regular_files_including_manifest": len(selected) + 1'),"complete companion count includes manifest");
 need(selector.includes('host.expected_record(record, files[name]')&&selector.includes('host.file_record(path, files[name]["bytes"], tick=remaining)'),"each selected regular file hashed against complete primary binding");
 need(selector.includes('host.expected_record(final_binding, binding_record')&&selector.includes('host.file_record(binding_path, binding_record["bytes"], tick=remaining)'),"primary binding unchanged through selection");
 need(selector.includes('re.fullmatch("[A-Za-z0-9_.@/-]+", name)')&&selector.includes('host.safe_relative(name)'),"literal paths cannot become glob/traversal/upload directives");
 need(selector.includes('binding["schema"] == "p196-n4-spatial-retained329-complete-custody-v1"')&&selector.includes('binding["status"] == "COMPLETE_OUTPUT_INVENTORY"'),"exact completed primary collector schema");
 for(const field of ["source_commit","run_id","attempt","request_counts_known","request_counts","custody_errors","unverified_diagnostic_files","fallback_upload_paths","parent_current329_artifact","whole_current329_member","whole_current329_verified","retained_compact320_member","retained_compact320_verified","historical_compact320_artifact","native_acceptance_claimed_by_collector","collector_provider_requests","collector_native_processes","selected_scope","files","copied_files","observed_attempt","observed_fresh2_acceptance"]){
   need(host.includes('"'+field+'":'),"real original producer key "+field);
 }
 need(selector.includes('binding["custody_errors"] == []')&&selector.includes('binding["unverified_diagnostic_files"] == {}')&&selector.includes('binding["fallback_upload_paths"] == []'),"no incomplete/unverified custody becomes companion");
 need(selector.includes('validation["status"] == "WHOLE329_ALL_BOUND_MEMBERS_AND_CARRIED326_COMPACT320_AUTHENTICATED"')&&selector.includes('validation["current329_native_outputs_installed"] == 0'),"genuine byte-validated current329 authority precedes selection");
 need(selector.includes('compact_record["bytes"] == spec["compact_parent"]["artifact"]["bytes"]')&&selector.includes('compact_record["sha256"] == spec["compact_parent"]["artifact"]["sha256"]'),"unchanged exact compact320 identity");
 need(selector.includes('host.expected_record(files[name], expected, "original source snapshot " + path)'),"all current source snapshots authenticated");
 need(selector.includes('result["job_id"] == job["job_id"]')&&selector.includes('all(result[k] == source[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))'),"actual source/base/run/job/attempt preserved");
 need(selector.includes('success or result["status"] == "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"')&&selector.includes('result["failure"] is not None'),"original failure branch is explicit");
 need(selector.includes('attempt["status"] == result["status"] == acceptance["status"]')&&selector.includes('result["failure"] is None and result["native_failure"] is None'),"reported success retains both original attempt and acceptance");
 need(component.includes('"schema": "p196-compact25-two-fresh-attempt-v1"')&&component.includes('"schema": "p196-compact25-two-fresh-scoped-acceptance-v1"'),"literal component optional-receipt schemas");
 need(selector.includes('"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"')&&selector.includes('"HOST_FAILED; retained original receipts do not override that outcome"'),"success/failure qualification never adds native admission");
 need(selector.includes('"native_acceptance_claimed_by_selector": False')&&selector.includes('"native_acceptance": False'),"manifest and console deny selector native authority");
 need(selector.includes('"provider_requests": 0')&&selector.includes('"native_processes": 0')&&!/\.(?:acquire|current_job|run|execute_component)\(/.test(selector),"no new acquisition or native controller invocation");
 need(!/\b(?:subprocess|urlopen|urllib|requests)\b/.test(selector)&&!/\bos\.(?:rename|link|replace)\(/.test(selector),"no network, subprocess, copy or hardlink API");
 need(selector.includes('COMPANION_DIRECTORY = "p196-n4-spatial-retained329-companion"')&&selector.includes('companion = tmp / COMPANION_DIRECTORY')&&selector.includes('manifest_path = companion / "selection.json"'),"new manifest outside bound primary output");
 need(selector.includes('physical.append(str(path))')&&selector.includes('physical.append(str(binding_path))')&&selector.includes('physical.append(str(manifest_path))'),"upload existing exact paths and manifest without file duplication");
 need(selector.includes('step_outputs({"selected": "true", "paths": result["paths"]})')&&selector.includes('step_outputs({"selected": "false"})'),"complete multiline selection or honest omission");
 need(selector.includes('"status": "COMPANION_OMITTED"')&&selector.includes('"native_acceptance_changed": False'),"missing/oversize/deadline omission leaves original outcome intact");
 need(selector.includes('"manifest_record": manifest_record')&&selector.includes('"total_bytes_including_manifest": total + len(raw)')&&selector.includes('print("N4_SPATIAL329_COMPACT "'),"console emits exact whole manifest hash/count/bytes");
 need(selector.includes('"archive_bytes": None')&&selector.includes('"authority": "Original successful upload-artifact action outputs"'),"no guessed future primary archive size");
 need(input.old_suite_reproductions===0&&input.native_actions===0&&input.provider_requests===0,"focused addon checks only");
 return {schema:"p196-n4-spatial-retained329-compact-addon-source-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,
 selected:{selector:files[d+"/compact_companion.py"].record,workflow:files[d+"/workflow.inactive.yml"].record,activation:files[d+"/run-activation.json"].record},
 caps:{selected_bytes:1610612736,selected_files:1024,selector_seconds:240,selector_step_minutes:5,upload_minutes:5},
 qualification:"Pure-JS source/inverse/interface checks only. No selector, host, Python, native or provider execution. No prior author162/component suite rerun. Future actual selection/artifact/native outcome remains unknown."};
}
