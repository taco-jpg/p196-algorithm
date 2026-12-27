function checkGitIdentifierWidthCorrection(old,current,delta){
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b}),ok=(id,v)=>eq(id,Boolean(v),true);
 const allowedPrograms=["restore_inputs.py","run_first_official.py"];
 eq("scope/programs",Array.from(new Set(delta.operations.map(x=>x.path))).sort(),allowedPrograms.slice().sort());
 eq("scope/width_substitutions",delta.operations.filter(x=>x.before==="[0-9a-f]{87}").reduce((n,x)=>n+x.count,0),5);
 eq("scope/plan_pin_substitutions",delta.operations.filter(x=>x.path==="run_first_official.py"&&x.before===old["plan.json"].pin.sha256).reduce((n,x)=>n+x.count,0),1);
 for(const path of allowedPrograms){
  const edits=delta.operations.filter(x=>x.path===path);let forward=old[path].raw;
  for(let i=0;i<edits.length;i++){const e=edits[i];eq(path+"/edit"+i+"/occurrence_count",forward.split(e.before).length-1,e.count);ok(path+"/edit"+i+"/exact_positions",e.positions.every(p=>forward.slice(p,p+e.before.length)===e.before));forward=forward.split(e.before).join(e.after);}
  eq(path+"/forward_exact",forward,current[path].raw);
  let inverse=current[path].raw;
  for(const e of edits.slice().reverse())for(const p of e.positions.slice().reverse()){ok(path+"/inverse_position/"+p,inverse.slice(p,p+e.after.length)===e.after);inverse=inverse.slice(0,p)+e.before+inverse.slice(p+e.after.length);}
  eq(path+"/inverse_exact",inverse,old[path].raw);
  eq(path+"/byte_count_preserved",current[path].pin.bytes,old[path].pin.bytes);
  eq(path+"/no_87_width",current[path].raw.includes("[0-9a-f]{87}"),false);
  const oldD=JSON.parse(old["derivations/"+path+".json"].raw),newD=JSON.parse(current["derivations/"+path+".json"].raw);
  eq(path+"/old_derivation_prefix_retained",newD.edits.slice(0,oldD.edits.length),oldD.edits);
  eq(path+"/derivation_operations",newD.operations,oldD.operations+edits.length);
  eq(path+"/derivation_substitutions",newD.substitutions,oldD.substitutions+edits.reduce((n,x)=>n+x.count,0));
  eq(path+"/derivation_current_pin",newD.current,current[path].pin);
  eq(path+"/history_raw_exact",current[delta.history+"/before/"+path].raw,old[path].raw);
 }
 const oldPlan=JSON.parse(old["plan.json"].raw),plan=JSON.parse(current["plan.json"].raw);
 const planDiff=Object.keys(oldPlan).filter(k=>JSON.stringify(oldPlan[k])!==JSON.stringify(plan[k]));
 eq("plan/changed_fields",planDiff,["restorer_sha256"]);eq("plan/restorer_pin",plan.restorer_sha256,current["restore_inputs.py"].pin.sha256);
 ok("coordinator/current_plan_pin",current["run_first_official.py"].raw.includes("PLAN_SHA = '"+current["plan.json"].pin.sha256+"'"));
 eq("plan/dependencies_preserved",plan.accepted_dependencies,87);eq("plan/required_dependencies_preserved",plan.required_dependencies,87);eq("plan/closure_preserved",plan.target_closure,88);
 for(const[k,v]of Object.entries({protected_paths:2471,original_compile_protection_entries:2472,restored_paths:2490,distinct_payloads:1510,prospective_official_protection_entries:2506,checkout_payload_count:1397,checkout_payload_bytes:109293016,planned_new_target_compiles:0,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:4,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true}))eq("unchanged_plan/"+k,plan[k],v);
 const index=JSON.parse(current["official_checkout_payload_index.json"].raw),requirements=JSON.parse(current["official_restoration_requirements.json"].raw);
 ok("current_fixture/checkout_git_identifiers_40",index.entries.every(x=>typeof x.git_blob==="string"&&/^[0-9a-f]{40}$/.test(x.git_blob)));
 const carriers=Object.values(requirements.contents).flatMap(x=>x.kind==="git_blob"?[x]:["gzip_decode","zip_member","base64_zip_member"].includes(x.kind)?[x.carrier]:[]);
 ok("current_fixture/content_git_identifiers_40",carriers.every(x=>typeof x.blob==="string"&&/^[0-9a-f]{40}$/.test(x.blob)));
 ok("current_fixture/source_parent_git_identifiers_40",["9a48ab5f4c1e842eb7b0bc8c53e9d8704a3c1591",plan.original_compile_tuple.source_commit,plan.original_compile_tuple.operations_parent].every(x=>/^[0-9a-f]{40}$/.test(x)));
 eq("current_fixture/old_87_guard_incompatible_with_checkout",index.entries.every(x=>x.git_blob.length!==87),true);
 eq("current_fixture/unchanged_git_hash_algorithm",index.entries.every(x=>x.git_blob.length===40),true);
 for(const path of ["official/run_same_object.py","official/replay_owned_module.py","owned_decoder/decode_owned_original.js","print_retained_diagnostics.py","workflow.yml.draft","official_restoration_requirements.json","official_restoration_additions.json","official_checkout_payload_index.json","expected_official_protection_shape.json","actual_compile_binding.json","original_stage_materialization.json","accepted_imports.json","compile_source/harness/import_inventory.json","owned_decoder/binding_contract.json","stdout_export_contract.json","original_intake_contract.json","current_stage_boundary.json","original_compile_evidence/ProfileFactoredNumericCorrespondence.lean.txt","original_compile_evidence/ProfileFactoredNumericCorrespondence.olean"])eq("unchanged_identity/"+path,current[path].pin,old[path].pin);
 const currentDigests={plan_sha256:current["plan.json"].pin.sha256,coordinator_sha256:current["run_first_official.py"].pin.sha256,restorer_sha256:current["restore_inputs.py"].pin.sha256};
 const dispatch=JSON.parse(current["metadata/current_dispatch_bindings.json"].raw),activation=JSON.parse(current["activation_dispatch_contract.json"].raw);
 for(const[k,v]of Object.entries(currentDigests)){eq("dispatch/current/"+k,dispatch.fields.find(x=>x.field===k).value,v);eq("activation/current/"+k,activation.current_digest_values[k],v);}
 eq("dispatch/field_names_unchanged",dispatch.fields.map(x=>x.field),JSON.parse(old["metadata/current_dispatch_bindings.json"].raw).fields.map(x=>x.field));
 eq("activation/required_digest_fields_unchanged",activation.required_digest_fields,JSON.parse(old["activation_dispatch_contract.json"].raw).required_digest_fields);
 eq("dispatch/manifest_runtime_bound",dispatch.fields.find(x=>x.field==="source_manifest_sha256").runtime_bound,true);eq("dispatch/manifest_pin_null",activation.current_digest_values.source_manifest_sha256,null);
 for(const path of delta.beforePaths)eq("history/before_pin/"+path,current[delta.history+"/before/"+path].pin,old[path].pin);
 const sourceChecks=Object.keys(old).filter(x=>x.startsWith("validation/")||x==="metadata/inspect_current_source_data.js");
 ok("history/prior_success_records_byte_exact",sourceChecks.every(path=>current[path].raw===old[path].raw));
 const method=JSON.parse(current["source_method.json"].raw);
 for(const path of allowedPrograms)eq("source_method/current/"+path,method.derivatives[path].current,current[path].pin);
 const changedExisting=Object.keys(old).filter(p=>current[p].pin.git_blob!==old[p].pin.git_blob).sort();
 eq("scope/changed_existing_before_final_controls",changedExisting,["README.md","activation_dispatch_contract.json","derivations/restore_inputs.py.json","derivations/run_first_official.py.json","metadata/current_dispatch_bindings.json","plan.json","restore_inputs.py","run_first_official.py","source_method.json"].sort());
 return {schema:"p196-factored6-official-git-width-correction-checks-v1",status:checks.every(x=>x.pass)?"PASS_CURRENT_NARROW_SOURCE_DELTA":"FAIL_CURRENT_NARROW_SOURCE_DELTA",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),source_program_evaluations:0,subject_calls:0,compiler_calls:0,decoder_calls:0,old_success_comparisons_replayed:0,fixture_source_invocations:0,scope:"Only the new five Git-width edits, one dependent coordinator plan-pin edit, current immutable Git identifier lengths, and affected metadata bindings."};
}
