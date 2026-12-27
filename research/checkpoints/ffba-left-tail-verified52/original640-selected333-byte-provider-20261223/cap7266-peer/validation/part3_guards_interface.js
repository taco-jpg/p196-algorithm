function(F,H,diff){
 const checks=[],evidence={},check=(n,p,d)=>checks.push({name:n,pass:Boolean(p),...(d===undefined?{}:{detail:d})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(n,a,b)=>check(n,JSON.stringify(stable(a))===JSON.stringify(stable(b)));
 const J=p=>JSON.parse(F[p]),source=F["copy_original640_selected333.py"],spec=J("copy640_spec.json"),old=J("history/copy639_spec.json"),contract=J("consumer_contract.json"),auth=J("transport_bound_authorization.json"),workflow=F["evidence/original_workflow.yml.txt"],plan=J("original640_target_plan.json");
 const numeric=name=>{const m=new RegExp("^"+name+" = (\\d+)\\s*$","m").exec(source);if(!m)throw Error("Missing constant "+name);return Number(m[1]);};
 const quoted=name=>{const m=new RegExp('^'+name+' = "([^"]*)"\\s*$',"m").exec(source);if(!m)throw Error("Missing constant "+name);return m[1];};
 eq("constants.artifact_id",numeric("ARTIFACT_ID"),spec.artifact.id);
 eq("constants.artifact_bytes",numeric("ARTIFACT_BYTES"),spec.artifact.size_in_bytes);
 eq("constants.artifact_sha",quoted("ARTIFACT_SHA"),spec.artifact.sha256);
 eq("constants.core_sha",quoted("CORE_SHA"),H.sha256(F["core667.json"]));
 eq("constants.spec_sha",quoted("SPEC_SHA"),H.sha256(F["copy640_spec.json"]));
 eq("constants.downloader_sha",quoted("DOWNLOADER_SHA"),H.sha256(F["historical_inventory_downloader.py"]));
 eq("constants.runtime_bytes",numeric("RUNTIME_BYTES"),spec.auxiliary_runtime_archive.bytes);
 eq("constants.runtime_sha",quoted("RUNTIME_SHA"),spec.auxiliary_runtime_archive.sha256);
 eq("constants.pair_bytes",numeric("PAIR_BYTES"),spec.selected_pair_bytes);
 eq("constants.total_bytes",numeric("MAX_TOTAL"),spec.selected_total_bytes);
 eq("constants.main_root",quoted("MAIN_ROOT"),plan.paths.new_target_work_child+"/lean");
 eq("constants.runtime_suffix",quoted("RUNTIME_SUFFIX"),spec.auxiliary_runtime_archive.archive_suffix);
 eq("constants.original_head",quoted("ORIGINAL_HEAD"),spec.original.head);
 eq("constants.original_absolute_prefix",quoted("ORIGINAL_WORK_PREFIX"),"/home/runner/work/_temp/");
 check("constants.whole_archive_cap",source.includes("MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES"));
 check("constants.max_member_64MiB",source.includes("MAX_MEMBER = 64 * 1024 * 1024"));
 const expectedGuards={...old.guards,max_archive_expanded_bytes:1065866479,transport_disk_free_minimum_bytes:1944731192};
 eq("guards.only_two_transport_values_change",spec.guards,expectedGuards);
 eq("guards.proof_dictionary_literal",spec.explicit_transport_bound_delta.proof_guards,old.explicit_transport_bound_delta.proof_guards);
 eq("guards.artifact_authorization_identity",auth.exact_artifact,J("original640_acceptance.json").original_artifact);
 eq("guards.exact_expansion_authority",auth.current_expanded_byte_cap,1065866479);
 eq("guards.old_expansion_authority",auth.prior_expanded_byte_cap,1055085114);
 eq("guards.native_unchanged",auth.native_guards.guards_changed,false);
 eq("guards.native_resources",[auth.native_guards.rlimit_as_bytes,auth.native_guards.rlimit_cpu_seconds,auth.native_guards.subprocess_wall_timeout_seconds,auth.native_guards.lean_flag,auth.native_guards.cpu_affinity_slots,auth.native_guards.max_heartbeats],[8589934592,1200,1200,"-j1",1,4000000]);
 eq("guards.original_resource_dictionary",J("original640_acceptance.json").resources,plan.resources);
 check("workflow.compression_zero",workflow.includes("          compression-level: 0\n"));
 check("workflow.hidden_evidence",workflow.includes("          include-hidden-files: true\n"));
 for(const root of ["p196_native640_even_opening_remaining","p196_native640_original639_copy321"])check("workflow.exact_retained_root."+root,workflow.includes("            $"+"{{ runner.temp }}/"+root+"\n"));
 const exclusions=workflow.split("\n").filter(l=>l.trim().startsWith("!")).map(l=>l.trim());
 eq("workflow.one_exact_old_enclosing_exclusion",exclusions,["!${{ runner.temp }}/p196_native640_original639_copy321/P196_Original639_52059354202.zip"]);
 eq("spec.exclusion_field",spec.explicit_transport_bound_delta.excluded_enclosing_archives_by_original640_upload,[{archive_suffix:"p196_native640_original639_copy321/P196_Original639_52059354202.zip",body_open_or_extraction_allowed:false}]);
 eq("member_identity.observation_flags",[spec.member_identity.full_zip_prefix_observed,spec.member_identity.crc32_observed,spec.member_identity.archive_modes_observed],[false,false,false]);
 eq("member_identity.roots",spec.member_identity.reviewed_work_roots,["p196_native640_even_opening_remaining/lean","p196_native640_original639_copy321/runtime"]);
 eq("member_identity.mode",spec.member_identity.mode,old.member_identity.mode);
 eq("runtime.raw_properties_unobserved",[spec.auxiliary_runtime_archive.full_archive_member,spec.auxiliary_runtime_archive.crc32,spec.auxiliary_runtime_archive.archive_mode],[null,null,null]);
 eq("runtime.copied_mode_only",spec.auxiliary_runtime_archive.mode_semantics,"COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
 eq("runtime.no_installation",spec.auxiliary_runtime_archive.execution,"COPY_BYTES_ONLY_NO_INSTALLER_OR_TOOL_CALL");
 eq("contract.source_pin",contract.script_identity,H.id(source));
 eq("contract.spec_pin",contract.specification_identity,H.id(F["copy640_spec.json"]));
 eq("contract.source_name",contract.script,"copy_original640_selected333.py");
 eq("contract.spec_name",contract.specification,"copy640_spec.json");
 eq("contract.output_names",[contract.receipt_file,contract.members_file,contract.members_sha256_field],["copy640_receipt.json","selected333_members.json","selected333_manifest_sha256"]);
 eq("contract.enclosing_archive_name",contract.downloaded_enclosing_zip_relative,"P196_Original640_52065174363.zip");
 const expected={
  schema:"p196-original640-selected333-byte-copy-receipt/v1",status:"PASS_BYTE_COPY_ORIGINAL640_SELECTED333_AND_RUNTIME_ONLY",
  provider_authority_count:667,artifact_id:17957729184,artifact_run_id:52065174363,artifact_head:spec.original.head,
  expected_zip_sha256:spec.artifact.sha256,expected_zip_bytes:spec.artifact.size_in_bytes,
  core667_sha256:spec.authority.core_sha256,copy_spec_sha256:H.sha256(F["copy640_spec.json"]),
  historical_downloader_sha256:quoted("DOWNLOADER_SHA"),download_attempts:1,copied_pairs:333,copied_source_files:333,copied_object_files:333,copied_runtime_archives:1,
  selected_pair_bytes:251339271,selected_bytes:811755849,opened_archive_member_bodies:667,archive_prefix_previously_observed:false,new_acceptance_claim:false,original640_gate_or_intake_reexecuted:false,ready_for_new_proof_gate:false,prior_authority_reused_without_reassessment:true,actual_zip_sha256:spec.artifact.sha256,download_status:"DOWNLOADED_EXACT_ZIP"
 };
 eq("contract.complete_expected_receipt",contract.receipt_expected,expected);
 const zeros=["compiler_calls","checker_calls","installer_calls","runtime_builds","old_intake_calls","acceptance_assessments","accepted_replays","original_evidence_mutations","original_log_reads"];
 eq("contract.zero_counters",contract.zero_counters,zeros);
 for(const n of zeros)check("receipt.zero."+n,source.includes('"'+n+'": 0'));
 for(const [k,v]of Object.entries(expected)){
  if(["copied_pairs","selected_pair_bytes","selected_bytes","opened_archive_member_bodies","actual_zip_sha256","download_status"].includes(k))continue;
  const constants={artifact_id:"ARTIFACT_ID",artifact_head:"ORIGINAL_HEAD",expected_zip_sha256:"ARTIFACT_SHA",expected_zip_bytes:"ARTIFACT_BYTES",core667_sha256:"CORE_SHA",copy_spec_sha256:"SPEC_SHA",historical_downloader_sha256:"DOWNLOADER_SHA"};
  const literal=constants[k]??(typeof v==="string"?JSON.stringify(v):v===true?"True":v===false?"False":String(v));
  check("receipt.static_field."+k,source.includes('"'+k+'": '+literal)||k==="download_attempts"&&source.includes('receipt["download_attempts"] = 1'));
 }
 check("receipt.final_pair_count",source.includes("require(len(copied) == 333"));
 check("receipt.final_pair_bytes",source.includes('receipt["selected_pair_bytes"] == PAIR_BYTES'));
 check("receipt.final_all_bytes",source.includes('receipt["selected_bytes"] == MAX_TOTAL'));
 check("receipt.final_open_count",source.includes('receipt["opened_archive_member_bodies"] == 667'));
 check("receipt.actual_zip_hash",source.includes('receipt["actual_zip_sha256"] = file_sha(download)')&&source.includes('receipt["actual_zip_sha256"] == ARTIFACT_SHA'));
 check("receipt.actual_download_status",source.includes('require(status == "DOWNLOADED_EXACT_ZIP"')&&source.includes('receipt["download_status"] = status'));
 check("receipt.member_manifest_hash",source.includes('"selected333_manifest_sha256": sha(manifest)'));
 eq("contract.runtime_entire_object",contract.runtime_archive,spec.auxiliary_runtime_archive);
 eq("contract.member_nested_hashes",contract.pair_hashes_are_nested,true);eq("contract.no_flat_hashes",contract.flat_source_object_hashes_in_emitted_pair,false);
 eq("contract.partial_failure_status",contract.failure.caught_status,"FAILED_COPY_PARTIAL_EVIDENCE_RETAINED");
 eq("contract.partial_filename",contract.failure.partial_manifest,"selected333_members.partial.json");
 check("contract.external_kill_limit",contract.failure.prework_error_or_external_kill.includes("receipt is not promised"));
 const apply=(base,rows,invert=false)=>{
  const out=JSON.parse(JSON.stringify(base));
  for(const r of rows){let obj=out;for(const k of r.path.slice(0,-1))obj=obj[k];const key=r.path.at(-1),v=invert?r.before:r.after;
   if(v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&v.absent===true)delete obj[key];else obj[key]=JSON.parse(JSON.stringify(v));}
  return out;
 };
 eq("specification.diff_count",diff.length,92);
 eq("specification.complete_forward",apply(old,diff),spec);eq("specification.complete_inverse",apply(spec,[...diff].reverse(),true),old);
 eq("specification.only_guard_paths",diff.filter(r=>r.path[0]==="guards").map(r=>r.path.join(".")),["guards.max_archive_expanded_bytes","guards.transport_disk_free_minimum_bytes"]);
 const delta=J("specification_delta.json");
 eq("specification.author_previous_pin",delta.previous,H.id(F["history/copy639_spec.json"]));eq("specification.author_current_pin",delta.current,H.id(F["copy640_spec.json"]));
 eq("specification.declared_scope",[delta.accepted_inputs_from,delta.accepted_inputs_to,delta.accepted_successes_from,delta.accepted_successes_to,delta.selection_from,delta.selection_to,delta.body_limit_from,delta.body_limit_to],[320,321,1,12,321,333,643,667]);
 eq("specification.declared_bytes",[delta.proof_bytes_from,delta.proof_bytes_to,delta.selected_total_from,delta.selected_total_to],[237176409,251339271,797592987,811755849]);
 check("code.origins_all_twelve",source.includes('acceptance["accepted_ordinals"] == list(range(656, 668))')&&source.includes('len(originals) == 12')&&source.includes('plan["targets"][:12]')&&source.includes('failed["position"] == 13')&&source.includes('plan["targets"][13:]'));
 check("code.original_receipt_inputs",source.includes('acceptance["whole_batch_passed"] is False')&&source.includes('acceptance["whole_batch_acceptance"] is False')&&source.includes('acceptance["new_pairs"] == core["pairs"][655:667]'));
 check("code.strict_tuple_before_body_open",source.indexOf('row[key] == authority[module][key]')<source.indexOf('def copy_selected_member('));
 check("code.token_only_pinned_helper",source.includes('file_sha(helper) == DOWNLOADER_SHA')&&source.includes('module_spec.loader.exec_module(module)')&&source.includes('download, token)'));
 check("code.recheck_metadata_before_token",source.indexOf('spec, selected, helper = verify_inputs(packet)')<source.indexOf('token = os.environ.get("P196_GITHUB_TOKEN"'));
 check("code.no_new_acceptance",source.includes('"new_acceptance_claim": False')&&source.includes('"ready_for_new_proof_gate": False'));
 evidence.full_specification_delta=diff;
 evidence.receipt_contract={expected,zero_counters:zeros,runtime:spec.auxiliary_runtime_archive,receipt_file:contract.receipt_file,members_file:contract.members_file,first_observation_required:true,future_consumer_review_pending:true};
 evidence.transport={artifact_bytes:1065866479,selected_bytes:811755849,minimum_free_bytes:1944731192,max_archive_members:10000,max_proof_member_bytes:67108864,runtime_exact_exception:560416578,no_native_guard_change:true};
 return {checks,evidence};
}
