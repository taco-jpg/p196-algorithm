function verifyA0Core14Retained332Host(input, U) {
  const checks=[];
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw new Error(name);};
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const has=(s,parts)=>parts.every(p=>s.includes(p));
  const files=input.inverse.files;
  const suffix=p=>{const found=files.filter(f=>f.path.endsWith(p));if(found.length!==1)throw Error(p);return found[0];};
  check("complete fourteen-file inverse",files.length===14&&input.inverse.complete_files===14);
  let stageCount=0;
  for(const f of files) {
    check("whole source identities "+f.path,same(identity(f.before.body),f.before.record)&&same(identity(f.after.body),f.after.record));
    let text=f.before.body;
    for(const stage of f.stages){
      if(!same(identity(text),stage.before))throw Error("stage before "+stage.label);
      if(stage.kind==="create"){
        if(text!==""||stage.old!=="")throw Error("creation origin");
        text=stage.new;
      }else{
        const count=text.split(stage.old).length-1;
        if(count!==stage.occurrences)throw Error("stage count "+stage.label);
        for(const p of [...stage.positions].reverse()){
          if(text.slice(p.before_offset,p.before_offset+stage.old.length)!==stage.old)throw Error("position before");
          text=text.slice(0,p.before_offset)+stage.new+text.slice(p.before_offset+stage.old.length);
        }
      }
      if(!same(identity(text),stage.after))throw Error("stage after "+stage.label);
      stageCount++;
    }
    check("forward exact derivation "+f.path,text===f.after.body);
    for(const stage of [...f.stages].reverse()){
      if(!same(identity(text),stage.after))throw Error("inverse after "+stage.label);
      if(stage.kind==="create")text="";
      else for(const p of [...stage.positions].reverse()){
        if(text.slice(p.after_offset,p.after_offset+stage.new.length)!==stage.new)throw Error("position after");
        text=text.slice(0,p.after_offset)+stage.old+text.slice(p.after_offset+stage.new.length);
      }
      if(!same(identity(text),stage.before))throw Error("inverse before "+stage.label);
    }
    check("reverse exact derivation "+f.path,text===f.before.body);
  }
  check("all declared stages",stageCount===input.inverse.complete_stages);
  const host=suffix("/a0_host.py").after.body;
  const spec=JSON.parse(suffix("/host-spec.json").after.body);
  const selector=suffix("/compact_companion.py").after.body;
  const workflow=suffix("/workflow.inactive.yml").after.body;
  const activation=JSON.parse(suffix("/run-activation.json").after.body);
  const component=suffix("/a0_core14.py").after.body;
  const scope=JSON.parse(suffix("/scope.json").after.body);
  const template=JSON.parse(suffix("/run-binding.inactive.json").after.body);
  const transport=suffix("/helpers/custody_transport.py").after.body;
  for(const [key,p] of [["host","/a0_host.py"],["spec","/host-spec.json"],["selector","/compact_companion.py"],["workflow","/workflow.inactive.yml"],["activation","/run-activation.json"]])
    check("selected "+key,same(suffix(p).after.record,input.selected[key]));
  const literal=files.filter(f=>f.classification==="literal_frozen_copy");
  check("nine literal copies without edits",literal.length===9&&literal.every(f=>f.before.body===f.after.body&&f.stages.length===0));
  const fixed={
    "/a0_core14.py":"75e29e5d682c5602c30a1350a1b6f6f58f2746bf",
    "/scope.json":"4cdd7d8206cc1c6694afe1f0a6f5851908c32c92",
    "/run-binding.inactive.json":"635d04cea23b0c8bd47294bd3f27db9e13aaff4f",
    "/AZeroMinimumWidthResidueCore.lean":"a0a22ca5f85f08e200d3601cc96a6758d24bb020",
    "/AZeroMinimumWidthResidueCore.full.lean":"b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e",
    "/helpers/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    "/helpers/export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    "/helpers/exact_r95.py":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c",
    "/helpers/custody_transport.py":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"};
  check("frozen runtime identities",Object.entries(fixed).every(([p,sha])=>suffix(p).after.record.computed_git_blob===sha));
  check("no old suites or native/provider/ref actions",input.operations.source_only===true&&Object.entries(input.operations).filter(([k])=>k!=="source_only").every(([,v])=>v===0)&&input.frozen_component_review.rerun===false);
  check("component121 remains separate",spec.component.independent_index==="c9e53516bd232ad8fbda3ee51d54b1d158546edb"&&spec.component.independent_review==="460c0606c78b9688319cc6455871ac4daca7544c");
  check("only one module and two exact full7 endpoints",scope.targets.length===1&&scope.targets[0].module==="P196.Direct196Overflow.AZeroMinimumWidthResidueCore"&&same(scope.targets[0].full_statements.map(r=>r.explicit_arguments),[7,7])&&scope.targets[0].endpoints.length===2);
  check("source-only unchanged two statements and imports",same(spec.component.unchanged_scope,{new_modules:1,full_endpoints:2,explicit_arguments:14,native_stages:3})&&scope.infrastructure.length===0&&has(component,['class AZeroCore(g.StandaloneGate):','"final_context_objects": 26, "final_context_files": 63','"retained_parent_objects": 25, "retained_parent_context_files": 60']));
  check("exact initial and final context counts",spec.counts.parent_objects===25&&spec.counts.parent_context_files===60&&spec.counts.initial_context_files===62&&spec.counts.final_objects===26&&spec.counts.final_context_files===63&&spec.counts.native_stages===3);
  check("frozen resource caps",same(scope.limits,spec.native_limits)&&same(scope.preparation_limits,spec.preparation_limits)&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&spec.component.prior_A0_native_attempts===0);
  check("no accepted dependency reruns",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added","historical_archive_requests"].every(k=>spec.counts[k]===0));
  check("whole current332 authority",same(spec.parent.artifact,{id:17957133940,bytes:671903562,sha256:"907546306508adf0c27aac7116b1c760ff07d9b28838a262d225b94fdffec08a"})&&spec.parent.source_commit==="e16548c460a6e3a26790c438d5351ca219e93dad"&&spec.parent.run_id===52063688850&&spec.parent.job_id===160982308720&&spec.parent.attempt===1);
  check("exact artifact-only manifest pin",same(spec.parent.manifest_record,{bytes:48040,computed_git_blob:"17038efa1ad063d802c4cb53049cc70dd7f59719",sha256:"bd0e4dd562fa2c85faf33b8b93200a3535322b48c6374cfe8d64d1dc91defde0"})&&input.unheld_bytes.manifest==="ARTIFACT_ONLY_17038_NOT_FETCHED");
  check("147 complete originals and exact expansion",spec.parent.selected_existing_files===146&&spec.parent.regular_files===147&&spec.parent.total_uncompressed_bytes===671858884&&has(host,['len(members) == p["regular_files"] == 147','sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]','set(members) == set(rows) | {p["manifest_member"]}','sum(row["bytes"] for row in rows.values()) == manifest["selected_existing_bytes"]']));
  check("no invented current original raw or future31",input.unheld_bytes.original332_raw==="ONLY_SCHEMA_AND_ROOT_SUPPLIED_FAILURE_KNOWN"&&input.unheld_bytes.future31===null&&input.unheld_bytes.current_compact==="ROOT_RESERVED_NOT_ACQUIRED");
  const producer=input.producers;
  check("producer body identities",Object.values(producer).every(r=>same(identity(r.body),r.record)));
  check("current selector and producer exact pins",same(spec.parent.selector_record,producer.current332_selector.record)&&same(spec.parent.producer_controller_record,producer.current332_host.record)&&same(spec.parent.producer_spec_record,producer.current332_spec.record));
  check("existing selector exact field schema",has(producer.current332_selector.body,['"schema": "p196-n4-spatial-retained329-compact-companion-v1"','"selected_existing_files": len(selected)','"source_output_prefix": root_prefix','"observed_original_outcome": {','"files": selected','"primary_binding_record": binding_record','"compact320_record": compact_record']));
  check("complete binding/member selection",has(host,['binding["schema"] == "p196-n4-spatial-retained329-complete-custody-v1"','len(original_files) == binding["copied_files"] == manifest["primary_payload_files"]','set(rows) == {prefix + name for name in selected} | {binding_name}','expected_record(rows[prefix + name], original_files[name]','self.stream_member(archive, members[name], rows[name], destination)']));
  check("whole original/current distinction",spec.parent.artifact.id!==spec.compact_parent.artifact.id&&spec.compact_parent.artifact.id===17951617177&&spec.compact_parent.artifact.bytes===622486777&&spec.compact_parent.artifact.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3");
  check("single new endpoint; old artifacts forbidden",spec.counts.compact_archive_endpoint_requests===1&&spec.counts.compact_storage_transfers===1&&spec.forbidden_artifact_ids.includes(17951617177)&&!spec.forbidden_artifact_ids.includes(17957133940)&&has(transport,['self.spec["parent"]["artifact"]["id"]','self.counts["parent_archive_endpoint_requests"] == 0','urllib.request.Request(location, headers={"User-Agent": "p196-original18-remaining5"})']));
  check("only reviewed transport and ZIP methods",same(spec.reused_transport_methods,["remaining","auth_headers","current_job","response_parent","acquire","zip_members","read_member","stream_member"])&&has(host,['class AZeroHost(h.RemainingFourHost):','path = self.acquire(token)\n        self.authenticate_compact332(path)\n        self.execute_component()']));
  check("inherited ZIP/header/CRC/path safeguards retained",has(transport,['info.orig_filename == info.filename and name not in names and not info.flag_bits & 1','kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))','require(not (set(members) & directories)','with archive.open(info, "r") as source:','expected_record(rec, projected(expected), info.filename)']));
  check("no reconstructed whole329 or new old endpoint",spec.parent.whole329_reconstructed===false&&has(host,['prefix + "original/current329.zip" not in rows','"whole329_reconstructed": False','"current332_native_outputs_installed": 0']));
  check("first N4 failure remains explicit",has(host,['result["status"] == "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"','attempt["last_started_stage"] == "01-compile"','attempt["accepted_fresh_modules"] == {}','not any(row["status"] == "PASS" for row in attempt["completed_stage_records"])','binding["observed_fresh2_acceptance"] is None']));
  check("literal old statuses mapped without admission",has(host,['observation["failure"] == result["failure"]','observation["native_failure"] == result["native_failure"]','observation["scoped_acceptance_status"] is None','"original_native_failure": result["native_failure"]']));
  check("retained320 passed to unchanged A0 preparer",has(host,['parent = self.spec["compact_parent"]','whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"])','prepared = self.component.CompactInput(self.scope, binding)','prepared.archive == self.out / self.spec["paths"]["compact_archive"]','self.component.AZeroCore(self.scope, self.scope_raw, binding, bound_raw, prepared)']));
  check("actual component binding schema states",has(host,['"INACTIVE_SOURCE_ONLY_A0_CORE14_FUTURE_COMPACT25_UNBOUND"','"ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_A0_CORE14"'])&&template.state==="INACTIVE_SOURCE_ONLY_A0_CORE14_FUTURE_COMPACT25_UNBOUND"&&template.supplier_mode==="RESTORE_ACCEPTED25_BUILD_A0_CORE14");
  check("prepared path/resource aliases agree",spec.paths.materialized_input_directory===scope.paths.input_directory&&spec.paths.runtime_directory===scope.paths.runtime_directory&&has(host,['component_spec["limits"] == spec["native_limits"]','component_spec["preparation_limits"] == spec["preparation_limits"]']));
  check("all nine exact input paths exist",spec.source_files.length===9&&spec.source_files.every(row=>files.some(f=>f.path===row.path&&same(f.after.record,{bytes:row.bytes,sha256:row.sha256,computed_git_blob:row.computed_git_blob}))));
  check("source gate before any intake",has(host,['source_preflight(spec, raw)','host = AZeroHost(spec, raw, workspace, tmp, source, component, scope, scope_raw)','provider_requests_before_source_gate=0','ast.parse(selector_raw.decode("utf-8"), filename="compact_companion.py")']));
  check("only two activation paths",has(host,['len(delta) == 5','changed == {w["active_path"]: "A", w["activation_path"]: "M"}','active == inactive and active_record == inactive_record']));
  check("inactive actual execution remains null",activation.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null)&&Object.values(spec.future).every(v=>v===null)&&template.source_commit===null&&template.run_id===null&&template.job_id===null);
  check("activation pins exact source set",activation.controller_git_blob===input.selected.host.computed_git_blob&&activation.spec_git_blob===input.selected.spec.computed_git_blob&&activation.workflow_git_blob===input.selected.workflow.computed_git_blob&&activation.selector_git_blob===input.selected.selector.computed_git_blob&&activation.parent_artifact_id===17957133940);
  check("source selector pin avoids circular bootstrap",selector.includes("HOST = "+JSON.stringify(input.selected.host))&&host.includes('selector_record["computed_git_blob"] == activation["selector_git_blob"]')&&!spec.source_files.some(r=>r.path.endsWith("compact_companion.py")));
  check("whole primary failure custody remains",has(host,['self.out / self.spec["paths"]["parent_snapshot"]','new_bytes(snapshot / safe_relative(p["manifest_member"]), manifest_raw, snapshot, readonly=True)','"original332_native_objects_installed": 0','"fallback_upload_paths": fallback','"unverified_diagnostic_files": unverified'])&&workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true"));
  check("new receipt output names exactly match A0",has(host,['child/evidence/a0-core14-parent-validation.json','child/evidence/a0-core14-acceptance.json','child/evidence/attempt-result.json'])&&has(component,['self.evidence / "a0-core14-acceptance.json"','self.evidence / "attempt-result.json"']));
  check("future31 uses existing raw exporter",spec.output_raw_contract.success_files===31&&spec.output_raw_contract.chunk_bytes===32768&&spec.output_raw_contract.decoder==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&producer.output31_contract.record.computed_git_blob==="00f17e59687bb4037da4f14e4a00b18a93247503");
  check("full imported audits and kernel replay remain frozen",has(component,['"fresh_same_object_replays": 1','"fresh_full_imported_audits": 1','len(self.stage_records) == 3 and all(r["status"] == "PASS"','not self.export_errors and not self.raw_exporter.missing_members']));
  check("A0 no unrelated debit",spec.component.prior_A0_native_attempts===0&&!Object.hasOwn(scope,"retry_history")&&!Object.hasOwn(scope,"retry_budget"));
  check("collector host source dictionaries join",has(selector,['binding["schema"] == "p196-a0-core14-retained332-complete-custody-v1"','result["schema"] == "p196-a0-core14-retained332-host-result-v1"','validation["schema"] == "p196-a0-current332-compact-authentication-v1"'])&&has(host,['"schema": "p196-a0-core14-retained332-complete-custody-v1"','"schema": "p196-a0-core14-retained332-host-result-v1"','"schema": "p196-a0-current332-compact-authentication-v1"']));
  check("exact companion authentication filename",has(selector,['receipts/current332-compact-authentication.json'])&&!selector.includes("current332-complete-authentication.json"));
  check("future bounded rather than recursive custody",has(selector,['or name in parent_metadata','"parent332_full_payloads_in_companion": False','"original332_fresh_accepted_objects": 0','spec["paths"]["archive"] not in selected_names','spec["paths"]["partial"] not in selected_names'])&&spec.companion.preserved_parent_metadata.length===2&&spec.companion.excluded.includes("input/"));
  check("complete current native/source evidence retained",has(selector,['PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")','if name == spec["paths"]["compact_archive"] or name.startswith(PREFIXES)','host.expected_record(record, files[name], "companion original member " + name)']));
  check("manifest and primary binding preserve exact subset",has(selector,['selected[root_prefix + spec["paths"]["binding"]] = binding_record','"files": selected','"preserved_parent_manifest_and_binding": {name: files[name] for name in parent_metadata}','"native_acceptance_claimed_by_selector": False']));
  check("bounded no-truncation companion",has(selector,['MAX_SELECTED_BYTES = 1610612736','MAX_FILES = 1024','MAX_WALL_SECONDS = 240','total + len(raw) <= MAX_SELECTED_BYTES','"no_truncation": True, "copies": 0, "hardlinks": 0']));
  check("companion runs after successful full primary",has(workflow,["steps.primary.outcome == 'success'","steps.compact.outputs.selected == 'true'","continue-on-error: true","timeout-minutes: 5"])&&has(selector,['PRIMARY_UPLOAD_OUTCOME") == "success"','3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60']));
  check("workflow/activation/job/path joins",workflow.includes("name: "+spec.workflow.name)&&workflow.includes(spec.workflow.job_key+":")&&workflow.includes("name: "+spec.workflow.job_name)&&workflow.includes(spec.workflow.active_path)&&workflow.includes(spec.paths.output_directory)&&workflow.includes(spec.paths.materialized_input_directory));
  check("workflow pins all three executable bodies",[input.selected.host,input.selected.spec,input.selected.selector].every(r=>workflow.includes(r.computed_git_blob))&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes(": write"));
  check("optional failures do not relabel native outcomes",has(selector,['success = result["status"] == "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"','"FAILED_NO_FULL_A0_CORE14_ACCEPTANCE"','"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW"','"native_acceptance_changed": False']));
  // Lexical boundary checks are not Python AST or runtime execution.
  check("new host balanced lexical source",balanced(host));
  check("new companion balanced lexical source",balanced(selector));
  function balanced(text){
    let quote=null,triple=false,comment=false,stack=[];
    for(let i=0;i<text.length;){const c=text[i];
      if(comment){if(c==="\n")comment=false;i++;continue;}
      if(quote){if(c==="\\"){i+=2;continue;}if(triple?text.slice(i,i+3)===quote.repeat(3):c===quote){i+=triple?3:1;quote=null;triple=false;continue;}if(!triple&&c==="\n")return false;i++;continue;}
      if(c==="#"){comment=true;i++;continue;}if(c==="'"||c==='"'){quote=c;triple=text.slice(i,i+3)===c.repeat(3);i+=triple?3:1;continue;}
      if("([{".includes(c))stack.push(c);if(")]}".includes(c)){const last=stack.pop();if(!last||"([{".indexOf(last)!==")]}".indexOf(c))return false;}i++;
    }return quote===null&&stack.length===0;
  }
  return {schema:"p196-a0-core14-retained332-host-focused-author-checks-v1",status:"PASS",checks_passed:checks.length,checks,
    files:files.length,full_inverse_stages:stageCount,scope:{new_modules:1,endpoints:2,arguments:14,native_stages:3,parent_objects:25,parent_files:60,initial_files:62,final_objects:26,final_files:63},
    actual332_manifest_body_held:false,current_artifact_acquired:false,python_execution:false,python_ast_execution:false,native_execution:false,old_suites_rerun:false,
    qualification:"Pure source/identity/contract verification only. All actual332 and future A0 native byte claims remain subject to their genuine authenticated intake and original-output review."};
}
