function verifySixRetryFutureA0CompleteSource(input,U){
 const checks=[];const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const fs=input.inverse.files,get=p=>fs.find(f=>f.path.endsWith(p));
 let stages=0,positions=0;
 check("six whole source pairs",fs.length===6);
 for(const f of fs){
  check("exact whole old/new bytes "+f.path,eq(id(f.before.body),f.before.record)&&eq(id(f.after.body),f.after.record));
  let t=f.before.body;
  for(const s of f.stages){
   if(!eq(id(t),s.before))throw Error("stage before "+s.label);
   for(const p of [...s.positions].reverse()){
    if(t.slice(p.before_offset,p.before_offset+s.old.length)!==s.old)throw Error("old span "+s.label);
    t=t.slice(0,p.before_offset)+s.new+t.slice(p.before_offset+s.old.length);
   }
   if(!eq(id(t),s.after))throw Error("stage after "+s.label);
   stages++;positions+=s.positions.length;
  }
  check("complete forward "+f.path,t===f.after.body);
  for(const s of [...f.stages].reverse())for(const p of [...s.positions].reverse()){
   if(t.slice(p.after_offset,p.after_offset+s.new.length)!==s.new)throw Error("new span "+s.label);
   t=t.slice(0,p.after_offset)+s.old+t.slice(p.after_offset+s.new.length);
  }
  check("complete inverse "+f.path,t===f.before.body);
 }
 check("complete52 stages57 positions",stages===52&&positions===57&&input.inverse.stages===52&&input.inverse.positions===57);
 const host=get("/six_retry_host.py").after.body,selector=get("/compact_companion.py").after.body;
 const spec=JSON.parse(get("/host-spec.json").after.body),act=JSON.parse(get("/run-activation.json").after.body);
 const workflow=get("/workflow.inactive.yml").after.body;
 for(const [name,obj]of Object.entries(input.producer))if(obj&&typeof obj.raw==="string")
  check("held producer "+name,eq(id(obj.raw),obj.identity));
 for(const [name,obj]of Object.entries(input.frozen_component))if(obj&&typeof obj.raw==="string")
  check("held six dependency "+name,eq(id(obj.raw),obj.identity));
 for(const [name,obj]of Object.entries(input.raw_export))if(obj&&typeof obj.raw==="string")
  check("held byte protocol "+name,eq(id(obj.raw),obj.identity));
 const scope=JSON.parse(input.frozen_component.scope.raw),index=JSON.parse(input.frozen_component.index.raw);
 const prod=JSON.parse(input.producer.spec.raw);
 const component=get("/helpers/custody_transport.py");
 check("literal transport bytes unchanged",component.before.body===component.after.body&&component.after.record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
 check("exact frozen retry control",input.frozen_component.controller.identity.computed_git_blob==="8dd1ac74f263300182127dba09a48a9d2aef32da"&&input.frozen_component.scope.identity.computed_git_blob==="83314a1e69e47a49ae4be9b0483ce79b9e82fdfc"&&input.frozen_component.binding.identity.computed_git_blob==="488026762ac4fdaedbdd06626283d697aa218e01");
 check("old incomplete skeleton preserved",get("/six_retry_host.py").before.body.includes("FUTURE_A0_ADAPTER_IMPLEMENTED = False")&&get("/six_retry_host.py").before.record.computed_git_blob==="64e4efab468e5ee56a3b40777310b0f39525fa39");
 check("whole parameterized admission implemented",host.includes("FUTURE_A0_ADAPTER_IMPLEMENTED = True")&&!host.includes("not implemented until")&&host.includes("def authenticate_future_a0(self, path):")&&host.includes("def export_parent_records(self):"));
 check("NULL authority still blocks before any intake",spec.skeleton.adapter_logic_complete===true&&spec.skeleton.actual_parent_authority_bound===false&&host.includes('and spec["skeleton"]["actual_parent_authority_bound"] is True')&&host.includes("def source_preflight(spec, raw):\n    require_future_parent_ready(spec)")&&host.includes('require_future_parent_ready(self.spec)\n        require(token,'));
 const nulls=["source_commit","base_commit","run_id","job_id","attempt","manifest_record","selected_existing_files","regular_files","total_uncompressed_bytes","primary_artifact","primary_binding_record","primary_payload_files","observed_host_status","observed_native_attempt_record","observed_acceptance_record","root_custody_review","actual_selector_record","actual_producer_controller_record","actual_producer_spec_record","actual_producer_workflow_record","observed_attempt_present","observed_attempt_status","observed_acceptance_present","observed_acceptance_status"];
 check("all actual parent fieldsNULL",nulls.every(k=>spec.parent[k]===null)&&Object.values(spec.parent.artifact).every(x=>x===null));
 check("all own execution and output observationsNULL",Object.values(spec.future).every(x=>x===null)&&["observed_artifact","observed_manifest_record","observed_existing_files","observed_total_bytes"].every(k=>spec.companion[k]===null)&&spec.parent_raw_export.observed_files===null&&spec.parent_raw_export.observed_raw_bytes===null);
 check("inactive actual activation",act.state==="INACTIVE_SOURCE_ONLY"&&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>act[k]===null));
 check("success and failure preserve actual outcomes",host.includes('success or p["observed_host_status"] == "FAILED_NO_FULL_A0_CORE14_ACCEPTANCE"')&&host.includes('result["status"] == p["observed_host_status"]')&&host.includes('value["status"] == p[status_key]')&&host.includes("observation == expected_observation"));
 check("unknown receipt presence is not observed absence",host.includes('type(p[present]) is bool')&&host.includes('p[record] is None and p[status] is None')&&host.includes("Root-observed absent receipt is actually present"));
 check("late failure never discards existing acceptance",!host.includes('attempt["accepted_fresh_modules"] == {}')&&host.includes('else:\n                require(result["failure"] is not None'));
 check("bound counts and complete ZIP limits",host.includes('self.zip_members(archive, 2048, p["total_uncompressed_bytes"])')&&host.includes('len(members) == p["regular_files"]')&&host.includes('p["regular_files"] <= 1024')&&host.includes('p["total_uncompressed_bytes"] <= 1610612736'));
 check("whole selected member bijection",host.includes('set(members) == set(rows) | {p["manifest_member"]}')&&host.includes('set(rows) == {prefix + name for name in selected} | {binding_name}')&&host.includes('self.stream_member(archive, members[name], rows[name], destination)'));
 check("full three-field identity used at every selected open",host.includes('complete_record(record, name)')&&host.includes('self.read_member(archive, members[p["manifest_member"]], p["manifest_record"])')&&host.includes('self.read_member(archive, members[binding_name], p["primary_binding_record"])'));
 check("exact two former provenance rows",spec.parent.extra_exact_parent_provenance.length===2&&eq(spec.parent.extra_exact_parent_provenance,prod.companion.preserved_parent_metadata)&&host.includes('len(extras) == len(set(extras)) == 2')&&host.includes('manifest["preserved_parent_manifest_and_binding"]'));
 check("all13 producer snapshots bound",Object.keys(input.producer.source_records).length===13&&host.includes('source["source_records"] == producer_rows and len(producer_rows) == 13')&&host.includes('{name for name in rows if name.startswith(prefix + "source/")}'));
 check("literal producer identities",eq(spec.producer_reference.host,input.producer.host.identity)&&eq(spec.producer_reference.spec,input.producer.spec.identity)&&eq(spec.producer_reference.selector,input.producer.selector.identity)&&eq(spec.producer_reference.inactive_workflow,input.producer.workflow.identity));
 check("actual source/job/display/component names distinguished",host.includes('meta["name"] == ref["workflow"]["job_name"]')&&host.includes('value["job_name"] == ref["workflow"]["job_key"]')&&host.includes('job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"'));
 check("preserved early job observation remains early",host.includes('meta["status"] == "in_progress"')&&host.includes('"original current-job metadata pointer"'));
 check("two original parent component bindings preserved",host.includes('if result["component_started"]:\n                require(len(component_bindings) == 2')&&host.includes('expected_materialized = dict(before)')&&host.includes('== expected_materialized'));
 check("complete current/provenance/compact joins",host.includes('validation["original_selected_member_records"] == old_manifest["files"]')&&host.includes('"lossless carried compact320 correspondence"')&&host.includes('validation["primary_binding_record"], original_files[old_binding_name]'));
 check("no old332 acquisition or reconstruction",spec.forbidden_artifact_ids.includes(17957133940)&&host.includes('"whole_prior332_reconstructed": False')&&!host.includes("17959615141")&&!host.includes("52067508855"));
 check("frozen6/8/114/18 scope",scope.targets.length===6&&scope.counts.explicit_arguments===114&&scope.counts.native_stages===18&&eq(spec.component.unchanged_scope,{new_modules:6,full_endpoints:8,explicit_arguments:114,native_stages:18}));
 check("strict25/60 plus3 becomes28/71",spec.strict_input_selection.base_modules.length===25&&spec.strict_input_selection.retained_modules.length===28&&spec.strict_input_selection.retained_context_paths.length===71&&eq(spec.strict_input_selection.retained_modules,Object.keys(scope.merged_parent_objects).sort())&&eq(spec.strict_input_selection.retained_context_paths,Object.keys(scope.merged_parent_context).sort()));
 check("83 initial and34/89 final unchanged",spec.counts.initial_context_files===83&&spec.counts.final_objects===34&&spec.counts.final_context_files===89);
 check("A0 source/object excluded from strict context",!spec.strict_input_selection.retained_modules.includes(spec.strict_input_selection.excluded_external_module)&&host.includes('selected["excluded_external_module"] not in retained')&&host.includes('"A0_objects_installed_into_six": 0, "A0_endpoint_credit": 0'));
 check("only localcompact320 enters frozen native reader",host.includes('parent = self.spec["compact_parent"]')&&host.includes('prepared.archive == self.out / self.spec["paths"]["compact_archive"]')&&host.includes('self.component.OriginalSix(self.scope, self.scope_raw, binding, bound_raw, prepared)'));
 check("original32976/76 remains inside1800/1800",eq(spec.component.prior_budget,scope.retry_budget)&&eq(scope.retry_budget.aggregate_debit,{wall_seconds:76,cpu_seconds:76})&&scope.retry_budget.prior_cpu_is_measured===false&&eq(spec.native_limits,scope.limits)&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800);
 check("all41 existing native inputs referenced literally",index.runtime_file_count===41&&spec.source_files.length===42&&index.publication_files.filter(r=>r.git_blob&&r.role).every(r=>spec.source_files.some(q=>q.path===r.path&&q.computed_git_blob===r.git_blob&&q.bytes===r.bytes&&q.sha256===r.sha256)));
 check("single original route",eq(spec.reused_transport_methods,["remaining","auth_headers","current_job","response_parent","acquire","zip_members","read_member","stream_member"])&&host.includes('self.current_job(token)\n        path = self.acquire(token)\n        self.authenticate_future_a0(path)\n        self.export_parent_records()\n        self.execute_component()'));
 check("literal component execution path unchanged",method(host,"actual_component_binding")===method(get("/six_retry_host.py").before.body,"actual_component_binding")&&method(host,"execute_component")===method(get("/six_retry_host.py").before.body,"execute_component"));
 check("no accepted module replay added",spec.counts.accepted_dependency_compiles===0&&spec.counts.accepted_dependency_replays===0&&spec.counts.accepted_dependency_audits===0&&spec.counts.historical_archive_requests===0);
 check("Fifteen scoped duplicate adapter unchanged",scope.duplicate_audit_observation.occurrences===2&&scope.duplicate_audit_observation.other_stages_use_original_duplicate_rejection===true);
 const ex=spec.parent_raw_export;
 check("four fixed original parent exports",ex.fixed_members.length===4&&ex.maximum_files===4&&ex.fixed_members[2].endsWith("/receipts/current-component-binding.json")&&ex.fixed_members[3].endsWith("/receipts/materialized-component-binding.json"));
 check("parent export original bytes no reconstruction",host.includes('record, raw = file_record(path, cap["maximum_file_bytes"], True, tick=tick)')&&host.includes('expected_record(record, expected[member], "original parent metadata export")')&&host.includes('"raw_bytes_not_reserialized": True')&&host.includes('"reconstructed_records": 0'));
 check("bounded exact parent base64 frames",ex.chunk_bytes===16384&&ex.maximum_file_bytes===1048576&&ex.maximum_total_raw_bytes===2097152&&ex.maximum_console_bytes===4194304&&ex.maximum_wall_seconds===60&&host.includes('"offset": offset, "file_record": pin')&&host.includes('base64.b64encode(block).decode("ascii")'));
 check("existing decoder with disjoint transfer IDs",input.raw_export.existing_decoder.identity.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&eq(ex.transfer_ids,["9000000001","9000000002","9000000003","9000000004"])&&ex.transfer_ids.every(x=>/^[0-9]{4,10}$/.test(x))&&host.includes('emit("ORIGINAL18_NATIVE_RAW_COMPLETE", header)'));
 check("absent originals are explicitly missing",host.includes('emit("ORIGINAL18_NATIVE_RAW_MISSING"')&&host.includes('"missing_optional_originals": missing')&&!host.includes("raw = json.dumps(component_bindings"));
 check("export authenticated before new native",host.indexOf("        self.export_parent_records()")>host.indexOf("        self.authenticate_future_a0(path)")&&host.indexOf("        self.export_parent_records()")<host.indexOf("        self.execute_component()"));
 check("complete bounded companion source exists",get("/compact_companion.py").before.body===""&&selector.includes("def select_companion():")&&!selector.includes("TRANSPORT"));
 check("companion exact host pin",selector.includes("HOST = "+JSON.stringify(get("/six_retry_host.py").after.record)));
 check("companion complete selector subset",selector.includes('or name in parent_metadata')&&selector.includes('name.startswith(PREFIXES)')&&selector.includes('selected[root_prefix + spec["paths"]["binding"]] = binding_record'));
 check("companion exact two direct-parent provenance rows",spec.companion.preserved_parent_metadata.length===2&&spec.companion.preserved_parent_metadata[0]==="parentA0/"+spec.parent.manifest_member&&spec.companion.preserved_parent_metadata[1]==="parentA0/"+spec.parent.output_prefix+spec.parent.primary_binding_member&&selector.includes('parent_metadata == ['));
 check("companion preserves current six originals and excludes whole parent/input",eq(spec.companion.current_prefixes,["source/","metadata/","receipts/","child/context/","child/evidence/"])&&eq(spec.companion.excluded,[spec.paths.archive,spec.paths.partial,"input/"])&&selector.includes('spec["paths"]["archive"] not in selected_names')&&selector.includes('spec["paths"]["partial"] not in selected_names'));
 check("companion1.5GiB/1024/240s unchanged",selector.includes("MAX_SELECTED_BYTES = 1610612736")&&selector.includes("MAX_FILES = 1024")&&selector.includes("MAX_WALL_SECONDS = 240")&&selector.includes("total + len(raw) <= MAX_SELECTED_BYTES"));
 check("companion no copying or new acquisition",!selector.includes("urlopen")&&!selector.includes("requests.")&&!selector.includes("shutil.")&&!selector.includes("os.link")&&selector.includes('"copies": 0, "hardlinks": 0')&&selector.includes('"provider_requests": 0, "native_processes": 0'));
 check("companion real outcome and previous costs retained",selector.includes('"original_external_A0_outcome": validation["original_observed_outcome"]')&&selector.includes('"prior_original329_budget_contract": spec["component"]["prior_budget"]')&&selector.includes('attempt["status"] == result["status"] == acceptance["status"]'));
 check("companion optional full-primary-first budget",selector.includes('PRIMARY_UPLOAD_OUTCOME") == "success"')&&selector.includes("3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60")&&workflow.indexOf("id: primary")<workflow.indexOf("id: compact")&&(workflow.match(/continue-on-error: true/g)||[]).length===2);
 check("workflow native scope and permissions unchanged",workflow.includes("timeout-minutes: 60")&&workflow.includes("  contents: read\n  actions: read")&&workflow.includes("cancel-in-progress: false")&&!workflow.includes("write"));
 check("source pins propagate to activation/workflow",act.controller_git_blob===id(host).computed_git_blob&&act.spec_git_blob===get("/host-spec.json").after.record.computed_git_blob&&act.workflow_git_blob===id(workflow).computed_git_blob&&act.selector_git_blob===id(selector).computed_git_blob&&workflow.includes(id(host).computed_git_blob)&&workflow.includes(id(selector).computed_git_blob)&&host.includes('SPEC_GIT = "'+act.spec_git_blob+'"'));
 check("selector in complete source preflight",host.includes('w["companion_path"]: selector_record')&&host.includes('activation["selector_git_blob"]')&&selector.includes("len(expected_sources) == 46"));
 check("Python lexical boundaries closed, not a parser execution",balanced(host)&&balanced(selector));
 check("authoring performed no original/native/ref actions",Object.values(input.operations).every(x=>x===0)&&input.actual_parent_observations.bound===false&&Object.values(input.actual_current_execution).every(x=>x===null)&&Object.values(input.actual_output).every(x=>x===null));
 return {schema:"p196-six-retry-future-a0-complete-source-checks-v1",status:"PASS_SOURCE_ONLY_COMPLETE_PARAMETERIZED_LOGIC",checks_passed:checks.length,checks,full_pairs:6,stages,positions,actual_authority_bound:false,activation_ready:false,source_logic_complete:true,component_suite_reruns:0,provider:0,native:0,refs:0,python:0,python_AST:0,qualification:"Complete source/inverse and known producer-interface verification only. No future original bytes or execution are invented. Root must bind genuine observed parent metadata and a real activation separately."};
 function method(raw,name){const m=new RegExp("^    def "+name+"\\(","m").exec(raw);if(!m)return null;const tail=raw.slice(m.index+1);const e=/\n(?:    def |def |class )/.exec(tail);return raw.slice(m.index,e?m.index+1+e.index:raw.length);}
 function balanced(text){let q=null,t=false,c=false,stack=[];for(let i=0;i<text.length;){const x=text[i];if(c){if(x==="\n")c=false;i++;continue;}if(q){if(x==="\\"){i+=2;continue;}if(t?text.slice(i,i+3)===q.repeat(3):x===q){i+=t?3:1;q=null;t=false;continue;}if(!t&&x==="\n")return false;i++;continue;}if(x==="#"){c=true;i++;continue;}if(x==="'"||x==='"'){q=x;t=text.slice(i,i+3)===x.repeat(3);i+=t?3:1;continue;}if("([{".includes(x))stack.push(x);if(")]}".includes(x)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(x))return false;}i++;}return q===null&&stack.length===0;}
}
