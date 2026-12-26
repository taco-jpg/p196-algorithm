function verifyOriginal18R95BootstrapSource(input) {
  "use strict";
  const U = new Function(input.exact_byte_utility + ";return P196RawDataBytes;")();
  const checks = [];
  const canonical = value => JSON.stringify(value && typeof value === "object" ? (Array.isArray(value) ? value.map(x=>JSON.parse(canonical(x))) : Object.fromEntries(Object.keys(value).sort().map(k=>[k,JSON.parse(canonical(value[k]))]))) : value);
  const eq = (a,b)=>canonical(a)===canonical(b);
  function check(id, condition, evidence) {
    checks.push({id, pass:!!condition, evidence});
  }
  function contains(id, text, snippets) {
    snippets.forEach((s,i)=>check(id+"."+String(i+1),text.includes(s),s));
  }
  const raw = input.selected;
  const spec = JSON.parse(raw.spec), activation = JSON.parse(raw.activation);
  const scope = JSON.parse(input.baseline_texts.scope);
  const childSpec = JSON.parse(input.baseline_texts.spec);
  const template = JSON.parse(input.baseline_texts.inactive_binding);
  const origin = JSON.parse(input.baseline_texts.runtime_origin);
  const reviewed = JSON.parse(input.child_reviewed_index_text);
  const baseline = input.immutable_child_baseline;
  const code = raw.controller, workflow = raw.workflow;
  const lines = code.split("\n");
  function block(name, indent=0) {
    const prefix = " ".repeat(indent)+"def "+name+"(";
    const begin = lines.findIndex(x=>x.startsWith(prefix));
    if(begin<0) return "";
    let end=begin+1;
    while(end<lines.length) {
      const line=lines[end];
      if(line.trim() && !line.trimStart().startsWith("#")) {
        const n=line.length-line.trimStart().length;
        if(n<=indent && /^(?:def |class |if __name__)/.test(line.trimStart()))break;
      }
      end++;
    }
    return lines.slice(begin,end).join("\n");
  }
  function ordered(id,text,tokens) {
    let prev=-1;
    for(let i=0;i<tokens.length;i++){
      const pos=text.indexOf(tokens[i],prev+1);
      check(id+"."+String(i+1),pos>prev&&pos>=0,{token:tokens[i],position:pos});
      prev=pos;
    }
  }
  check("input.source_only",input.source_read_only===true && input.original_runtime_zip_or_manifest_acquired===false && input.current295_archive_acquired===false && input.python_or_lean_or_host_executed===false,"No native or provider execution by independent reviewer.");
  for(const name of ["controller","spec","workflow","activation"]) {
    const identity=U.rawIdentity(U.utf8Encode(raw[name],U.LIMITS.logical_record_bytes));
    for(const key of ["bytes","computed_git_blob","sha256"])check("selected."+name+"."+key,identity[key]===input.selected_records[name][key],identity[key]);
    check("selected."+name+".readback",input.selected_records[name].readback==="EXACT","Saved immutable Git blob readback.");
  }
  check("child.prior_review",baseline.selected_child_review.git_blob==="81002add365b50087c38802b32fb12a758d8963a" && reviewed.independent.total_passed===1134 && reviewed.source_mutation_requested===false,"Complete prior source review retained.");
  const current=baseline.current_file_records.map(x=>({path:x.path,...x.record}));
  const childRows=new Map(spec.child.files.map(x=>[x.path,x]));
  check("child.count30",spec.child.files.length===30&&childRows.size===30,"29 runtime reads plus one inactive binding template.");
  for(const row of current) {
    const item=childRows.get(row.path);
    check("child.route."+row.path,!!item,row.path);
    if(item) for(const key of ["bytes","computed_git_blob","sha256"])check("child.pin."+row.path+"."+key,item[key]===row[key],{expected:row[key],actual:item[key]});
  }
  const bindingIdentity=U.rawIdentity(U.utf8Encode(input.baseline_texts.inactive_binding,U.LIMITS.logical_record_bytes));
  const bindingRow=childRows.get(spec.child.binding_template_path);
  check("child.binding_template.extra",bindingRow!==undefined&&!current.some(x=>x.path===spec.child.binding_template_path),spec.child.binding_template_path);
  if(bindingRow)for(const k of ["bytes","sha256","computed_git_blob"])check("child.binding_template."+k,bindingRow[k]===bindingIdentity[k],bindingIdentity[k]);
  check("child.binding_template.inactive",template.state==="UNBOUND_INACTIVE"&&template.runtime_root===null&&template.job_id===null,"The previous unbound template is retained literally.");
  check("child.author_index",spec.child.author_index===baseline.selected_child_author_index,spec.child.author_index);
  check("child.reviewed_index",spec.child.reviewed_index===baseline.selected_child_review.git_blob,spec.child.reviewed_index);
  const scopeCounts={new_modules:6,new_endpoints:8,new_arguments:110,accepted_dependencies:15,infrastructure_regenerations:4,infrastructure_interfaces:39,infrastructure_arguments:199,infrastructure_new_mathematical_credit:0,retained_current_products:322,retained_current_keys:46,retained_current_ledger_bytes:16516,original295_provider_requests:1,original291_provider_requests:0,child_component_runtime_provider_requests:0,all_selected_bytes_unchanged:true};
  for(const [key,value]of Object.entries(scopeCounts))check("child.scope."+key,spec.child[key]===value,{actual:spec.child[key],expected:value});
  const parent=childSpec.parent.artifact;
  for(const [key,k]of [["original295_artifact_id","id"],["original295_sha256","sha256"],["original295_bytes","bytes"]])check("child.original295."+key,spec.child[key]===parent[k],parent[k]);
  check("child.scope_selected",childRows.get(spec.child.scope_path).computed_git_blob===U.rawIdentity(U.utf8Encode(input.baseline_texts.scope,U.LIMITS.logical_record_bytes)).computed_git_blob,"Frozen amended scope821468 retained.");
  const runtimeKeys=["source_descriptor_git","manifest_relative_path","manifest_sha256","regular_file_count","checker_commit","lean_relative_path","checker_relative_path","lean_sha256","checker_sha256","standard_imports","expected_version","tool_builds"];
  runtimeKeys.forEach(k=>check("runtime.scope."+k,eq(spec.runtime[k],scope.runtime[k]),scope.runtime[k]));
  const provider=origin.providers.runtime;
  const rtValues={artifact_id:provider.artifact_id,run_id:provider.run_id,source_commit:provider.source_commit,zip_sha256:provider.sha256,zip_max_bytes:provider.download_limit_bytes,tar_member:origin.runtime.tar_member,tar_sha256:origin.runtime.tar_sha256,manifest_member:origin.runtime.manifest_member,manifest_sha256:origin.runtime.manifest_sha256,checker_commit:origin.runtime.checker_commit,regular_file_count:origin.runtime.regular_file_count};
  Object.entries(rtValues).forEach(([k,v])=>check("runtime.origin."+k,eq(spec.runtime[k],v),v));
  for(const[k,v]of Object.entries({zip_exact_bytes:null,original_archive_endpoint_requests:1,object_storage_transfers:1,host_runtime_provider_requests:1,unchanged_child_scope_provider_requests:0,elan_installations:0,compatibility_relabeling:false,alternative_runtime_allowed:false}))check("runtime.accounting."+k,spec.runtime[k]===v,v);
  check("runtime.no_false_current_materialization",reviewed.readiness.native_ready===false&&reviewed.readiness.raw_manifest_held===false&&reviewed.readiness.regular_files===4672,"Prior review remains source-only; live bootstrap must establish the runtime.");
  check("runtime.origin_body_pin",U.rawIdentity(U.utf8Encode(input.baseline_texts.runtime_origin,U.LIMITS.logical_record_bytes)).computed_git_blob===spec.runtime.source_descriptor_git,spec.runtime.source_descriptor_git);
  const activationValues={schema:"p196-original18-r95-child295-activation-v1",state:"INACTIVE_SOURCE_ONLY",repository:spec.repository,branch:spec.branch,workflow_name:spec.workflow.name,job_key:spec.workflow.job_key,job_name:spec.workflow.job_name,workflow_path:spec.workflow.active_path,workflow_git_blob:input.selected_records.workflow.computed_git_blob,host_spec_git_blob:input.selected_records.spec.computed_git_blob,host_controller_git_blob:input.selected_records.controller.computed_git_blob,child_author_index:spec.child.author_index,child_review_index:spec.child.reviewed_index,runtime_artifact_id:17786433755,child295_artifact_id:17936872470,base_commit:null,root_input_review:null};
  check("activation.complete_keys",eq(Object.keys(activation).sort(),Object.keys(activationValues).sort()),Object.keys(activation));
  Object.entries(activationValues).forEach(([k,v])=>check("activation."+k,activation[k]===v,v));
  for(const[k,v]of Object.entries(spec.future))check("future.null."+k,v===null,"Not invented before Root binding.");
  check("controller.spec_literal",code.includes('SPEC_GIT = "'+input.selected_records.spec.computed_git_blob+'"'),input.selected_records.spec.computed_git_blob);
  contains("safe_paths",block("safe_relative"),["len(name) <= 4096",'and "\\\\" not in name','"\\0" not in name',"not p.is_absolute()","str(p) == name",'all(x not in ("", ".", "..") for x in p.parts)']);
  contains("safe_roots",block("root_directory"),["Path(value).is_absolute()","stat.S_ISDIR(st.st_mode) and not part.is_symlink()","path.resolve(strict=True)"]);
  contains("file_identity",block("file_record"),["os.O_NOFOLLOW","fingerprint(os.fstat(stream.fileno())) == fingerprint(before)","total <= maximum","fingerprint(before) == fingerprint(end_fd)","== fingerprint(after)"]);
  contains("new_output",block("new_bytes"),["safe_parents(path, root, create=True)","not path.exists() and not path.is_symlink()","os.O_EXCL | os.O_NOFOLLOW","os.fsync(stream.fileno())"]);
  contains("current_environment",block("current_environment"),[
    'env.get("GITHUB_REPOSITORY") == spec["repository"]','env.get("GITHUB_EVENT_NAME") == "push"',
    'env.get("GITHUB_REF") == "refs/heads/" + spec["branch"]','env.get("GITHUB_RUN_ATTEMPT") == "1"',
    'env.get("GITHUB_WORKFLOW") == w["name"]','env.get("GITHUB_JOB") == w["job_key"]',
    'env.get("GITHUB_WORKFLOW_REF") ==','env.get("GITHUB_WORKFLOW_SHA") == source',
    're.fullmatch("[1-9][0-9]*", run)','"run_id": int(run)'
  ]);
  contains("source_preflight",block("source_preflight"),[
    'HERE == workspace / safe_relative(w["host_directory"])','set(activation) == keys',
    '"ROOT_BOUND_FOR_ONE_RUNTIME_AND_CHILD295"','("base_commit", "root_input_review")',
    'activation["host_controller_git_blob"] == self_rec["computed_git_blob"]',
    'active_raw == inactive_raw and active_rec == inactive_rec',
    'parents == [env["source_commit"], activation["base_commit"]]',
    'actual_changes == {w["active_path"]: "A", w["activation_path"]: "M"}',
    '["status", "--porcelain=v1", "--untracked-files=all"]',
    'template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None, root_input_review=None)',
    'json.loads(base_activation_raw.decode("utf-8")) == template',
    'require(len(selected) == 30','expected_record(rec, row, name)',
    'tracked[name][1] == row["computed_git_blob"]','ast.parse(raw.decode("utf-8"), filename=name)',
    'not binding_path.exists() and not binding_path.is_symlink()',
    'child_spec["source_activation_blockers"] == []',
    'scope["runtime"]["provider_requests"] == 0','wrapper.exact_scope(child_spec, scope)'
  ]);
  const jobs=block("job_metadata",4);
  ordered("metadata.durable_count",jobs,['self.counts["current_job_metadata_request_attempts"] = 1','self.event("CURRENT_JOB_METADATA_REQUEST_STARTED")','urllib.request.Request(url']);
  contains("metadata.actual_fields",jobs,['response.status == 200 and response.geturl() == url','total <= contract["maximum_bytes"]','data["total_count"] == 1','len(data["jobs"]) == 1','type(job.get("id")) is int and job["id"] > 0','job["run_id"] == run_id','"head_sha": self.source_receipt["source_commit"]','"workflow_name": self.spec["workflow"]["name"]','"head_branch": self.spec["branch"], "status": "in_progress"','job.get(key) == value','"/actions/jobs/" + str(job["id"])']);
  check("metadata.endpoint",spec.current_job_metadata.endpoint_template==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/{run_id}/attempts/1/jobs?per_page=100",spec.current_job_metadata.endpoint_template);
  for(const[k,v]of Object.entries({requests:1,maximum_bytes:2097152,timeout_seconds:30,expected_jobs:1,attempt_is_bound_by_endpoint:true,original_provider_metadata_calls:0}))check("metadata.spec."+k,spec.current_job_metadata[k]===v,v);
  const response=block("runtime_response",4);
  ordered("runtime.request_count",response,['self.counts["runtime_archive_endpoint_request_attempts"] = 1','self.event("R95_RUNTIME_ORIGINAL_REQUEST_STARTED"','urllib.request.Request(url']);
  contains("runtime.redirect",response,['require(error.code == 302','response.close()','parsed.scheme == "https"','parsed.username is None and parsed.password is None','parsed.port in (None, 443)','self.counts["runtime_object_storage_transfer_attempts"] = 1','urllib.request.Request(location, headers={"User-Agent":','response.status != 200']);
  const download=block("acquire_runtime",4);
  ordered("runtime.partial_before_request",download,["os.open(partial,","response = self.runtime_response(token)"]);
  contains("runtime.download",download,['total <= rt["zip_max_bytes"]','total == int(length)','sha.hexdigest() == rt["zip_sha256"]','partial.rename(final)','self.archive_record = file_record(final','self.archive_record["bytes"] == total']);
  const extract=block("extract_runtime",4);
  contains("zip.extraction",extract,['not self.runtime.exists() and not self.runtime.is_symlink()','len(infos) <= limits["runtime_zip_members"]','name not in members and info.orig_filename == info.filename','not info.flag_bits & 1','rt["manifest_sha256"], limits["runtime_manifest_bytes"]','rt["tar_sha256"], rt["zip_max_bytes"]']);
  contains("manifest.exact",extract,[
    'manifest["checker_commit"] == rt["checker_commit"]','manifest["p196_compilations"] == 0','manifest["p196_replays"] == 0',
    'rel.parts[0] == "runtime" and name not in expected','type(row["bytes"]) is int and row["bytes"] >= 0',
    'regular == rt["regular_file_count"] == 4672','total_bytes <= limits["runtime_total_file_bytes"]',
    'not any(name in leaves for name in directories)'
  ]);
  contains("tar.extraction",extract,[
    'tarfile.open(tar_path, "r|gz")','raw_name[2:] if raw_name.startswith("./") else raw_name',
    'rel.parts[0] == "runtime" and name not in seen','safe_parents(target, self.runtime, create=True)',
    'require(name in directories','require(name in expected',
    '(item.isfile() and row["type"] == "file")','(item.issym() and row["type"] == "symlink")',
    'item.linkname == row["target"]','resolved.is_relative_to(self.runtime)',
    'item.size == row["bytes"]','count == row["bytes"] and sha.hexdigest() == row["sha256"]',
    'seen_leaves == leaves and extracted_bytes == total_bytes','os.symlink(value, target)',
    'self.g.runtime_inventory(self.scope, self.runtime, True)','raw_checked == raw'
  ]);
  ordered("tar.links_after_regular",extract,["with tarfile.open(", "require(seen_leaves == leaves", "for target, value in links:", "self.g.runtime_inventory("]);
  const binding=block("bind_child",4);
  contains("binding.real",binding,[
    'self.job is not None and self.runtime_receipt is not None and self.archive_record is not None',
    'state="ROOT_BOUND_FOR_STANDALONE_RUN"','source_commit=self.source_receipt["source_commit"]',
    'base_commit=self.activation["base_commit"]','run_id=self.source_receipt["run_id"], job_id=self.job["job_id"], attempt=1',
    'runtime_root=str(self.runtime), root_input_review=review','"kind": "ROOT_VERIFIED_CHILD_CARRIER"',
    '"record_git_blob": self.spec["child"]["reviewed_index"]','binding["child295_intake"].update(enabled=True, root_input_review=review)',
    'binding["historical_compatibility_record"] is None','"REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES"',
    'wrapper.check_binding(self.g, self.scope, raw, child_spec, self.tmp)','new_bytes(path, raw, self.workspace, readonly=True)',
    '"original295_request_attempts_before_child": 0','"native_acceptance_claimed": False'
  ]);
  ordered("bootstrap.order",block("execute",4),["self.job_metadata(token)","self.acquire_runtime(token)","self.extract_runtime(archive)","self.bind_child()"]);
  const collect=block("collect_host");
  ordered("collection.early_counts",collect,['candidates = sorted((out / "receipts").glob','child_original = tmp /','child_original.rename(child_destination)','for directory, dirs, names in os.walk(out']);
  contains("collection.custody",collect,[
    'counts = None','child_count = None','child_count_known = False',
    'event["runtime_object_storage_transfer_attempts"] <=','root_directory(str(child_original))',
    'child_original.stat().st_dev == out.stat().st_dev','child_original.rename(child_destination)',
    'fallback = child_original.exists()','known = child_collection["request_count_known"]',
    '(not known and measured is None)','"historical_absolute_receipt_paths_not_rewritten": True',
    '"duplicate_child_archive_copy_attempted": False','os.walk(out, followlinks=False)',
    'prefix + name in records and records[prefix + name] == rec','observed_child_paths == expected_child_paths',
    'child_acceptance[key] == ready[key]','status["exit_code"] == 0',
    'child_acceptance["new_full_endpoints"] == 8','child_acceptance["new_explicit_arguments"] == 110',
    'child_acceptance["canonical_ledger_entries_added"] == 0',
    'runtime_complete and child_complete and child_count_known and child_count == 1',
    'child_collection["status"] == "COMPLETE_CUSTODY_INVENTORY"',
    '"native_acceptance_claimed_by_collector": False','if errors or not complete or fallback:'
  ]);
  const childWrapper=input.baseline_texts.wrapper;
  const childCollector=input.baseline_texts.collector;
  for(const key of ["new_standalone_modules","new_same_object_replays","new_full_endpoints","new_explicit_arguments","retained_current_products","retained_current_module_descriptors","infrastructure_source_regenerations","infrastructure_new_mathematical_credit","canonical_ledger_entries_added"])
    check("collector.acceptance_key."+key,childWrapper.includes('"'+key+'":') && collect.includes('child_acceptance["'+key+'"]'),key);
  for(const key of ["request_count_known","original295_request_count","files","copied_files","unverified_diagnostic_files","custody_errors","whole_original295_identity_verified"])
    check("collector.child_collection_key."+key,childCollector.includes('"'+key+'":')&&collect.includes('child_collection["'+key+'"]'),key);
  contains("workflow.gates",workflow,[
    'fetch-depth: 2','sparse-checkout-cone-mode: false','**/AGENTS.md',
    'timeout-minutes: 60','cancel-in-progress: false','PYTHONDONTWRITEBYTECODE: "1"',
    'ast.parse(raw.decode("utf-8"), filename=name)','bootstrap_host.py" preflight',
    'bootstrap_host.py" prepare','run_child295.py" run-bound','collect_child295.py" collect',
    'bootstrap_host.py" collect','include-hidden-files: true','compression-level: 0',
    'child_fallback=true','child_fallback=false'
  ]);
  ordered("workflow.phase_order",workflow,['bootstrap_host.py" preflight','bootstrap_host.py" prepare','run_child295.py" run-bound','collect_child295.py" collect','bootstrap_host.py" collect','uses: actions/upload-artifact@v4']);
  check("workflow.exact_trigger",workflow.includes("paths:\n      - "+spec.workflow.active_path+"\npermissions:"),spec.workflow.active_path);
  const workflowSourcePins={'bootstrap_host.py':input.selected_records.controller.computed_git_blob,'host-spec.json':input.selected_records.spec.computed_git_blob};
  Object.entries(workflowSourcePins).forEach(([n,p])=>check("workflow.source_pin."+n,workflow.includes('"'+n+'": "'+p+'"'),p));
  const paths=[...spec.child.files.map(x=>x.path),spec.workflow.controller_path,spec.workflow.spec_path,spec.workflow.activation_path,spec.workflow.inactive_path,spec.workflow.active_path];
  const prefixes=[spec.child.publication_directory+"/",spec.workflow.host_directory+"/"];
  for(const p of paths)check("checkout.coverage."+p,p===spec.workflow.active_path||prefixes.some(x=>p.startsWith(x)),p);
  const limitValues={runtime_prepare_wall_seconds:600,runtime_download_wall_seconds:300,http_call_seconds:30,metadata_wall_seconds:30,runtime_zip_members:512,runtime_tar_members:20000,runtime_total_file_bytes:8589934592,runtime_manifest_bytes:8388608,child_wall_seconds:1800,child_cpu_seconds:1800,child_audit_seconds:60,child_compiler_seconds:30,child_cleanup_seconds:3,virtual_memory_bytes:8589934592,threads:1,default_stack_unchanged:true,child_collection_wall_seconds:300,host_collection_wall_seconds:300};
  for(const[k,v]of Object.entries(limitValues))check("limits."+k,spec.limits[k]===v,v);
  contains("workflow.resource_caps",workflow,['ulimit -v 8388608','ulimit -t 600','ulimit -t 1800','ulimit -t 300','600s python3','1800s python3','300s python3']);
  check("workflow.default_stack_retained",!workflow.includes("ulimit -s"),"No stack override.");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-original18-r95-child295-bootstrap-independent-source-checks-v1",
    status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_NO_NATIVE_OR_PROVIDER",
    passed:checks.length-failed.length,failed:failed.length,checks,
    qualifications:{runtime_archive_body_not_acquired:true,runtime_manifest_body_not_acquired:true,original295_not_acquired:true,python_ast_not_executed_by_reviewer:true,mathematical_scope_unchanged:true,root_activation_required:true,full_author_inverse_and_reproduction_pending:true}};
}