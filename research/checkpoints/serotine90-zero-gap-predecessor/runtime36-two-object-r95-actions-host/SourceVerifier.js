function verifyRetained317InteroperabilityHost(input) {
  "use strict";
  const U=new Function(input.byte_utility+";return P196RawDataBytes;")();
  const checks=[];
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  function check(name,ok){checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw Error(name);}
  const inv=input.inverse,pool=inv.source_pool;
  const rows=new Map(inv.files.map(r=>[r.path,r]));
  const text=p=>pool[rows.get(p).after_ref].body;
  const record=p=>pool[rows.get(p).after_ref].record;
  const base="research/checkpoints/serotine90-zero-gap-predecessor/runtime36-two-object-r95-actions-host";
  const cb="research/checkpoints/serotine90-zero-gap-predecessor/runtime36-two-object-r95-interoperability";
  const host=text(base+"/interop_host.py"),spec=JSON.parse(text(base+"/host-spec.json"));
  const workflow=text(base+"/workflow.inactive.yml"),activation=JSON.parse(text(base+"/run-activation.json"));
  const component=text(cb+"/interoperability.py"),cs=JSON.parse(text(cb+"/interop-spec.json"));
  const binding=JSON.parse(text(cb+"/run-binding.inactive.json"));
  const transport=text(base+"/helpers/custody_transport.py"),runtime=text(base+"/helpers/exact_r95.py");
  const producer=JSON.parse(input.prior_producer_spec.body),parent=spec.parent;
  const raw=Object.fromEntries(Object.entries(input.observed317_raw86).map(([k,v])=>[k,U.parseLosslessJSON(
      k.endsWith(".json")?v.body:"null").value]));
  const acceptance=raw["continuation-acceptance.json"];
  function pythonDelimiters(body) {
    let quote=null,triple=false,escaped=false,comment=false,stack=[];
    for(let j=0;j<body.length;j++) {
      const c=body[j];
      if(comment){if(c==="\n")comment=false;continue;}
      if(quote){
        if(escaped){escaped=false;continue;}
        if(c==="\\"){escaped=true;continue;}
        if(triple&&body.slice(j,j+3)===quote.repeat(3)){j+=2;quote=null;triple=false;continue;}
        if(!triple&&c===quote){quote=null;continue;}
        if(!triple&&c==="\n")throw Error("Unclosed single-line Python string");
        continue;
      }
      if(c==="#"){comment=true;continue;}
      if(c==="'"||c==='"'){quote=c;triple=body.slice(j,j+3)===c.repeat(3);if(triple)j+=2;continue;}
      if("([{".includes(c))stack.push(c);
      if(")]}".includes(c)){const wanted={")":"(","]":"[","}":"{"}[c];if(stack.pop()!==wanted)throw Error("Python delimiter mismatch");}
    }
    return !quote&&stack.length===0;
  }
  function block(source,name) {
    const re=new RegExp("^(    )?def "+name.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"\\(","m");
    const found=re.exec(source);if(!found)throw Error("Missing function "+name);
    const indent=found[1]||"",tail=source.slice(found.index+found[0].length);
    const next=new RegExp("^"+indent+"(?:def |class )","m").exec(tail);
    return source.slice(found.index,next?found.index+found[0].length+next.index:source.length);
  }
  function chainFields(source,label,obj,expression) {
    const re=new RegExp(expression+'((?:\\["[^"]+"\\])+)',"g");
    const found=[...source.matchAll(re)];
    let count=0;
    for(const match of found){
      const keys=[...match[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);
      let value=obj;
      for(const key of keys){if(value===null||typeof value!=="object"||!Object.prototype.hasOwnProperty.call(value,key))throw Error(label+" missing "+keys.join("."));value=value[key];}
      count++;
    }
    check("actual-nested-field-closure:"+label,count>0);
    return count;
  }
  check("source-only-no-execution",input.source_only&&input.python_ast_execution===false
        &&input.native_execution===false&&input.provider_actions===0&&input.ref_actions===0);
  check("complete23-file-inverse",inv.files.length===23&&rows.size===23&&inv.counts.unchanged_component===17
        &&inv.counts.literal_helper_copies===2&&inv.counts.new_host_files===4);
  for(const [key,r] of Object.entries(pool))
    check("exact-complete-source-pool:"+key,same(ident(r.body),r.record)&&key===r.record.computed_git_blob);
  let stages=0;
  for(const row of inv.files){
    let value=row.before_ref===null?"":pool[row.before_ref].body;
    for(const stage of row.stages){
      const before=stage.before_ref?pool[stage.before_ref].body:stage.before;
      const after=stage.after_ref?pool[stage.after_ref].body:stage.after;
      check("forward:"+row.path+":"+stages,value.slice(stage.offset_utf16,stage.offset_utf16+before.length)===before);
      value=value.slice(0,stage.offset_utf16)+after+value.slice(stage.offset_utf16+before.length);stages++;
    }
    check("whole-forward:"+row.path,value===pool[row.after_ref].body);
    for(const stage of [...row.stages].reverse()){
      const before=stage.before_ref?pool[stage.before_ref].body:stage.before;
      const after=stage.after_ref?pool[stage.after_ref].body:stage.after;
      if(value.slice(stage.offset_utf16,stage.offset_utf16+after.length)!==after)throw Error("inverse span "+row.path);
      value=value.slice(0,stage.offset_utf16)+before+value.slice(stage.offset_utf16+after.length);
    }
    check("whole-inverse:"+row.path,value===(row.before_ref===null?"":pool[row.before_ref].body));
    if(row.donor)check("literal-helper-donor:"+row.path,row.donor.body_ref===row.after_ref&&same(row.donor.record,record(row.path)));
  }
  check("all13-source-stages",stages===13&&inv.counts.stages===13);
  for(const r of inv.files.filter(x=>x.path.endsWith(".py")))
    check("bounded-Python-delimiters:"+r.path,pythonDelimiters(text(r.path)));
  check("unchanged-component0259",record(cb+"/interoperability.py").computed_git_blob==="0259b6b7be728c7d28f54e14c0af3c89dca3f99c");
  check("unchanged-component-specadaac",record(cb+"/interop-spec.json").computed_git_blob==="adaac70c5e7033e8f1205ea77e8afc17f5996043");
  check("unchanged-inactive-component",record(cb+"/run-binding.inactive.json").computed_git_blob==="e768c56a6ca6789cefd972e10b1fd2b109c87df2");
  check("literal-transport-cfac",record(base+"/helpers/custody_transport.py").computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
  check("literal-runtime9508",record(base+"/helpers/exact_r95.py").computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  check("literal-c7b3-690-engine",record(cb+"/helpers/standalone_gate.py").computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"
    &&record(cb+"/helpers/export_stage_bytes.py").computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  check("historical-producer-spec",same(ident(input.prior_producer_spec.body),input.prior_producer_spec.record)
    &&input.prior_producer_spec.record.computed_git_blob==="6d47eab85ce419b9deb1276663e1b27b66cbde16");
  check("historical-producer-workflow",same(ident(input.prior_producer_workflow.body),input.prior_producer_workflow.record)
    &&input.prior_producer_workflow.record.computed_git_blob==="ca9c61428bdefe6d14cf3e52c00f3a521fc1503e");
  check("fixed-real317-identity",parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356"
    &&parent.base_commit==="aef991d88fea5717eea4c0caec130141e3aef7d3"&&parent.run_id===52043087589
    &&parent.job_id===160916187701&&parent.attempt===1&&parent.artifact.id===17949691791
    &&parent.artifact.bytes===4717784413&&parent.artifact.sha256==="c97b4bc39b15e922df9d847a141620c3e84dd252813e55c384ecc8c297d75d79");
  check("component-parent-identical",same(Object.fromEntries(Object.keys(cs.admitted_parent).map(k=>[k,parent[k]])),cs.admitted_parent)
    &&same(binding.parent,cs.admitted_parent));
  check("binding-byte-pin-known-not-fetched",parent.binding.bytes===212644
    &&pin(parent.binding).computed_git_blob==="1e013147edc41c8c3a235ac1ab647c87609a3cf6"
    &&parent.binding.sha256==="43dcebf57d6450e478c3c51cb1171d684aed4f92c15d30e4a18f0a5cbd341712");
  check("no-archive-git-invention",parent.carrier_record.git_blob===undefined&&parent.carrier_record.computed_git_blob===undefined);
  check("all-current-authority-unbound",Object.values(spec.future).every(x=>x===null)
    &&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null
    &&activation.state==="INACTIVE_SOURCE_ONLY");
  check("exact-component-counts",same(
    {replays:spec.counts.object_replays,audits:spec.counts.full_audit_files,endpoints:spec.counts.full_endpoints,args:spec.counts.explicit_arguments},
    {replays:2,audits:2,endpoints:8,args:68})&&spec.counts.source_compiles===0&&spec.counts.parent_replays===0
    &&spec.counts.new_mathematical_credit===0&&spec.counts.native_stages===4);
  check("known25to27-60to68",spec.counts.parent_objects===25&&spec.counts.final_objects===27
    &&spec.counts.parent_context_files===60&&spec.counts.final_context_files===68);
  check("same-R95-provenance",Object.entries(cs.runtime).every(([k,v])=>same(spec.runtime[k],v))
    &&spec.runtime.current_runtime_provider_requests===0&&spec.runtime.tool_builds===0
    &&spec.runtime.zip_sha256===producer.runtime.zip_sha256&&spec.runtime.tar_sha256===producer.runtime.tar_sha256);
  check("source19-closure",spec.source_files.length===19&&new Set(spec.source_files.map(x=>x.path)).size===19);
  for(const f of spec.source_files)
    check("selected-source-pin:"+f.path,rows.has(f.path)&&same(pin(record(f.path)),pin(f)));
  check("hardcoded-spec-helper-pins",host.includes('SPEC_GIT = "'+record(base+"/host-spec.json").computed_git_blob+'"')
    &&host.includes('"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"')
    &&host.includes('"computed_git_blob":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"'));
  check("all-final-controller-workflow-pins",activation.controller_git_blob===record(base+"/interop_host.py").computed_git_blob
    &&activation.spec_git_blob===record(base+"/host-spec.json").computed_git_blob
    &&activation.workflow_git_blob===record(base+"/workflow.inactive.yml").computed_git_blob
    &&workflow.includes(activation.controller_git_blob)&&workflow.includes(activation.spec_git_blob));
  const expectedSources={
    [producer.workflow.controller_path]:record(base+"/helpers/custody_transport.py"),
    [producer.workflow.spec_path]:input.prior_producer_spec.record,
    [producer.workflow.inactive_path]:input.prior_producer_workflow.record
  };
  for(const r of [...Object.values(producer.frozen),producer.effective_scope,
      {path:producer.source_decision.path,...producer.source_decision.selected_source}])
    expectedSources[r.path]=pin(r);
  check("real-producer13-source-dictionary",Object.keys(parent.source_records).length===13
    &&same(Object.fromEntries(Object.entries(expectedSources).map(([k,v])=>[k,pin(v)])),parent.source_records));
  check("exact-physical-source-snapshot-routes",host.includes('"source/" + name.replace("/", "__")')
    &&host.includes('"parent-source/" + name')&&host.includes('source["source_records"] == p["source_records"]'));
  check("actual-upload-root-observed",parent.upload_prefix===producer.paths.output_directory+"/"
    &&parent.regular_files===813&&parent.payload_files===812
    &&input.observed317_upload_lines.some(x=>x.includes("root directory")&&x.includes("/home/runner/work/_temp"))
    &&input.observed317_upload_lines.some(x=>x.includes("813 files uploaded")));
  check("prior314-retained-not-relabelled",same(parent.prior314_artifact,producer.parent.artifact)
    &&parent.whole_prior_archive_member==="original/original314.zip"
    &&host.includes('b["whole_parent_artifact"] == p["prior314_artifact"]')
    &&host.includes('held["artifact_id"] == p["prior314_artifact"]["id"]'));
  check("exact-raw86-complete",Object.keys(parent.raw86).length===86&&Object.keys(input.observed317_raw86).length===86);
  for(const [name,r] of Object.entries(input.observed317_raw86))
    check("authentic-raw86:"+name,same(ident(r.body),r.record)&&same(pin(r.record),pin(parent.raw86[name])));
  check("raw-acceptance-live-publication-join",same(pin(parent.acceptance_record),ident(input.observed317_raw86["continuation-acceptance.json"].body))
    &&text(cb+"/parent/continuation-acceptance.json")===input.observed317_raw86["continuation-acceptance.json"].body);
  check("whole60-source-object-pins",Object.keys(parent.final60_context).length===60
    &&same(Object.fromEntries(Object.entries(acceptance.final_context_records).map(([k,v])=>[k,pin(v)])),
            Object.fromEntries(Object.entries(parent.final60_context).map(([k,v])=>[k,pin(v)]))));
  for(const [name,rec] of Object.entries(parent.final60_context))
    check("final60-live-context:"+name,same(pin(rec),pin(acceptance.final_context_records[name])));
  check("whole-genuine16516-ledger",parent.ledger_record.bytes===16516
    &&pin(parent.ledger_record).computed_git_blob==="d0df78fd7bdc8be9ce4820b145f0f8ce7164e864"
    &&same(pin(parent.ledger_record),pin(acceptance.whole_genuine_current295_ledger))
    &&parent.ledger_member===producer.paths.original302_directory+"/"+producer.original302.current295_ledger.member);
  check("corrected-native-audit-execution-preserved",parent.final60_context["ImportedAudits/NewFull06.lean"].git_blob===
        "22f5e303aea7b727cf77e4961e3bf4501f4e81da");
  check("all-original-source-stat-epochs-remain-literal",host.includes("historical_stat_epochs_are_not_current_restoration_epochs")
    &&host.includes('validator.validate_parent_receipt(receipt)')&&host.includes('projected(v) for k, v in historical.items()'));

  const pf=block(host,"source_preflight"),auth=block(host,"import_parent_views"),
        parentCheck=block(host,"validate_parent_views"),bind=block(host,"actual_component_binding"),
        execute=block(host,"execute_component"),run=block(host,"run"),coll=block(host,"collect"),
        compact=block(host,"compact_selection"),runtimeUse=block(host,"materialize_runtime");
  check("exact-two-path-inactive-activation",pf.includes('len(delta) == 5')
    &&pf.includes('{w["active_path"]: "A", w["activation_path"]: "M"}')
    &&pf.includes('state="INACTIVE_SOURCE_ONLY", base_commit=None')
    &&pf.includes('root_host_review=None, fresh_carrier_clearance=None'));
  check("actual-source-clean-parent-guard",pf.includes('activation["base_commit"]')
    &&pf.includes('["rev-list", "--parents", "-n", "1", "HEAD"]')
    &&pf.includes('["status", "--porcelain=v1", "--untracked-files=all"]')
    &&pf.includes('Reviewed source changed after the clean base'));
  check("ast-import-gate-before-intake",pf.includes('ast.parse')&&pf.includes('component.load_spec()')
    &&run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)"));
  check("zero-old-inherited-native-calls",!host.includes("self.load_modules_and_scope(")
    &&!host.includes("self.authenticate_parent_and_original(")&&!host.includes("self.authenticate_retained311(")
    &&!host.includes("self.execute_remaining(")&&!host.includes("acquire_runtime(")
    &&!host.includes("runtime_response("));
  check("minimal-delegated-native-execution",execute.includes("self.component.Interoperability(self.scope")
    &&execute.includes("gate.run()")&&execute.includes("gate.close_receipt(failure)")
    &&execute.includes("not gate.export_errors")&&!execute.includes(".stage(")
    &&!host.includes("subprocess.run")&&!host.includes("Popen("));
  check("current-source-recheck-before-native",execute.indexOf('self.source["source_records"].items()')
    <execute.indexOf("self.component.Interoperability(")&&execute.includes('"pre-native source " + relative'));
  check("full-stage-failure-evidence-preserved",execute.includes("finally:")
    &&execute.includes("gate.close_receipt(failure)")&&host.includes('"native_failure": self.native_failure')
    &&component.includes('self.raw_exporter.collect_existing()'));
  check("single-acquisition-current317-only",spec.counts.parent_archive_endpoint_requests===1
    &&spec.counts.parent_storage_transfers===1&&spec.counts.current_job_metadata_requests===1
    &&host.includes('17949691791')&&spec.forbidden_artifact_ids.includes(17786433755)
    &&spec.forbidden_artifact_ids.includes(17948526424)&&!spec.forbidden_artifact_ids.includes(17949691791));
  check("whole813-safe-auth-before-semantics",run.indexOf("self.import_parent_views(archive)")<run.indexOf("self.validate_parent_views()")
    &&run.indexOf("self.validate_parent_views()")<run.indexOf("self.materialize_runtime()")
    &&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
  check("exact-full-member-set-no-exception",auth.includes('set(members) == set(b["files"]) | {p["binding"]["member"]}')
    &&auth.includes('len(authenticated) == 813')&&auth.includes('len(b["files"]) == 812')
    &&!auth.includes("missing_allowed")&&!auth.includes(".endswith("));
  check("binding-and-payload-auth-all3-fields",auth.includes('self.read_member(archive, members[p["binding"]["member"]], p["binding"])')
    &&auth.includes('set(rec) == {"bytes", "sha256", "computed_git_blob"}')
    &&auth.includes('self.stream_member(archive, info, b["files"][name], destination.get(name))'));
  check("flat-stream-no-recursive-zip-copies",auth.includes('destination.get(name)')
    &&auth.includes("for name, info in sorted(members.items())")
    &&!host.includes("TimedSeekReader")&&!host.includes("ZipFile(archive.open")
    &&!host.includes("extractall")&&!host.includes("os.link")&&!host.includes("copyfile"));
  check("known-layout-no-suffix-root-resolution",auth.includes('p["upload_prefix"], p["regular_files"]')
    &&parent.upload_prefix===producer.paths.output_directory+"/");
  check("parent-raw86-and-source13-exact-route",auth.includes('for name, rec in p["raw86"].items()')
    &&auth.includes('p["evidence_prefix"] + name')&&auth.includes('p["context_prefix"] + name')
    &&auth.includes('for name, rec in p["source_records"].items()'));
  check("no-partial-custody-promotion",auth.includes('b["custody_errors"] == []')
    &&auth.includes('b["unverified_diagnostic_files"] == {}')
    &&auth.includes('b["fallback_child_upload_required"] is False'));
  check("actual-source-run-job-joins",parentCheck.includes('job["id"] == p["job_id"]')
    &&parentCheck.includes('job["head_sha"] == p["source_commit"]')
    &&parentCheck.includes('all(native_binding[k] == v')
    &&parentCheck.includes('result["failure"] is None and result["native_failure"] is None'));
  check("current-host-binding-only-actual-runtime",bind.includes('for name in ("source_commit"')
    &&bind.includes('require(binding[name] is None')
    &&bind.includes('self.component.check_binding(binding, self.scope)')
    &&bind.includes('job_name=self.spec["workflow"]["job_key"]')
    &&bind.includes('whole_current_carrier_custody=str(self.out / self.spec["paths"]["archive"])'));
  check("parent-publication-live-raw-equality",parentCheck.includes("body == acceptance_raw")
    &&parentCheck.includes('root-admission.json')&&parentCheck.includes('independent-review.json')
    &&parentCheck.includes('self.component.exact_paths(self.inputs) == {'));
  check("same60-current-input-restoration-only",parentCheck.includes('self.component.exact_paths(self.parent_context) == set(historical)')
    &&auth.includes('"parent-context/" + name')&&!host.includes("ledger.update"));
  check("runtime4672-reuses-pinned-materializer",runtimeUse.includes("object.__new__(r95.RuntimeBootstrap)")
    &&runtimeUse.includes('adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}')
    &&runtimeUse.includes("adapter.extract_runtime(self.runtime_zip)")
    &&runtimeUse.includes("adapter.runtime, adapter.scope, adapter.g = self.runtime, self.scope, self.g"));
  check("full-originalR95-digests-retained",spec.runtime.zip_sha256==="5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"
    &&spec.runtime.tar_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"
    &&spec.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
    &&spec.runtime.regular_file_count===4672);
  check("finite-existing-native-limits-literal",cs.limits.overall_wall_seconds===1800
    &&cs.limits.overall_cpu_seconds===1800&&cs.limits.virtual_memory_bytes===8589934592
    &&cs.limits.per_audit_wall_seconds===60&&cs.limits.threads===1
    &&cs.limits.default_stack_unchanged===true);
  check("finite-host-prepare-download-collect",spec.limits.prepare_wall_seconds===1200
    &&spec.limits.download_wall_seconds===900&&spec.limits.http_seconds===30
    &&spec.limits.collection_wall_seconds===300&&spec.workflow.timeout_minutes===60);
  check("collector-counter-before-whole-hash",coll.indexOf('glob("request-event-*.json")')<coll.indexOf("for directory, dirs, names")
    &&coll.includes("files, unverified, errors, counts = {}, {}, [], None")
    &&coll.includes('"request_counts_known": counts is not None'));
  check("collector-primary-byte-retention",coll.includes("os.rename(child, target)")
    &&coll.includes('"retained_in_output": True')&&coll.includes('"unverified_diagnostic_files": unverified')
    &&coll.includes('"fallback_child_upload_required": fallback')
    &&coll.includes('"native_acceptance_claimed_by_collector": False'));
  check("honest-post-validation-flag",host.includes("self.parent_validated = False")
    &&parentCheck.includes("self.parent_validated = True")
    &&host.includes('"parent25_authority_preserved": self.parent_validated'));
  check("compact-primary-success-required",compact.includes('os.environ.get("P196_PRIMARY_UPLOAD_OK") == "true"')
    &&compact.includes('binding["status"] == "COMPLETE_OUTPUT_INVENTORY"')
    &&compact.includes('binding["whole317_verified"] is True')
    &&compact.includes('admission["status"] == spec["compact"]["status_requires"]'));
  check("compact-full25-60-86-13-4-gate",compact.includes(']) == 60')
    &&compact.includes(']) == 86')&&compact.includes(']) == 13')&&compact.includes(']) == 4')
    &&compact.includes('"runtime-cache/exact-r95.zip" in names'));
  check("compact-1point5GiB-cap-including-metadata",spec.compact.cap_bytes===1610612736
    &&spec.limits.compact_cap_bytes===1610612736
    &&compact.includes('total + len(raw) > spec["compact"]["cap_bytes"]')
    &&compact.includes("OMITTED_WITH_COMPLETE_PRIMARY_CUSTODY_UNCHANGED"));
  check("compact-selects-no-historical-zip-or-new-child",!spec.compact.selected_roots.includes("original")
    &&!spec.compact.selected_roots.includes("child")&&compact.includes('not any(n.startswith("original/") or n.startswith("child/")')
    &&spec.compact.no_copies_or_hardlinks&&spec.compact.interoperability_success_not_assumed);
  check("compact-does-not-require-candidate-success",!compact.includes("TWO_EXISTING_RUNTIME36_OBJECTS")
    &&compact.includes('"interoperability_success_claimed": False'));
  check("compact-existing-paths-not-copy",compact.includes('paths = [str(tmp / safe_relative(name))')
    &&compact.includes("new_bytes(selection, raw, tmp)")
    &&!compact.includes("shutil")&&!compact.includes("os.link(")&&!compact.includes("rename("));
  check("compact-raw-selection-outside-bound-output",spec.paths.compact_selection==="p196-retained317-compact25-selection.json"
    &&compact.includes('selection = tmp / spec["paths"]["compact_selection"]')
    &&compact.includes('selected[out.name + "/" + name] = rec'));
  check("same-resource-flags-in-workflow",workflow.includes("ulimit -v 8388608")
    &&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("timeout-minutes: 60")
    &&!workflow.includes("elan")&&!workflow.includes("lake build"));
  check("isolated-new-workflow-only",workflow.includes("branches:\n      - "+spec.branch)
    &&workflow.includes("paths:\n      - "+spec.workflow.active_path)
    &&!workflow.includes(producer.workflow.active_path));
  check("workflow-full-upload-before-compact",workflow.indexOf("id: primary")<workflow.indexOf("id: compact")
    &&workflow.includes("steps.collect.outcome == 'success' && steps.primary.outcome == 'success'")
    &&workflow.includes("steps.compact.outputs.ready == 'true'"));
  check("optional-time-bounded-upload-preserves-failure",workflow.split("continue-on-error: true").length===3
    &&workflow.split("timeout-minutes: 5\n").length===3&&workflow.includes("if: always()")
    &&workflow.split("include-hidden-files: true").length===3
    &&workflow.includes(spec.paths.child_work_directory));
  check("sparse-source-complete",workflow.includes("/"+base+"/")&&workflow.includes("/"+cb+"/")
    &&spec.source_files.every(r=>r.path.startsWith(base+"/")||r.path.startsWith(cb+"/")));
  check("no-new-proof-credit-or-keys",spec.counts.new_mathematical_credit===0&&spec.counts.canonical_ledger_entries_added===0
    &&host.includes('"canonical_ledger_written": False')&&!host.includes("source_compiles\": 1"));

  const direct={};
  direct.host_spec=chainFields(host,"host-spec",spec,"\\b(?:self\\.)?spec");
  direct.parent=chainFields(host,"actual317-parent",parent,"\\bp");
  direct.current_workflow=chainFields(block(host,"source_preflight"),"workflow",spec.workflow,"\\bw");
  const oldMethods=spec.reused_transport_methods.map(name=>block(transport,name)).join("\n");
  direct.inherited_spec=chainFields(oldMethods,"literal-inherited-transport",spec,"self\\.spec");
  direct.inherited_jobs=chainFields(block(transport,"current_job"),"current-job-metadata",spec.current_job_metadata,"\\bc");
  direct.runtime=chainFields(block(runtime,"extract_runtime"),"pinned-runtime",spec.runtime,"\\brt");
  direct.runtime_limits=chainFields(block(runtime,"extract_runtime"),"runtime-limits",spec.limits,"\\blimits");
  const oldCollector=block(transport,"collect");
  const collectorKeys=new Set([...oldCollector.slice(oldCollector.indexOf("    result = {")).matchAll(/"([^"]+)":/g)].map(m=>m[1]));
  const bindingKeys=[...new Set([...auth.matchAll(/\bb\["([^"]+)"\]/g)].map(m=>m[1]))];
  check("actual-parent-binding-constructor-keys",bindingKeys.every(k=>collectorKeys.has(k)));
  const methods=["current_job","response_parent","acquire","zip_members","read_member","stream_member","normalized_upload_members"];
  for(const name of methods)check("immutable-transport-method-selected:"+name,
    !new RegExp("^    def "+name+"\\(","m").test(host)&&spec.reused_transport_methods.includes(name)
    &&block(transport,name).length>50);
  return {schema:"p196-retained317-r95-interop-host-source-checks-v1",status:"PASS_SOURCE_ONLY",
    check_count:checks.length,checks,source_pairs:23,whole_source_stages:stages,
    current_scope:{source_compiles:0,parent_replays:0,object_replays:2,full_audit_files:2,full_endpoints:8,explicit_arguments:68,
      parent_objects:25,final_objects:27,parent_context:60,final_context:68,new_mathematical_credit:0},
    parent:{source_commit:parent.source_commit,run_id:parent.run_id,job_id:parent.job_id,artifact:parent.artifact,
      binding:parent.binding,regular_files:813,payload_files:812},
    selected:{controller:record(base+"/interop_host.py"),spec:record(base+"/host-spec.json"),
      workflow:record(base+"/workflow.inactive.yml"),inactive_activation:record(base+"/run-activation.json")},
    direct_field_access_counts:direct,actual_binding_body_held:false,binary_payloads_acquired:false,
    local_python_or_ast_executed:false,native_interoperability_executed:false,
    current_activation_bound:false,provider_or_ref_actions:0,
    qualification:"Source/data/inverse checks only. The hosted preflight performs Python AST/import checks before its sole317 intake. All four native interoperability stages remain pending."};
}
