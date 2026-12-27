function verifyA0RetryFutureSixHost(input, U) {
  const checks = [];
  const expect = (id, ok, detail) => { if (!ok) throw Error(id + ": " + detail); checks.push({id, status:"PASS", detail}); };
  const equal = (a,b) => U.equalLosslessValues(a,b);
  const identity = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const projected = r => ({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const has = (s, x) => s.includes(x);
  const unique = (s,x) => s.split(x).length === 2;
  const dict = raw => U.parseLosslessJSON(raw).value;
  expect("source-input", input.schema === "p196-a0-retry-future-six-host-author-input-v1" &&
         input.phase === "SOURCE_GENERIC_PARENT_UNBOUND", "Actual complete generic source input, with no measured parent fixture.");
  expect("no-runtime", Object.entries(input.source_only).every(([k,v]) => k === "synthetic_success_fixture" ? v===null : v===0),
         "No Python/AST/native/provider/reference execution, synthetic success or inherited suite invocation.");
  function inversePair(f,label) {
    const before=f.before.body, after=f.after.body;
    expect(label+"-bytes", equal(identity(before),projected(f.before.record)) && equal(identity(after),projected(f.after.record)),
           "Whole original and selected UTF-8 bodies match their complete byte identities.");
    let current=before;
    for(const st of f.stages) {
      if(st.offset_units!=="UTF16_CODE_UNITS" || !st.old || !Array.isArray(st.positions) || st.positions.length===0)
        throw Error(label+" invalid stage");
      if(!equal(identity(current),st.before))throw Error(label+" stage before");
      let all=[],start=0,p;
      while((p=current.indexOf(st.old,start))>=0){all.push(p);start=p+st.old.length;}
      if(!equal(all,st.positions))throw Error(label+" exact positions");
      for(const at of st.positions.slice().reverse()){
        if(current.slice(at,at+st.old.length)!==st.old)throw Error(label+" old span");
        current=current.slice(0,at)+st.new+current.slice(at+st.old.length);
      }
      if(!equal(identity(current),st.after))throw Error(label+" stage after");
    }
    expect(label+"-forward",current===after,"Every complete positioned change reproduces the exact selected body.");
    for(const st of f.stages.slice().reverse()){
      if(!equal(identity(current),st.after))throw Error(label+" reverse after");
      const pp=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
      for(const at of pp.slice().reverse()){
        if(current.slice(at,at+st.new.length)!==st.new)throw Error(label+" new span");
        current=current.slice(0,at)+st.old+current.slice(at+st.new.length);
      }
      if(!equal(identity(current),st.before))throw Error(label+" reverse before");
    }
    expect(label+"-inverse",current===before,"Reverse positioned spans recover the complete historical body.");
  }
  const inv=input.inverse;
  expect("inverse-counts",inv.full_pairs===14 && inv.files.length===14 &&
         inv.stages===inv.files.reduce((n,f)=>n+f.stages.length,0) &&
         inv.positions===inv.files.reduce((n,f)=>n+f.stages.reduce((m,s)=>m+s.positions.length,0),0),
         "All fourteen runtime files have complete before/after bodies and explicit stage/position totals.");
  inv.files.forEach((f,i)=>inversePair(f,"pair-"+String(i+1).padStart(2,"0")));
  inversePair(input.construction.prefix,"direct-parent-construction");
  const byPath = Object.fromEntries(inv.files.map(f=>[f.path,f]));
  function suffix(s) { const ff=inv.files.filter(f=>f.path.endsWith(s)); if(ff.length!==1)throw Error("suffix "+s); return ff[0]; }
  const H=suffix("/a0_retry_host.py"),J=suffix("/host-spec.json"),Q=suffix("/compact_companion.py"),
        W=suffix("/workflow.inactive.yml"),A=suffix("/run-activation.json");
  const host=H.after.body,sel=Q.after.body,wf=W.after.body,spec=dict(J.after.body),activation=dict(A.after.body);
  const component=suffix("/a0_core14.py").after.body,scope=dict(suffix("/scope.json").after.body),
        template=dict(suffix("/run-binding.inactive.json").after.body),
        source=suffix("/sources/P196/Direct196Overflow/AZeroMinimumWidthResidueCore.lean").after.body,
        audit=suffix("/audits/AZeroMinimumWidthResidueCore.full.lean").after.body;
  const oldSpec=dict(input.historical_A0_spec.raw);
  const parent={};for(const[k,d]of Object.entries(input.producer)){
    expect("producer-"+k,equal(identity(d.raw),projected(d.record)),"The complete frozen direct-six producer body is retained with exact bytes.");
    parent[k]=d.raw;
  }
  const ps=dict(parent.parent_spec),pc=dict(parent.parent_scope);
  function method(text,name,indent="") {
    const marker=indent+"def "+name+"(";
    const start=text.indexOf(marker);
    if(start<0 || text.indexOf(marker,start+1)>=0)throw Error("unique method "+name);
    const lines=text.slice(start).split("\n");let end=1;
    for(;end<lines.length;end++){
      const l=lines[end];
      if(l.trim() && !l.startsWith(" ".repeat(indent.length+1)) && !l.startsWith("#") &&
         (l.startsWith(indent+"def ")||l.startsWith(indent+"class ")||l.startsWith('if __name__')))break;
    }
    return lines.slice(0,end).join("\n").trimEnd();
  }
  expect("spec-pin",has(host,'SPEC_GIT = "'+identity(J.after.body).computed_git_blob+'"'),"Selected host fixes the full generic specification identity.");
  expect("selector-host-pin",has(sel,"HOST = "+JSON.stringify(identity(host))),"Selector imports only the exact selected host.");
  expect("workflow-pins",[H,J,Q].every(f=>wf.includes(identity(f.after.body).computed_git_blob)),"Inactive workflow pins host, spec and selector.");
  expect("activation-pins",activation.controller_git_blob===identity(host).computed_git_blob &&
         activation.spec_git_blob===identity(J.after.body).computed_git_blob &&
         activation.selector_git_blob===identity(sel).computed_git_blob &&
         activation.workflow_git_blob===identity(wf).computed_git_blob,"Inactive activation binds all selected runtime identities.");
  expect("activation-null",activation.state==="INACTIVE_SOURCE_ONLY" &&
         ["base_commit","root_host_review","fresh_carrier_clearance","parent_artifact_id"].every(k=>activation[k]===null),
         "No current clean base, review, clearance or parent artifact is invented.");
  const futureParent=["source_commit","base_commit","run_id","job_id","attempt","manifest_record","selected_existing_files",
    "regular_files","total_uncompressed_bytes","primary_binding_record","primary_payload_files","observed_host_status",
    "observed_attempt_present","observed_attempt_status","observed_native_attempt_record","observed_acceptance_present",
    "observed_acceptance_status","observed_acceptance_record","root_custody_review","actual_selector_record",
    "actual_producer_controller_record","actual_producer_spec_record","actual_producer_workflow_record"];
  expect("all-parent-unbound",futureParent.every(k=>spec.parent[k]===null) &&
         Object.values(spec.parent.artifact).every(v=>v===null) && Object.values(spec.parent.primary_artifact).every(v=>v===null) &&
         Object.values(spec.future).every(v=>v===null) && spec.skeleton.actual_parent_authority_bound===false,
         "Every unobserved parent/current/output authority field remains NULL, not a measured placeholder.");
  expect("literal-component-pins",identity(component).computed_git_blob==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f" &&
         identity(JSON.stringify(scope)).computed_git_blob!=="" &&
         suffix("/scope.json").after.record.computed_git_blob==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94" &&
         suffix("/run-binding.inactive.json").after.record.computed_git_blob==="0ba3763dbfa8a46de455ca1cf765dcee6a49374b",
         "Repaired component, scope and inactive binding are literal selected artifacts.");
  expect("literal-math",identity(source).computed_git_blob==="a6c205af60fc347466da55164a85034f67159923" &&
         identity(audit).computed_git_blob==="b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e",
         "No mathematical source or full imported audit is reauthored.");
  expect("component-copy-pairs",inv.files.filter(f=>f.classification==="LITERAL_SELECTED_REPAIRED_COMPONENT").length===8 &&
         inv.files.filter(f=>f.classification==="LITERAL_SELECTED_REPAIRED_COMPONENT").every(f=>f.before.body===f.after.body && f.stages.length===0),
         "All eight component files remain complete literal copies.");
  expect("transport-copy",suffix("/helpers/custody_transport.py").after.record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5" &&
         suffix("/helpers/custody_transport.py").before.body===suffix("/helpers/custody_transport.py").after.body,
         "Bounded request, archive and file helpers stay literal.");
  expect("restore-core-identical",equal(pc.parent_context,scope.parent_context) && equal(pc.runtime,scope.runtime) &&
         equal(pc.admitted_parent,scope.admitted_parent),"Both producer and A0 agree on the exact historical25/60 authority and R95 runtime.");
  expect("counts",equal(spec.counts,oldSpec.counts) && scope.counts.fresh_modules===1 &&
         scope.counts.new_full_endpoints===2 && scope.counts.explicit_arguments===14 && scope.counts.native_stages===3 &&
         scope.counts.retained_parent_objects===25 && scope.counts.retained_parent_context_files===60 &&
         scope.counts.initial_context_files===62 && scope.counts.final_context_objects===26 &&
         scope.counts.final_context_files===63,"A0 retains exactly25/60 ->62 ->26/63, one module/two endpoints/fourteen arguments/three stages.");
  expect("only-foundation",scope.targets.length===1 && equal(scope.targets[0].imports,["P196.Foundations.LychrelDigitSums"]),
         "Only the already accepted Foundation is a direct mathematical dependency.");
  const target=scope.targets[0];
  expect("full-public-boundary",target.full_statements.length===2 && target.full_statements.every(t=>t.explicit_arguments===7 &&
         t.argument_names.length===7 && unique(source,t.public_header) && unique(audit,t.full_header) && unique(audit,t.full_call)),
         "Both complete seven-argument source/audit statements and literal calls are retained.");
  expect("axiom-observations",target.endpoints.length===2 && equal(target.endpoints,target.source_axiom_endpoints) &&
         (audit.match(/#print axioms/g)||[]).length===2 && (source.match(/#print axioms/g)||[]).length===2,
         "Both exact printed endpoints stay in source and full imported audit.");
  expect("prior336-debit",equal(scope.retry_budget,spec.component.prior_budget) &&
         equal(scope.retry_budget.aggregate_debit,{wall_seconds:11,cpu_seconds:11}) &&
         scope.retry_budget.aggregate_cpu_debit_is_nonmeasurement===true &&
         equal(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200}) &&
         scope.limits.overall_wall_seconds===1800 && scope.limits.overall_cpu_seconds===1800,
         "Unchanged1200 cumulative group includes conservative prior11/11 under recorded1800 limits.");
  expect("strict-controls",scope.limits.per_audit_wall_seconds===60 && scope.limits.cleanup_wall_seconds===3 &&
         scope.limits.virtual_memory_bytes===8589934592 && scope.limits.threads===1 &&
         scope.limits.default_stack_unchanged===true && equal(scope.limits,spec.native_limits) &&
         equal(scope.preparation_limits,spec.preparation_limits),"Literal audit60/cleanup3/8GiB/j1/default-stack/runtime limits.");
  expect("input-exclusion",spec.strict_input_selection.base_modules.length===25 && spec.strict_input_selection.base_context_paths.length===60 &&
         spec.strict_input_selection.six_objects_installed===0 && spec.strict_input_selection.extra_supplier_objects_installed===0 &&
         spec.strict_input_selection.failed336_objects_installed===0 && spec.strict_input_selection.no_object_selected_from_parent_six_context===true,
         "Current six objects, the three extra suppliers and failed336 objects never enter A0.");
  expect("component-binding-delegate",method(host,"actual_component_binding","    ")===method(H.before.body,"actual_component_binding","    "),
         "Root binding materialization delegates the literal compact25 A0 method.");
  expect("native-delegate",method(host,"execute_component","    ")===method(H.before.body,"execute_component","    ").replaceAll("a0-core14-retained332","a0-core14-retry-future-six"),
         "Native preparation, source epochs, execution, cleanup and raw exports are unchanged.");
  expect("no-request-override",spec.reused_transport_methods.length===8 &&
         spec.reused_transport_methods.every(n=>!host.slice(host.indexOf("class AZeroHost"),host.indexOf("\ndef collect(")).includes("    def "+n+"(")),
         "Eight reviewed request/ZIP methods are inherited without new endpoint implementation.");
  const ready=method(host,"require_future_parent_ready"),preflight=method(host,"source_preflight"),run=method(host,"run","    "),
        auth=method(host,"authenticate_future_six","    ");
  expect("ready-before-preflight",preflight.indexOf("require_future_parent_ready(spec)")<preflight.indexOf("current_environment"),
         "Unknown future authority fails before current metadata, carrier or native preparation.");
  expect("ready-before-request",run.indexOf("require_future_parent_ready(self.spec)")<run.indexOf("self.current_job(token)") &&
         run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)") &&
         run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_future_six(path)") &&
         run.indexOf("self.authenticate_future_six(path)")<run.indexOf("self.execute_component()"),
         "Root-bound parent gate precedes the one request, full authentication and native execution.");
  expect("parent-record-gate",has(ready,'set(art) == {"id", "bytes", "sha256"}') &&
         has(ready,'p["regular_files"] == p["selected_existing_files"] + 1') &&
         has(ready,'p["artifact"]["id"] != p["primary_artifact"]["id"]') &&
         has(ready,'p["artifact"]["id"]') && has(ready,'spec["forbidden_artifact_ids"]'),
         "Complete artifact/manifest/count/current-producer observations must be bound before intake.");
  expect("honest-optional-receipts",has(ready,'type(p[present]) is bool') &&
         has(ready,'p[record] is None and p[status] is None') &&
         has(ready,'SIX_NEW_MODULES_EIGHT_FULL_ENDPOINTS114_ACCEPTED') &&
         has(ready,'FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE'),
         "Unknown presence is not absence; actual successful or failed parent receipts are separately represented.");
  expect("full-zip-closure",has(auth,'set(members) == set(rows) | {p["manifest_member"]}') &&
         has(auth,'set(rows) == {prefix + name for name in selected} | {binding_name}') &&
         has(auth,'self.stream_member(archive, members[name], rows[name], destination)') &&
         has(auth,'sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]'),
         "Whole authenticated archive, exact selected member bijection and full streaming identities.");
  expect("no-suffix-roots",!auth.includes(".endswith(") && !auth.includes(".basename(") &&
         has(auth,'name.startswith(prefix)') && has(auth,'safe_relative(name)'),
         "All selected roots are exact declared prefixes and safe relative names.");
  expect("sole-network-records",has(auth,'self.counts == expected_counts') &&
         has(auth,'"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1') &&
         has(auth,'"parent_storage_transfers": 1') &&
         spec.counts.historical_archive_requests===0,"One current job read/one archive endpoint/one transfer; historical endpoints zero.");
  expect("all46-parent-sources",ps.source_files.length===42 &&
         has(auth,'len(producer["source_files"]) == 42') && has(auth,'len(producer_rows) == 46') &&
         has(auth,'"All forty-six literal producer-source records') &&
         has(auth,'source["source_records"] == producer_rows'),
         "All42 input sources plus four producer files are authenticated by the exact original source gate.");
  expect("parent-current-attempt",has(auth,'meta["status"] == "in_progress"') &&
         has(auth,'job["source_records"] == producer_rows') &&
         has(auth,'meta["id"] == p["job_id"]') && has(auth,'meta["head_sha"] == p["source_commit"]'),
         "The original current-job observation, source and physical execution are joined.");
  expect("parent-outcome-observation",has(auth,'require(observation == expected_observation') &&
         has(auth,'if success:') && has(auth,'Failed six evidence cannot be relabelled as success') &&
         has(auth,'partial_object_presence_is_not_acceptance') && has(auth,'set(attempt["accepted_fresh_modules"]) <= target_modules'),
         "Failed batch status and any individually completed module coexist without relabelling or installation.");
  const acceptanceFields=[...auth.matchAll(/acceptance\["([a-z_]+)"\]/g)].map(m=>m[1]);
  expect("real-acceptance-fields",[...new Set(acceptanceFields)].every(k=>parent.parent_component.includes('"'+k+'":')),
         "All acceptance field names exist in the literal six producer constructor.");
  expect("source-root-bindings",has(auth,'"p196-original18-six-return-oldest-run-binding-v1"') &&
         has(auth,'"ROOT_BOUND_COMPACT25_AND_EXISTING_SUPPLIERS_FOR_SIX_FRESH"') &&
         has(auth,'== expected_materialized') && has(auth,'whole_current_carrier_custody=str(location)'),
         "Both original six host bindings and exact three-field materialization are preserved.");
  expect("inherited-parent-boundary",has(auth,'old_manifest["schema"] == pp["expected_manifest_schema"]') &&
         has(auth,'old_binding["schema"] == pp["expected_primary_schema"]') &&
         has(auth,'validation["schema"] == "p196-six-retry-future-a0-compact-authentication-v1"') &&
         has(auth,'validation["A0_objects_installed_into_six"] == validation["A0_endpoint_credit"] == 0') &&
         has(auth,'validation["whole_prior332_reconstructed"] is False'),
         "The older A0 metadata and producer validation remain historical custody, with no reconstructed archive.");
  expect("prior-six-charge-preserved",has(auth,'parent_scope["retry_budget"] == producer["component"]["prior_budget"]') &&
         has(auth,'{"wall_seconds": 76, "cpu_seconds": 76}') &&
         has(auth,'manifest["prior_original329_budget_contract"] == producer["component"]["prior_budget"]'),
         "The original six conservative charge is preserved as history, not transferred or reset as A0 cost.");
  expect("validation-no-credit",has(auth,'"six_objects_installed_into_A0": 0, "six_endpoint_credit": 0') &&
         has(auth,'"extra_supplier_objects_installed_into_A0": 0, "failed336_objects_installed_into_A0": 0') &&
         has(auth,'"native_acceptance_claimed": False'),
         "New parent authentication receipt states custody only, with zero mathematical admission or installation.");
  expect("exact-core-restore-call",has(host,'prepared = self.component.CompactInput(self.scope, binding)') &&
         has(host,'prepared.authenticate().materialize_runtime()') &&
         has(host,'gate = self.component.AZeroCore(self.scope, self.scope_raw, binding, bound_raw, prepared)'),
         "Only the selected component restores and executes A0.");
  expect("owned-runtime-path",has(host,'prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]') &&
         has(host,'prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]') &&
         has(host,'prepared.archive == self.out / self.spec["paths"]["compact_archive"]'),
         "Input/runtime/archive paths are exact owned RUNNER_TEMP locations.");
  expect("collector-custody",has(host,'os.rename(path, target)') && has(host,'fallback.append(str(path))') &&
         has(host,'counts = {k: observed[k] for k in names}') &&
         host.indexOf('counts = {k: observed[k] for k in names}')<host.indexOf('for directory, dirs, names in os.walk(out'),
         "Measured counters precede bounded hashing; one relocation preserves fallback and partial files.");
  expect("finite-custody",spec.limits.parent_max_archive_bytes===1610612736 &&
         spec.limits.collection_total_bytes===4294967296 && spec.limits.collection_file_limit===4096 &&
         spec.limits.collection_wall_seconds===300 && spec.limits.download_wall_seconds===900 &&
         spec.limits.prepare_wall_seconds===1200,"Finite archive, expansion, collection and preparation bounds remain explicit.");
  expect("full-primary-preserved",has(host,'"whole_future_six_member": spec["paths"]["archive"] if verified else None') &&
         has(host,'"whole_future_six_verified": verified') &&
         has(host,'"six_native_objects_installed_into_A0": 0') &&
         has(host,'"unverified_diagnostic_files": unverified'),
         "Primary custody preserves the whole parent and complete/partial diagnostic identities.");
  expect("raw31-literal",input.component_output_contract.record.computed_git_blob==="bde9613cae779e377f907e3816fd43aa75a80177" &&
         dict(input.component_output_contract.raw).success_raw_export.files===31 &&
         spec.output_raw_contract.success_files===31 &&
         spec.output_raw_contract.host_bindings_outside_native31.length===2 &&
         !host.includes("ORIGINAL18_NATIVE_RAW_BEGIN"),
         "Native31 remains the unchanged component protocol; two original host bindings are separately retained, not synthesized.");
  expect("workflow-scoped",has(wf,"permissions:\n  contents: read\n  actions: read") &&
         has(wf,"cancel-in-progress: false") && has(wf,"timeout-minutes: 60") &&
         has(wf,"persist-credentials: false") &&
         wf.slice(wf.indexOf("    paths:"),wf.indexOf("permissions:")).trim()==="paths:\n      - "+spec.workflow.active_path,
         "Readonly own-branch/own-workflow trigger, bounded job and no automatic cancellation.");
  expect("two-path-activation",has(preflight,'changed == {w["active_path"]: "A", w["activation_path"]: "M"}') &&
         has(preflight,'active == inactive') && has(preflight,'--untracked-files=all'),
         "Two-path clean activation and exact inactive-workflow equality remain enforced.");
  expect("gates-before-token",wf.indexOf("a0_retry_host.py preflight")<wf.indexOf("GH_TOKEN:") &&
         wf.indexOf("a0_retry_host.py preflight")<wf.indexOf("a0_retry_host.py run") &&
         has(preflight,'ast.parse(own_raw') && has(preflight,'ast.parse(selector_raw'),
         "Actual hosted syntax/import/source gates precede the only token-bearing request step; not executed by this checker.");
  expect("always-custody",wf.match(/if: always\(\)/g).length===2 &&
         wf.match(/include-hidden-files: true/g).length===2 &&
         wf.match(/continue-on-error: true/g).length===2 &&
         has(wf,"compression-level: 0"),"Complete primary and diagnostic fallback are always uploaded; companion failure remains isolated.");
  expect("optional-finite-companion",has(sel,"MAX_SELECTED_BYTES = 1610612736") && has(sel,"MAX_FILES = 1024") &&
         has(sel,"MAX_WALL_SECONDS = 240") && has(sel,'3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60') &&
         has(sel,'total + len(raw) <= MAX_SELECTED_BYTES'),
         "Measured all-or-nothing companion stays within1.5GiB/1024 files/240seconds and remaining job budget.");
  expect("primary-before-selection",has(sel,'os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success"') &&
         has(wf,"always() && steps.primary.outcome == 'success'") && has(sel,'archive_bytes": None'),
         "Companion requires the real primary upload outputs and preserves its originally unknown ZIP size.");
  expect("parent-current-evidence-preserved",spec.companion.preserved_parent_current_prefixes.length===5 &&
         equal(spec.companion.preserved_parent_current_prefixes,
               ps.companion.current_prefixes.map(x=>spec.paths.parent_snapshot+"/"+spec.parent.output_prefix+x)) &&
         has(sel,'or name in parent_metadata or name.startswith(tuple(parent_current))') &&
         has(sel,'"parent_current_evidence_records": {name: files[name] for name in selected_names') &&
         has(sel,'"whole_direct_parent_current_prefixes": parent_current'),
         "All current parent source, metadata, receipts, context and native evidence are carried, including individually completed objects.");
  expect("no-recursive-companion",has(sel,'spec["paths"]["archive"] not in selected_names') &&
         has(sel,'spec["paths"]["partial"] not in selected_names') &&
         has(sel,'"parentSix_recursive_history_in_companion": False') &&
         has(sel,'"copies": 0, "hardlinks": 0') &&
         has(sel,'"provider_requests": 0, "native_processes": 0'),
         "No whole-parent ZIP, expanded input tree, provider or native action is added to the optional companion.");
  expect("companion-no-admission",has(sel,'"native_acceptance_claimed_by_selector": False') &&
         has(sel,'"six_objects_installed_into_A0": 0') &&
         has(sel,'"original_parent_observed_outcome": validation["original_observed_outcome"]') &&
         has(sel,'"prior_A0_retry_budget": spec["component"]["prior_budget"]'),
         "Parent success/failure and A0 prior debit stay explicit without new admission.");
  expect("selector-final-epoch",has(sel,'final_binding = host.file_record(binding_path, binding_record["bytes"], tick=remaining)') &&
         has(sel,'host.expected_record(final_binding, binding_record') &&
         sel.indexOf("final_binding =")<sel.indexOf("companion.mkdir"),
         "Selection validates the unchanged sealed primary before writing its separate manifest.");
  expect("source-file-closure",spec.source_files.length===9 &&
         spec.source_files.every(r=>byPath[r.path] && equal(projected(r),byPath[r.path].after.record)) &&
         new Set(inv.files.map(f=>f.path)).size===14,
         "All fourteen runtime files are exact; activation is outside the thirteen-file source gate.");
  expect("sparse-read-closure",spec.source_files.every(r=>r.path.startsWith(spec.component.directory+"/")||r.path.startsWith(spec.workflow.packet_directory+"/")) &&
         has(wf,"/"+spec.component.directory+"/") && has(wf,"/"+spec.workflow.packet_directory+"/") &&
         has(wf,"/.github/workflows/"),"Three explicit sparse roots cover every current runtime read.");
  expect("future-primary-contract",spec.parent.manifest_member===ps.paths.companion_directory+"/selection.json" &&
         spec.parent.output_prefix===ps.paths.output_directory+"/" &&
         equal(spec.parent.extra_exact_parent_provenance,ps.companion.preserved_parent_metadata) &&
         spec.parent.expected_manifest_schema===ps.companion.schema &&
         equal(spec.parent.producer_scope,ps.component.unchanged_scope),"Future parent root/member/schema is derived from the literal producer, with no guessed path concatenation.");
  function delimiters(s) {
    const stack=[];let q=null,triple=false;
    for(let i=0;i<s.length;i++){
      const c=s[i];
      if(q){if(c==="\\"){i++;continue;}if(triple&&s.slice(i,i+3)===q.repeat(3)){i+=2;q=null;triple=false;}
            else if(!triple&&c===q)q=null;continue;}
      if(c==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}
      if(c==="'"||c==='"'){q=c;triple=s.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}
      if("([{".includes(c))stack.push(c);
      if(")]}".includes(c)){if(stack.pop()!=="([{"[")]}".indexOf(c)])return false;}
    }return stack.length===0&&q===null;
  }
  expect("new-python-delimiters",delimiters(host)&&delimiters(sel),"Source string/comment delimiters balance; this is not Python AST execution or a native test.");
  return {schema:"p196-a0-retry-future-six-host-author-checks-v1",status:"PASS_SOURCE_ONLY_PARENT_AND_CURRENT_UNBOUND",
    checks_passed:checks.length,checks,selected:{host:identity(host),spec:identity(J.after.body),selector:identity(sel),
      workflow:identity(wf),activation:identity(A.after.body)},inverse:{pairs:inv.full_pairs,stages:inv.stages,positions:inv.positions},
    source_authorship:"Host author source-data checks; no independent or native verdict is claimed.",
    actual_success_fixture:null,python_ast_execution:0,provider_requests:0,native_runs:0,ref_mutations:0,
    qualification:"Whole six custody supports an observed success or failure. Only the previously admitted core25/60 is restored for A0; parent current objects remain transported evidence. Native31 is unchanged, and every actual future execution field is NULL."};
}

