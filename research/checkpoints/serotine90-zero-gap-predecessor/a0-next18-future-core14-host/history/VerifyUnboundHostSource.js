"use strict";
function verifyNext18AcceptedA0HostSource(input, U) {
  const checks = [];
  const check = (id, pass, detail = null) => {
    if (!pass) throw new Error("SOURCE_CHECK_FAILED: " + id);
    checks.push({id, pass:true, detail});
  };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const sorted = a => [...a].sort();
  const id = raw => U.rawIdentity(U.utf8Encode(raw, U.LIMITS.logical_record_bytes));
  const record = x => ({bytes:x.bytes,computed_git_blob:x.computed_git_blob || x.git_blob,sha256:x.sha256});
  const verified = (label, raw, expected) => check(label, same(id(raw),record(expected)));
  const count = (s,t) => s.split(t).length - 1;
  check("input-schema", input.schema === "p196-next18-accepted-core14-host-complete-source-input-v1");
  verified("public-byte-utility",input.utility.raw,input.utility.record);
  verified("complete-inverse-bytes",input.complete_inverse.raw,input.complete_inverse.record);
  const inv = JSON.parse(input.complete_inverse.raw);
  const files = Object.fromEntries(input.runtime.map(x => [x.key,x]));
  check("runtime17-unique-keys-and-paths", input.runtime.length === 17
    && new Set(input.runtime.map(x=>x.key)).size === 17
    && new Set(input.runtime.map(x=>x.path)).size === 17);
  for (const f of input.runtime) verified("runtime:" + f.key,f.body,f.record);
  for (const [name,x] of Object.entries(input.reused)) verified("reused:" + name,x.raw,x.record);
  const spec = JSON.parse(files.spec.body), scope = JSON.parse(files.scope.body);
  const activation = JSON.parse(files.activation.body), template = JSON.parse(files.binding.body);
  const baselineSpec = JSON.parse(inv.pairs.find(x=>x.path===files.spec.path).before.body);
  const componentIndex = JSON.parse(input.reused.next18_component_index.raw);
  check("literal-component-index",id(input.reused.next18_component_index.raw).computed_git_blob === "4ce9abe498f74936af9f462eb2d6e680bb303b59");
  check("literal-component-peer144",id(input.reused.next18_component_peer.raw).computed_git_blob === "223ca9ce29edf8df744576eb88421bea67de1ed9");
  check("literal-baseline-host92fc",id(input.reused.a0_host_index.raw).computed_git_blob === "92fc01f9cd1710c80d037b5ff4129f0bb66b2bab");
  check("inverse-counts",same(inv.counts,{pairs:17,changed:5,literal:12,stages:61,positions:80}));
  let stages=0,positions=0;
  for (const pair of inv.pairs) {
    verified("inverse-before:"+pair.path,pair.before.body,pair.before.record);
    verified("inverse-after:"+pair.path,pair.after.body,pair.after.record);
    let body=pair.before.body;
    for (const step of pair.stages) {
      const before=id(body);
      if(!same(before,step.before) || step.offset_units!=="UTF16_CODE_UNITS") throw Error("inverse step before "+step.label);
      const found=[];let from=0;
      for(;;){const p=body.indexOf(step.old,from);if(p<0)break;found.push(p);from=p+step.old.length;}
      if(!step.old || !same(found,step.positions)) throw Error("inverse exact positions "+step.label);
      body=body.split(step.old).join(step.new);
      if(!same(id(body),step.after)) throw Error("inverse step after "+step.label);
      stages++;positions+=found.length;
    }
    check("inverse-forward:"+pair.path,body===pair.after.body);
    for(let i=pair.stages.length-1;i>=0;i--){
      const step=pair.stages[i];
      const offsets=step.positions.map((p,j)=>p+j*(step.new.length-step.old.length));
      for(let j=offsets.length-1;j>=0;j--){const p=offsets[j];if(body.slice(p,p+step.new.length)!==step.new)throw Error("inverse span "+step.label);body=body.slice(0,p)+step.old+body.slice(p+step.new.length);}
      if(!same(id(body),step.before))throw Error("inverse reverse identity "+step.label);
    }
    check("inverse-backward:"+pair.path,body===pair.before.body);
    const file=input.runtime.find(f=>f.path===pair.path);
    check("inverse-selected-file:"+pair.path,!!file&&file.body===pair.after.body);
  }
  check("inverse-position-totals",stages===61&&positions===80);
  const frozen = {
    controller:"a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2",
    scope:"ad7c740fdeed7a4835616306a3be6a20eca265f7",
    binding:"e45c3f208c8a54de5915d9ec0ebfa1a2faa69133",
    source:"850f33c42c050d25f282ff83c6b0dbbfc7937da8",
    audit:"d3535f0fae42d48fb3766eeb0a42e41065ebe034",
    core_source:"a6c205af60fc347466da55164a85034f67159923",
    core_audit:"b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e",
    engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    runtime_helper:"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c",
    parent_helper:"8a2dca84f2248ddfd722c43dd37675375f64bdb4",
    transport:"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"
  };
  for(const [k,sha]of Object.entries(frozen)){
    check("literal-runtime:"+k,id(files[k].body).computed_git_blob===sha);
    const p=inv.pairs.find(x=>x.path===files[k].path);
    check("no-component-edit:"+k,p.stages.length===0&&p.before.body===p.after.body);
  }
  check("frozen-all-native-limits",same(spec.native_limits,scope.limits)
    &&same(spec.native_limits,baselineSpec.native_limits)
    &&same(spec.preparation_limits,scope.preparation_limits));
  check("native-group1200-prior0",same(spec.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})
    &&same(spec.component.prior_debits,scope.native_prior_debits)
    &&scope.native_prior_debits.wall_seconds===0&&scope.native_prior_debits.cpu_seconds===0);
  check("strict-parent26-initial65-final27-66",scope.counts.retained_parent_objects===26
    &&scope.counts.retained_parent_context_files===63&&scope.counts.initial_context_files===65
    &&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66
    &&spec.counts.parent_objects===26&&spec.counts.parent_context_files===63
    &&spec.counts.initial_context_files===65&&spec.counts.final_objects===27&&spec.counts.final_context_files===66);
  check("one-module-two-full9-three-stages",scope.targets.length===1&&scope.targets[0].full_statements.length===2
    &&scope.targets[0].full_statements.every(x=>x.explicit_arguments===9)
    &&scope.counts.explicit_arguments===18&&scope.counts.native_stages===3);
  for(const st of scope.targets[0].full_statements){
    check("literal-public-header:"+st.endpoint,count(files.source.body,st.public_header)===1);
    check("literal-full-header-and-call:"+st.endpoint,count(files.audit.body,st.full_header+st.header_delimiter)===1
      &&count(files.audit.body,st.full_call)===1&&count(files.audit.body,"#print axioms "+st.endpoint)===1);
  }
  check("accepted-native-reruns-zero",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
    "infrastructure_compiles","canonical_ledger_entries_added"].every(k=>spec.counts[k]===0&&scope.counts[k]===0));
  check("exact12-source-inputs",spec.source_files.length===12&&spec.source_files.every(r=>{
    const f=input.runtime.find(x=>x.path===r.path);return !!f&&same(f.record,record(r));
  }));
  check("two-null-separate-Root-peer-files",spec.parent_review_files.length===2
    &&same(sorted(spec.parent_review_files.map(x=>x.role)),["peer","root"])
    &&spec.parent_review_files.every(x=>x.record===null));
  const parentActual=["source_commit","base_commit","run_id","job_id","attempt","manifest_record","selected_existing_files","regular_files",
    "total_uncompressed_bytes","primary_binding_record","primary_payload_files","observed_host_status","observed_native_attempt_record",
    "observed_acceptance_record","root_custody_review","actual_selector_record","actual_producer_controller_record","actual_producer_spec_record","actual_producer_workflow_record"];
  check("future-parent-authority-null",parentActual.every(k=>spec.parent[k]===null)
    &&Object.values(spec.parent.artifact).every(x=>x===null)&&Object.values(spec.parent.primary_artifact).every(x=>x===null));
  check("future-admission-and-object-null",spec.accepted_a0.status==="UNBOUND_CORE14_NOT_YET_COMPILED_OR_ADMITTED"
    &&Object.values(spec.accepted_a0.execution).every(x=>x===null)
    &&spec.accepted_a0.object_record===null&&spec.accepted_a0.root_admission_record===null
    &&spec.accepted_a0.independent_review_record===null&&spec.accepted_a0.carrier_binding_record===null);
  check("future-current-fields-null",Object.values(spec.future).every(x=>x===null)
    &&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null)
    &&activation.state==="INACTIVE_SOURCE_ONLY");

  const parse = Function("return ("+input.function_parser+");")();
  const functions = parse(files.host.body), baseFunctions = parse(inv.pairs.find(p=>p.path===files.host.path).before.body);
  const fn = (list,name) => list.filter(f=>f.name===name).at(-1)?.body || "";
  const host=files.host.body, selector=files.selector.body, workflow=files.workflow.body;
  const ready=fn(functions,"require_future_parent_ready"), preflight=fn(functions,"source_preflight"),
        auth=fn(functions,"authenticate_future_a0"), collect=fn(functions,"collect"),
        run=fn(functions,"run"), execute=fn(functions,"execute_component"),
        binding=fn(functions,"actual_component_binding"), exporter=fn(functions,"export_original_component_bindings");
  check("unchanged-module-loader",fn(functions,"verified_module")===fn(baseFunctions,"verified_module"));
  check("unchanged-byte-record-shape",fn(functions,"complete_record")===fn(baseFunctions,"complete_record"));
  check("original-transport-literal",host.includes("class Next18Host(h.RemainingFourHost):")
    &&host.includes('TRANSPORT = '+JSON.stringify(files.transport.record)));
  check("spec-load-pin",host.includes('SPEC_GIT = "'+files.spec.record.computed_git_blob+'"'));
  check("selector-host-pin",selector.includes('HOST = '+JSON.stringify(files.host.record)));
  for(const k of ["host","spec","selector"])check("workflow-exact-pin:"+k,workflow.includes(files[k].record.computed_git_blob));
  check("activation-exact-five-fields",activation.controller_git_blob===files.host.record.computed_git_blob
    &&activation.spec_git_blob===files.spec.record.computed_git_blob
    &&activation.selector_git_blob===files.selector.record.computed_git_blob
    &&activation.workflow_git_blob===files.workflow.record.computed_git_blob
    &&activation.workflow_path===spec.workflow.active_path);
  check("readiness-before-provider",run.indexOf("require_future_parent_ready(self.spec)")<run.indexOf("self.current_job(token)")
    &&run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")
    &&run.indexOf("self.authenticate_future_a0(path)")<run.indexOf("self.execute_component()"));
  check("unbound-gate-before-source-preparation",preflight.indexOf("require_future_parent_ready(spec)")<preflight.indexOf("root_directory("));
  check("genuine-success-and-two-review-gates",ready.includes('ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14')
    &&ready.includes('A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED')
    &&ready.includes('{"root", "peer"}')&&ready.includes('complete_record(row["record"]'));
  check("exact-native31-plus-bindings-and-object",Object.keys(spec.accepted_a0.evidence_members).length===34
    &&scope.accepted_a0_requirement.raw_members.length===31&&spec.parent_native_contract.required_local_input_files===37
    &&Object.values(spec.accepted_a0.evidence_members).every(x=>x.primary_member===null&&x.record===null));
  check("no-existing-parent-acceptance-transfer",ready.includes('a["carrier_payload_files"] == p["primary_payload_files"]')
    &&ready.includes('a["carrier"]["artifact_id"] == p["artifact"]["id"]')
    &&ready.includes('a["canonical_replay_key"] is None and a["ledger_written"] is False'));
  check("actual-record-alias-projection",ready.includes('complete_record(projected(a[key])')
    &&ready.includes('a[key]["git_blob"] == a[key]["computed_git_blob"]'));
  check("exact-current-two-path-activation",preflight.includes('len(delta) == 5')
    &&preflight.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}')
    &&preflight.includes('Active workflow differs from its reviewed inactive body')
    &&preflight.includes('ast.parse(own_raw.decode("utf-8")'));
  check("future-Root-peer-source-protection",preflight.includes('source_rows = spec["source_files"] +')
    &&preflight.includes('for row in spec["parent_review_files"]')
    &&execute.includes('for relative, expected in self.source["source_records"].items()'));
  check("whole-parent-before-selected-originals",auth.includes('self.archive_record["sha256"] == p["artifact"]["sha256"]')
    &&auth.includes('set(members) == set(rows) | {p["manifest_member"]}')
    &&auth.includes('sum(info.file_size for info in members.values()) == p["total_uncompressed_bytes"]'));
  check("strict-selected-primary-member-bijection",auth.includes('set(rows) == {prefix + name for name in selected} | {binding_name}')
    &&auth.includes('manifest["parent_current_evidence_records"] ==')
    &&auth.includes('original_files["original/current-six-compact.zip"]'));
  check("original-A0-success-required-after-byte-auth",auth.includes('result["failure"] is None and result["native_failure"] is None')
    &&auth.includes('attempt["status"] == acceptance["status"] == result["status"]')
    &&auth.includes('attempt["failure"] is None')
    &&auth.includes('HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW'));
  check("original-A0-primary-key-is-literal",auth.includes('binding["six_native_objects_installed_into_A0"] == 0')
    &&fn(baseFunctions,"collect").includes('"six_native_objects_installed_into_A0": 0')
    &&auth.includes('result["six_new_objects_installed_into_A0"] == 0')
    &&fn(baseFunctions,"close").includes('"six_new_objects_installed_into_A0": 0'));
  check("entire-original31-and-bindings-protected",auth.includes('len(preserved) == 37')
    &&auth.includes('ALL_TWO_ORIGINAL_BINDINGS_EXPORTED')
    &&auth.includes('expected_record(installed, actual, "unchanged local original copy")')
    &&auth.includes('self.scope["accepted_a0_requirement"]'));
  check("genuine-object-copied-not-recompiled",auth.includes('for relative, item in a["evidence_members"].items():')
    &&execute.includes('gate = self.component.AZeroNextCore(')
    &&count(execute,"gate.run()")===1
    &&!/(?:subprocess\.|\.Popen\(|os\.system\()/.test(auth));
  check("root-and-materialized-current-binding-originals",binding.includes('receipts/current-component-binding.json')
    &&execute.includes('receipts/materialized-component-binding.json')
    &&execute.includes('binding.root.original.json')&&execute.includes('original_binding_raw'));
  check("strict-parent-protected-before-current-run",execute.indexOf("prepared.authenticate().materialize_runtime()")<execute.indexOf("gate.run()")
    &&execute.includes('gate.protected_inputs[str(path)] = protected'));
  check("current-component-always-closes-genuine-receipt",execute.includes('finally:')
    &&execute.includes('gate.close_receipt(failure)')&&execute.includes('failure is None and not gate.export_errors'));

  check("old-parent-objects-outside-context",auth.includes('"six_objects_installed_into_next18": 0')
    &&collect.includes('"six_objects_installed_into_next18": 0')
    &&spec.strict_input_selection.six_objects_installed===0
    &&spec.strict_input_selection.unrelated_supplier_objects_installed===0);
  check("separate-current-bindings-export",exporter.includes('NEXT18_HOST_BINDING')
    &&spec.host_binding_export.first_transfer_id===8300000000
    &&spec.host_binding_export.maximum_files===2&&spec.host_binding_export.native31_members_added===0);
  check("bounded-original-binding-export",same(spec.host_binding_export.members,[
    "receipts/current-component-binding.json","receipts/materialized-component-binding.json"])
    &&spec.host_binding_export.per_file_bytes===1048576
    &&spec.host_binding_export.total_original_bytes===2097152
    &&spec.host_binding_export.console_bytes===4194304
    &&spec.host_binding_export.chunk_raw_bytes===12288&&spec.host_binding_export.chunk_base64_bytes===16384
    &&spec.host_binding_export.wall_seconds===20);
  check("export-before-large-collection",collect.indexOf("export_original_component_bindings(spec, out)")<collect.indexOf("os.walk(out")
    &&exporter.includes("missing_originals_synthesized"));
  check("whole-parent-archive-and-raw-originals-preserved",collect.includes('"accepted_a0_parent_artifact": art')
    &&collect.includes('"whole_accepted_a0_verified": verified')
    &&collect.includes('"accepted_a0_input", "accepted_a0_input_directory", "accepted_a0_input_output"')
    &&collect.includes('os.rename(path, target)'));
  check("finite-input-and-custody-caps",spec.limits.parent_max_archive_bytes===1610612736
    &&spec.limits.nonarchive_bytes===1073741824&&spec.limits.collection_file_limit===4096
    &&spec.limits.collection_total_bytes===4294967296&&spec.limits.collection_wall_seconds===300);
  check("literal-compact320-no-provider-retry",same(spec.compact_parent,baselineSpec.compact_parent)
    &&spec.compact_parent.selection_record===null
    &&spec.compact_parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"
    &&spec.forbidden_artifact_ids.includes(17951617177)&&spec.forbidden_artifact_ids.includes(17961220286));
  check("exact-input-count-before-new-targets",host.includes('"base_objects_to_restore": 25, "base_files_to_restore": 60')
    &&host.includes('"accepted_A0_objects_to_restore": 1, "parent_objects": 26, "parent_context_files": 63'));
  check("selector-complete-parent-snapshot",selector.includes('actual_parent_names == expected_parent_names')
    &&selector.includes('parent_prefix == "parentA0/"')&&selector.includes('if name != compact_parent_name')
    &&selector.includes('files[parent_prefix + name], record'));
  check("selector-old-SixthOne-kept-outside-native",selector.includes('"original340_SixthOne_source_audit_object_and_originals_remain_in_parent_snapshot": True')
    &&selector.includes('"six_objects_installed_into_next18": 0')&&selector.includes('"accepted_A0_native_reruns": 0'));
  check("selector-no-recursive-ZIP-or-expanded-input",selector.includes('not any(name.startswith(("input/", "parent26-input/"))')
    &&selector.includes('spec["paths"]["archive"] not in selected_names')
    &&selector.includes('"copies": 0, "hardlinks": 0, "provider_requests": 0'));
  check("selector-honest-current-success-failure",selector.includes('A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED')
    &&selector.includes('FAILED_NO_FULL_NEXT18_ACCEPTANCE')
    &&selector.includes('attempt is not None and acceptance is not None')
    &&selector.includes('"native_acceptance_claimed_by_selector": False'));
  check("selector-is-bounded-and-optional",selector.includes("MAX_SELECTED_BYTES = 1610612736")
    &&selector.includes("MAX_FILES = 1024")&&selector.includes("MAX_WALL_SECONDS = 240")
    &&selector.includes("3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60")
    &&workflow.includes("continue-on-error: true")&&count(workflow,"include-hidden-files: true")===2);
  check("actual-print-schema-joins",selector.includes('"p196-a0-next18-attempt-v1"')
    &&files.controller.body.includes('"p196-a0-next18-attempt-v1"')
    &&selector.includes('"p196-a0-next18-scoped-acceptance-v1"')
    &&files.controller.body.includes('"p196-a0-next18-scoped-acceptance-v1"'));
  check("all18-source-snapshots-retained",selector.includes("len(expected_sources) == 18")
    &&selector.includes('row["path"] for row in spec["parent_review_files"]')&&selector.includes('name = "source/" + path'));
  check("four-fallback-upload-paths",workflow.includes("p196-a0-next18-future-core14-evidence")
    &&workflow.includes("p196-a0-next18-parent26-input")&&workflow.includes("p196-a0-next18-compact25-input"));
  check("read-only-permissions-and-finite-job",workflow.includes("contents: read")&&workflow.includes("actions: read")
    &&workflow.includes("timeout-minutes: 60")&&!workflow.includes("contents: write")
    &&workflow.includes("cancel-in-progress: false")&&workflow.includes("ulimit -v 8388608"));
  check("source-gate-before-token-native",workflow.indexOf(" preflight")<workflow.indexOf("GH_TOKEN:")
    &&workflow.indexOf(" preflight")<workflow.indexOf("a0_next18_host.py run"));
  check("new-actual-verifier-owned-elsewhere",spec.output_raw_contract.output_verifier===null
    &&spec.output_raw_contract.success_files===31&&spec.output_raw_contract.host_bindings_outside_native31.length===2);
  check("no-actual-success-fixture",input.future_parent_admission===null&&input.future_parent_object===null
    &&input.current_execution===null&&input.native_result===null);
  check("honest-source-only-actions",input.source_actions.python_execution===0&&input.source_actions.python_AST_execution===0
    &&input.source_actions.Lean===0&&input.source_actions.native===0
    &&input.source_actions.original_provider_requests===0&&input.source_actions.ref_changes===0
    &&input.source_actions.inherited_component_checkers_reexecuted===0
    &&input.source_actions.synthetic_actual_success_fixtures===0);
  return {schema:"p196-next18-accepted-core14-host-source-checks-v1",
    status:"PASS_SOURCE_ONLY_INACTIVE_FUTURE_ACCEPTANCE_NULL",checks:checks.length,results:checks,
    inverse_counts:inv.counts,selected:Object.fromEntries(["host","spec","selector","workflow","activation"].map(k=>[k,files[k].record])),
    native_scope:{modules:1,endpoints:2,args:18,stages:3,parent_objects:26,parent_files:63,initial_files:65,final_objects:27,final_files:66},
    actions:input.source_actions,qualification:"Executable source/data checks only. No Python AST process or native execution. The actual hosted AST/source/readiness gates precede any request. Existing proof and component suites were not rerun; all future acceptance/object/carrier/current execution fields remain NULL."};
}
