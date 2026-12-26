function reviewLocalStd58(d,H){
 const checks=[],details={functions:[],called_helpers:[],metadata:[]};
 const stable=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const eq=(a,b)=>stable(a)===stable(b);
 const ck=(name,value)=>checks.push({name,pass:!!value});
 const samePin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 function pyBlocks(s){const starts=[...s.matchAll(/^def (\w+)\(/gm)].map(x=>({name:x[1],pos:x.index}));return starts.map((x,i)=>({name:x.name,full:s.slice(x.pos,i+1<starts.length?starts[i+1].pos:s.indexOf("\nif __name__",x.pos)).trimEnd()+"\n"}));}
 for(const r of d.inputs)ck("input/"+r.name,samePin(H.pin(r.text),r.pin));
 const current=d.source.text,initial=d.before.text,cfg=d.config.value,oldCfg=d.old_config.value;
 let forward=initial,reverse=d.delta.current_text;
 for(const [i,o] of d.delta.operations.entries()){ck("initial_delta_forward_count/"+i,forward.split(o.old).length===2);forward=forward.replace(o.old,o.new);}
 for(const [i,o] of [...d.delta.operations].reverse().entries()){ck("initial_delta_inverse_count/"+i,reverse.split(o.new).length===2);reverse=reverse.replace(o.new,o.old);}
 ck("initial_whole_forward",forward===d.delta.current_text);ck("initial_whole_inverse",reverse===initial);
 const oldConfigCopy=JSON.parse(JSON.stringify(oldCfg));oldConfigCopy.driver=cfg.driver;
 ck("config_only_driver_successor",eq(oldConfigCopy,cfg));
 ck("driver_self_pin",samePin(cfg.driver,H.pin(current)));
 const a=pyBlocks(initial),b=pyBlocks(current);ck("eight_local_functions",eq(b.map(x=>x.name),["require","pin","descriptor","exact","strict","check_toolchain","prepare","run"]));
 for(const x of b){const prev=a.find(y=>y.name===x.name);details.functions.push({name:x.name,before:prev.full,after:x.full,before_pin:H.pin(prev.full),after_pin:H.pin(x.full),unchanged:prev.full===x.full});}
 ck("prepare_unchanged_from_actual_inert_guard",a.find(x=>x.name==="prepare").full===b.find(x=>x.name==="prepare").full);
 for(const name of ["pin_file","validate_scope","atomic_json","kill_group","module_file","run_process","pin_bytes","audit_axioms","original_envelope"]){
  const rec=d.controller_blocks.find(x=>x.name===name);
  ck("helper/"+name,!!rec&&d.controller.text.includes(rec.after)&&current.includes("C."+name));
  details.called_helpers.push({name,full:rec.after,pin:H.pin(rec.after),source:d.controller.pin});
 }
 ck("inert_config",cfg.ready===false);
 ck("fixed_schema",cfg.schema==="p196-std58-qualified-local-inputs-v1");
 ck("fixed_mode",cfg.mode==="QUALIFIED_LOCAL_ONLY_NO_HOSTED_ACTIVATION");
 ck("fixed_roots",current.includes("ROOT = Path("+JSON.stringify(cfg.root).replaceAll('"',"'")+")")&&current.includes("TOOLCHAIN = Path("+JSON.stringify(cfg.toolchain_root).replaceAll('"',"'")+")"));
 ck("scope_exact",eq(cfg.scope,d.inventory.value.scope)&&eq(cfg.scope,d.hosted_inputs.value.scope));
 ck("limits_exact",eq(cfg.limits,d.hosted_inputs.value.limits));
 for(const [name,pin] of Object.entries(cfg.bindings))ck("binding/"+name,samePin(pin,d.binding_inputs[name].pin));
 ck("controller_pin_literal",current.includes(d.controller.pin.git_blob)&&current.includes(d.controller.pin.sha256));
 ck("controls_review_pin",samePin(cfg.peer_reviews.controls,d.controls_review.pin));
 ck("local_peer_pending",cfg.peer_reviews.local_launcher.git_blob.startsWith("INVALID_PENDING"));
 ck("lease_pending",cfg.route_lease.git_blob.startsWith("INVALID_PENDING"));
 ck("original_fixture_PASS",d.fixture_result.value.status==="PASS"&&d.fixture_result.value.tests_run===20&&d.fixture_result.value.Lean_invocations===0);
 ck("original_fixture_process",d.fixture_process.value.returncode===0&&samePin(d.fixture_process.value.report,d.fixture_result.pin));
 ck("hosted_stays_inert",d.hosted_inputs.value.ready===false);
 ck("no_hosted_main_call",!/\bC\.main\s*\(/.test(current));
 ck("no_hosted_guard_patch",!/\bC\.(?:main|validate_activation|download_toolchain|api_json)\s*=/.test(current));
 ck("no_local_network_API",!/\bC\.(?:download_toolchain|api_json|git_read)\s*\(/.test(current)&&!/\b(?:requests|urllib|subprocess)\./.test(current));
 for(const [name,needle] of d.controls)ck("control/"+name,current.includes(needle));
 const beforePos=current.indexOf("retained.chmod(0o444)"),auditPos=current.indexOf("audits = C.audit_axioms"),envelopePos=current.indexOf("envelope = C.original_envelope");
 ck("raw_before_audit_before_envelope",beforePos>=0&&beforePos<auditPos&&auditPos<envelopePos);
 ck("latch_before_version",current.indexOf("with latch.open('x')")<current.indexOf("version = C.run_process"));
 ck("process_receipt_before_audit",current.indexOf("C.atomic_json(directory/'PROCESS.json',process)")<auditPos);
 ck("inert_before_module_import",current.indexOf("cfg['ready'] is True")<current.indexOf("spec.loader.exec_module(C)"));
 ck("no_accepted_original_restore",!current.includes("restore_foundation")&&!current.includes("decode_object")&&!current.includes("copy_original"));
 const obs=d.observation.value,entries=obs.entries;
 ck("observation_qualified",obs.status==="COMPLETE_EXISTING_INSTALLATION_HASHED_NOT_ARCHIVE_REAUTHENTICATED");
 ck("observation_root",obs.root===cfg.toolchain_root);
 ck("complete_1670_records",entries.length===1670&&new Set(entries.map(x=>x.path)).size===1670);
 ck("observed_sorted",eq(entries.map(x=>x.path),[...entries.map(x=>x.path)].sort()));
 ck("observed_regular_counts",entries.filter(x=>x.kind==="file").length===1491&&entries.filter(x=>x.kind==="file").reduce((a,x)=>a+x.bytes,0)===1354248241);
 ck("observed_path_confinement",entries.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")&&["file","directory","symlink"].includes(x.kind)));
 ck("observed_link_confinement",entries.filter(x=>x.kind==="symlink").every(x=>!x.resolved_relative.startsWith("/")&&!x.resolved_relative.split("/").includes("..")));
 ck("known_executable_only",samePin(entries.find(x=>x.path==="bin/lean"),d.std2_result.value.toolchain.executable));
 ck("no_archive_identity_overclaim",current.includes("not been reauthenticated against that release archive")&&cfg.qualification.includes("not reauthenticated as the full official release archive"));
 ck("fixture3_source_pins",d.local_fixture.text.includes(d.mocked_driver_pin.git_blob)&&d.local_fixture.text.includes(d.controller.pin.git_blob)&&d.local_fixture.text.includes(d.inventory.pin.git_blob));
 ck("fixture3_all_mocked",d.local_fixture.text.includes("patch.object(D,'prepare'")&&d.local_fixture.text.includes("patch.object(D,'check_toolchain'")&&d.local_fixture.text.includes("run_process=process,audit_axioms=audit"));
 ck("fixture3_result",d.local_fixture_result.value.status==="PASS"&&d.local_fixture_result.value.checks.length===3&&d.local_fixture_result.value.checks.every(x=>x.status==="PASS")&&d.local_fixture_result.value.Lean_invocations===0);
 ck("fixture3_exact_original_driver",samePin(d.local_fixture_result.value.driver,d.mocked_driver_pin)&&samePin(d.local_fixture_result.value.tests,d.local_fixture.pin));
 ck("fixture3_process",d.local_fixture_process.value.returncode===0&&d.local_fixture_process.value.wall_seconds===60&&d.local_fixture_process.value.address_space_bytes===1073741824);
 ck("actual_inert_guard",d.inert_check.value.status==="AST_AND_INERT_READINESS_GUARD_PASS"&&d.inert_check.value.Lean_invocations===0&&d.inert_check.value.local_native_latch_absent&&d.inert_check.value.local_native_output_absent);
 ck("inert_guard_exact_stderr",d.inert_stderr.text.endsWith("RuntimeError: local route is not active\n"));
 const line=d.final_delta.value.inserted_line,older=d.final_before.text;
ck("final_deadline_single_region",current.split(line).length===2&&current.replace(line,"")===older);
ck("final_deadline_source_pins",samePin(d.final_delta.value.old_source,d.final_before.pin)&&samePin(d.final_delta.value.current_source,H.pin(current)));
ck("final_deadline_config_pins",samePin(d.final_delta.value.current_config,d.config.pin)&&samePin(d.final_delta.value.old_config,d.final_old_config.pin));
ck("final_deadline_before_acceptance",current.indexOf(line)<current.indexOf("return {'status':'ALL_OBSERVED_ENTRIES_EXACT'"));
ck("run_body_unchanged_by_deadline",pyBlocks(current).find(x=>x.name==="run").full===pyBlocks(older).find(x=>x.name==="run").full);
ck("final_only_driver_config",eq({...d.final_old_config.value,driver:cfg.driver},cfg));
ck("unchanged_execution_boundary",eq(cfg.execution_boundary,d.old_config.value.execution_boundary)&&cfg.execution_boundary.outer_process_wall_seconds===4500&&cfg.execution_boundary.post_toolchain_check_wall_seconds===60&&cfg.execution_boundary.overall_subject_controller_wall_seconds===3900);
ck("two_independent_time_bounds",current.includes("signal.alarm(65*60)")&&current.includes(line)&&cfg.execution_boundary.outer_process_wall_seconds===4500);
ck("deadline_fixture_exact_current",samePin(d.deadline_result.value.driver,d.source.pin)&&samePin(d.deadline_result.value.test,d.deadline_fixture.pin));
ck("deadline_fixture_PASS_no_native",d.deadline_result.value.status==="PASS"&&d.deadline_result.value.Lean_invocations===0&&d.deadline_result.value.toolchain_payload_reads===0);
ck("deadline_fixture_all_synthetic",d.deadline_fixture.text.includes("side_effect=[0,0,61]")&&d.deadline_fixture.text.includes("patch.object(D,'TOOLCHAIN',directory)")&&d.deadline_fixture.text.includes("pin_file=lambda path:p"));
ck("deadline_fixture_expected_error",d.deadline_result.value.observed_error==="toolchain verification final wall bound");
ck("final_author_current_source",samePin(d.final_handoff.value.current_driver,d.source.pin)&&samePin(d.final_handoff.value.current_inert_config,d.config.pin));
ck("final_author_delta",samePin(d.final_handoff.value.single_line_inverse,d.final_delta.pin));
ck("final_author_no_invocations",d.final_handoff.value.current_local_actual_subject_invocations===0&&d.final_handoff.value.current_local_actual_version_invocations===0&&d.final_handoff.value.local_inputs_ready===false);
const bad=checks.filter(x=>!x.pass);
 return {schema:"p196-std58-independent-local-launcher-comparison-v1",status:bad.length?"FAIL":"PASS",counts:{checks:checks.length,passed:checks.length-bad.length,failed:bad.length,complete_local_functions:b.length,called_frozen_helpers:details.called_helpers.length,selected_sources:58,printed_axioms:59,research_originals:0},checks,details,qualification:"Independent complete text/API/configuration review. Toolchain observation and actual synthetic receipts are read only as retained metadata. No reviewer launcher, fixture, Python, Lean, object, archive or toolchain payload action. A final ready/peer/lease binding and outer process invocation are separate."};
}
