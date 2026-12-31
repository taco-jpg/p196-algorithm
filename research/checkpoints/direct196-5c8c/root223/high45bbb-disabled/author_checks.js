function(I,H) {
  const checks=[];
  const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const test=(name,condition,detail=null)=>checks.push({name,pass:!!condition,...(!condition&&detail!==null?{detail}: {})});
  const f=k=>I.files[k],body=k=>f(k).body,j=k=>JSON.parse(body(k));
  const pp=k=>JSON.parse(I.provider_original_text[k].body);
  const triple=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const section=(s,start,end)=>{const p=s.indexOf(start),q=s.indexOf(end,p+start.length);if(p<0||q<0)throw Error("section "+start);return s.slice(p,q);};
  const C=j("Config"),G=j("Guard"),M=j("InputMap"),P=j("CurrentPlan"),HP=j("HostedPlan"),T=j("TargetSpec"),D=C.local_verified_provider;
  const A=body("Adapter"),CT=body("Controller"),W=body("Workflow"),PF=body("Preflight");
  const source=C.inputs.source.pin.git_blob,module=T.module;
  const requiredStages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
  for(const[k,v]of Object.entries(I.files))test("whole_input_pin:"+k,eq(H.pin(v.body),v.pin));
  for(const[k,v]of Object.entries(I.provider_original_text))test("original_provider_text_pin:"+k,eq(H.pin(v.body),v.pin));
  const delta=j("Delta");
  for(const[name,d]of Object.entries(delta.code)){
    const donor=Object.values(I.files).find(v=>v.pin.git_blob===d.from.git_blob);
    let next=donor.body;
    for(const e of d.edits){
      test("edit_forward_positions:"+name+":"+e.label,e.from_offsets.every(p=>next.slice(p,p+e.from.length)===e.from));
      for(const p of [...e.from_offsets].reverse())next=next.slice(0,p)+e.to+next.slice(p+e.from.length);
    }
    test("exact_forward:"+name,next===body(name)&&eq(H.pin(next),d.to));
    for(const e of [...d.edits].reverse()){
      test("edit_inverse_positions:"+name+":"+e.label,e.to_offsets.every(p=>next.slice(p,p+e.to.length)===e.to));
      for(const p of [...e.to_offsets].reverse())next=next.slice(0,p)+e.from+next.slice(p+e.to.length);
    }
    test("exact_inverse:"+name,next===donor.body&&eq(H.pin(next),d.from));
  }
  for(const d of delta.metadata){
    const from=Object.values(I.files).find(v=>v.pin.git_blob===d.from.git_blob),to=f(d.name),s=d.raw_utf16_splice;
    test("metadata_forward:"+d.name,from.body.slice(0,s.offset)+s.insert+from.body.slice(s.offset+s.remove.length)===to.body);
    test("metadata_inverse:"+d.name,to.body.slice(0,s.offset)+s.remove+to.body.slice(s.offset+s.insert.length)===from.body);
  }
  test("LocalRun_whole_literal",section(A,"class LocalRun:","\ndef run(")===section(body("DonorAdapter"),"class LocalRun:","\ndef run("));
  test("new_provider_function_whole_literal",section(A,"def verified_local_provider_inputs(","def consumed_receipt_source(")===body("ProviderFunction"));
  test("source_singleton",source==="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e"&&module==="P196.Direct196Overflow.BHighCarryShortBlock");
  test("disabled_config",C.execution_authorized===false&&C.status==="DISABLED_REVIEW_PENDING_COPIED_PROVIDER_SINGLETON");
  test("disabled_guard",G.execution_authorized===false&&G.status==="DISABLED_REVIEW_PENDING_HIGH45BBB_FIRST_ENTRY");
  test("disabled_hosted",HP.execution.authorized===false&&HP.status!=="ROOT_FROZEN_HOSTED45BBB6_COPIED_PROVIDER");
  test("one_target_no_iteration",eq(HP.execution.targets,["45bbb6"])&&C.automatic_target_iteration===false&&HP.execution.automatic_target_iteration===false&&HP.execution.automatic_retry===false);
  test("resource_policy",eq(C.limits,JSON.parse(body("DonorConfig")).limits)&&eq(HP.execution.limits,C.limits)&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30);
  test("four_stages",eq(T.required_leaf_stage_order,requiredStages)&&eq(HP.execution.stages,requiredStages)&&T.required_leaf_stage_count===4);
  test("query_event_contract",eq(T.ordered_native_events,[1,0,2,1])&&eq(HP.execution.query_events,[1,0,2,1]));
  test("source_lifetime_separate",C.context.endsWith("/contexts/45bbb6")&&C.control_root.endsWith("/high_block_firstentry_45bbb6_v1")&&C.consumption_root.endsWith("/local_first_entry_consumption"));
  const actualBindings={adapter_pin:"Adapter"};
  for(const[k,n]of Object.entries(actualBindings))test("config_binding:"+k,eq(C[k],f(n).pin));
  test("config_guard_binding",eq(C.fresh_authority.pin,f("Guard").pin));
  for(const[k,n]of Object.entries({source:"TargetSource",audit:"TargetFull",imported_axiom:"TargetImported",plan:"CurrentPlan",target:"TargetSpec",source_peer:"PeerBinding"}))test("config_input:"+k,eq(C.inputs[k].pin,f(n).pin));
  for(const[k,n]of Object.entries({adapter:"Adapter",config:"Config",guard:"Guard",input_map:"InputMap",finalizer:"Finalizer",source_peer:"PeerBinding",source_target:"TargetSpec"}))test("hosted_fresh:"+k,eq(HP.fresh[k],f(n).pin));
  test("hosted_tests_binding",eq(HP.preflight.pin,f("Preflight").pin)&&HP.preflight.test_count===8&&HP.preflight.original_test_count===14&&HP.preflight.required_before_artifact_acquisition===true);
  test("hosted_original_envelope",eq(HP.original_envelope,f("OriginalEnvelope").pin));
  test("hosted_original_hydration_literal",eq(HP.original_artifact,j("DonorHostedPlan").original_artifact)&&eq(HP.hydration_limits,j("DonorHostedPlan").hydration_limits)&&HP.hydration_limits.archive_downloads===1);
  test("original_metadata_scope_literal",eq(HP.original,j("DonorHostedPlan").original)&&eq(HP.original_scope,j("DonorHostedPlan").original_scope));
  test("runtime1497_exact",D.files.ready.pin.bytes===581339&&j("OriginalReady").runtime_records.length===1497&&eq(pp("ready").runtime_records,j("OriginalReady").runtime_records));
  const historical=j("HistoricalPlan");
  test("closure_counts",eq([P.provider_count,P.pending_provider_count,P.target_count,P.node_count,P.project_import_edges],[4,0,1,5,4]));
  test("mathematical_graph_literal",eq(P.graph,historical.graph)&&eq(P.topological_order,historical.topological_order)&&eq(P.targets,historical.targets));
  test("no_pending_provider",Object.keys(P.pending_providers).length===0);
  const originalNames=Object.keys(historical.providers);
  test("three_original_rows",originalNames.length===3);
  for(const name of originalNames){
    test("old_provider_whole_literal:"+name,eq(P.providers[name],historical.providers[name]));
    test("old_provider_local_plan_literal:"+name,eq(P.providers[name],pp("plan").providers[name]));
    const row=j("OriginalReady").restored_accepted_objects.filter(r=>r.module===name);
    test("old_ready_unique:"+name,row.length===1);
    if(row.length===1){
      test("old_source_pair:"+name,eq(triple(P.providers[name].source),{bytes:row[0].source_identity.bytes,sha256:row[0].source_identity.sha256,git_blob:row[0].source_git_blob}));
      test("old_object_pair:"+name,eq(triple(P.providers[name].object),{bytes:row[0].bytes,sha256:row[0].sha256,git_blob:row[0].object_git_blob}));
      test("old_no_replay:"+name,row[0].provider_compilation_or_replay===false);
    }
  }
  const local=P.providers[D.module];
  test("local_status_qualified",local.status==="LOCAL_FOUR_GATE_VERIFIED"&&local.authority.canonical_registry_admission===false);
  test("local_raw_identity",eq(local.source,D.source)&&eq(local.object,D.object)&&eq(D.object,I.provider_binary_expected));
  for(const[k,v]of Object.entries(historical.pending_providers[D.module]))if(!["status","object"].includes(k))test("pending_api_retained:"+k,eq(local[k],v));
  for(const[k,n]of Object.entries({source:"TargetSource",audit:"TargetFull",imported_axiom:"TargetImported"})){
    const raw=body(n),commands=raw.split("\n").filter(s=>s.trimStart().startsWith("#"));
    test("target_source_pin:"+k,eq(H.pin(raw),C.inputs[k].pin)&&T[k+"_git_sha1"]===C.inputs[k].pin.git_blob&&eq(T[k+"_pin"],[C.inputs[k].pin.bytes,C.inputs[k].pin.sha256]));
    test("target_commands:"+k,eq(commands,T[k+"_commands"]));
    test("target_imports:"+k,eq([...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),T[k+"_imports"]));
    test("target_query_count:"+k,T[k+"_queries"].length===({source:1,audit:1,imported_axiom:2})[k]);
  }
  test("one_full_literal_type",(body("TargetFull").match(/^example\b/gm)||[]).length===1&&T.literal_declarations===1&&T.public_theorem_declarations===1&&T.predicate_declarations===0);
  const SP=j("SourcePeerOriginal"),PB=j("PeerBinding");
  test("original_closed_source_peer",SP.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&SP.failures===0&&eq(PB.original_packet,f("SourcePeerOriginal").pin));
  test("original_peer_selected_tuple",eq(SP.selected.source,C.inputs.source.pin)&&eq(SP.selected.full,C.inputs.audit.pin)&&eq(SP.selected.imported,C.inputs.imported_axiom.pin)&&eq(SP.selected.plan,f("HistoricalPlan").pin));
  test("additive_peer_binding",eq(PB.historical_plan,f("HistoricalPlan").pin)&&eq(PB.plan,f("CurrentPlan").pin)&&eq(PB.original_report,f("SourcePeerReport").pin));
  const paths=new Set();
  test("input_count",M.files.length===111&&eq(M.files,HP.fresh.files)&&M.pending_files.length===0);
  for(const row of M.files){
    test("safe_stage_row:"+row.path,!paths.has(row.path)&&!row.path.startsWith("/")&&!row.path.split("/").some(p=>p===".."||p==="."||p==="")&&row.mode===420&&row.operation==="ADD_NEW_CONTROL_ROOT_FILE"&&/^[0-9a-f]{40}$/.test(row.pin.git_blob)&&/^[0-9a-f]{64}$/.test(row.pin.sha256)&&Number.isSafeInteger(row.pin.bytes)&&row.pin.bytes>=0);paths.add(row.path);
  }
  const lookup=p=>M.files.find(r=>r.path===p);
  for(const[k,n]of Object.entries({ "controls/local_copied_provider.py":"Adapter","CONFIG.local.json":"Config","controls/finalize_four.py":"Finalizer","inputs/authority_rebind/HIGH_BLOCK_AUTHORITY.json":"Guard"}))test("staged_selected:"+k,eq(lookup(k)?.pin,f(n).pin));
  for(const [role,rec]of Object.entries(D.files))test("staged_local_provider:"+role,eq(lookup(rec.path)?.pin,rec.pin));
  for(const rec of Object.values(C.inputs))test("staged_target:"+rec.path,eq(lookup(rec.path)?.pin,rec.pin));
  for(const rec of Object.values(C.source_history))test("staged_history:"+rec.path,eq(lookup(rec.path)?.pin,rec.pin));
  const SC=j("StageContract");
  test("reviewable_stage118",SC.stage_files.length===118&&new Set(SC.stage_files.map(r=>r.path)).size===118);
  for(const row of SC.stage_files)test("stage_contract_mode:"+row.path,row.mode==="100644");
  for(const row of M.files)test("stage_contract_input:"+row.path,SC.stage_files.some(x=>x.path===SC.packet_path+"/inputs/"+row.path&&eq(x.pin,row.pin))||SC.stage_files.some(x=>x.path.endsWith("/"+row.path)&&eq(x.pin,row.pin)));
  const ACT=j("ActivationTemplate"),donorACT=j("DonorActivation");
  test("activation_exact_keyset",eq(Object.keys(ACT).sort(),Object.keys(donorACT).sort()));
  test("activation_disabled",ACT.status==="DISABLED_NOT_ACTIVATED"&&ACT.independent_control_review===null&&ACT.stage_commit===null);
  test("activation_exact_bindings",eq(ACT.controller,f("Controller").pin)&&eq(ACT.workflow,f("Workflow").pin)&&eq(ACT.plan,f("HostedPlan").pin)&&ACT.target==="45bbb6"&&ACT.source===source);
  test("activation_only_added_guard",CT.includes('G["check_activation_identity"](expected,a,env,event,commit,run)'));
  test("new_control_peer_covers_adapter",["adapter","config","guard","input_map"].every(k=>CT.includes('control_review["'+k+'"]==F["'+k+'"]')));
  for(const token of ['PLAN_PIN=','CONTROLLER_PIN='])test("selected_bootstrap_token:"+token,(token==="PLAN_PIN="?CT:W).includes(token));
  test("controller_plan_bootstrap",CT.includes(f("HostedPlan").pin.sha256)&&CT.includes(f("HostedPlan").pin.git_blob));
  test("workflow_controller_bootstrap",W.includes(f("Controller").pin.sha256)&&W.includes(f("Controller").pin.git_blob));
  test("workflow_read_only",W.includes("  contents: read\n  actions: read\n")&&!W.includes("contents: write")&&!W.includes("actions: write"));
  test("workflow_sole_attempt",W.includes("github.run_attempt == 1")&&W.includes('os.environ["GITHUB_RUN_NUMBER"]=="1"')&&W.includes('os.environ["GITHUB_RUN_ATTEMPT"]=="1"'));
  test("workflow_failure_evidence",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("local_first_entry_consumption/")&&W.includes("/contexts/45bbb6/evidence/"));
  test("preflight_eight_functions",(PF.match(/^    def test_[0-9]+_/gm)||[]).length===8);
  test("actual_local_provider_preflight",PF.includes("adapter.verified_local_provider_inputs(C,plan,original_ready)")&&PF.includes("adapter.verified_local_provider_inputs(bad,plan,original_ready)"));
  test("preflight_before_archive",CT.indexOf('G["one_process"]("pure_copied_provider_preflight"')<CT.indexOf('H["original_artifact"]('));
  test("preflight14_and8_required",CT.includes('r"Ran 14 tests in "')&&CT.includes('r"Ran 8 tests in "')&&CT.includes('required_before_artifact_acquisition'));
  test("unentered_until_durable_marker",A.indexOf("consume_once(CONSUMPTION,T,entry)")<A.indexOf("try:obj.execute()")&&A.includes('fcntl.LOCK_EX|fcntl.LOCK_NB')&&A.includes('new(destination,raw,0o444)')&&A.includes("os.fsync(fd)"));
  test("no_provider_execution_path",A.includes("O.TARGETS=[spec]")&&A.includes('"provider_compilation_or_replay":False')&&HP.local_verified_provider.provider_execution_permitted===false);
  test("original_cleanup_reused",CT.includes('"one_process"')&&CT.includes('G["one_process"]("native_entry"')&&!CT.includes("subprocess.Popen("));
  test("original_token_stripping_held",body("OriginalEnvelope").includes('if not any(word in k.upper() for word in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))')&&body("OriginalEnvelope").includes("env=child_environment(os.environ)"));
  const DG=j("DonorGuard");
  for(const k of ["guards","inputs","historical_excluded_source_ids","original_guard_recovery","guard8_recovery","guard9_recovery"])test("old_authority_whole_literal:"+k,eq(G[k],DG[k]));
  test("bounded861_44",G.consumed_count===861&&G.consumed_source_ids.length===861&&new Set(G.consumed_source_ids).size===861&&G.reserved_source_ids.length===44);
  test("high_unconsumed",!G.consumed_source_ids.includes(source)&&!G.reserved_source_ids.includes(source)&&G.root_reserved_sources.includes(source));
  test("post_basis_actual6",G.post_basis_entries.length===6&&C.additional_actual_entries.length===3);
  const recent=[["ClockConsumption","ClockCompletion",false,1],["LiftConsumption","LiftCompletion",true,4],["RepairedClockConsumption","RepairedClockCompletion",true,4]];
  for(let i=0;i<recent.length;i++){
    const [en,dn,accepted,n]=recent[i],e=j(en),done=j(dn),r=C.additional_actual_entries[i];
    test("actual_receipt_source:"+en,e.source===done.source&&e.source===r.source&&e.automatic_reentry_allowed===false&&G.consumed_source_ids.includes(e.source));
    test("actual_receipt_result:"+dn,done.accepted===accepted&&done.actual_stages===n&&done.started_stages===n&&done.provider_executions===0&&eq(done.source_consumption,f(en).pin));
    test("actual_receipt_stage_scope:"+dn,eq(done.not_run_stages,n===4?[]:requiredStages.slice(1)));
    test("actual_receipt_staged:"+en,eq(lookup(r.consumption.path)?.pin,f(en).pin)&&eq(lookup(r.completion.path)?.pin,f(dn).pin));
  }
  const report=pp("report"),completion=pp("completion"),entry=pp("source_consumption"),ready=pp("ready"),oldConfig=pp("config"),oldGuard=pp("guard"),oldTarget=pp("target"),pub=pp("publication_manifest");
  const pinRole=k=>I.provider_original_text[k]?.pin??I.provider_binary_expected;
  const bound=(role,want)=>{const got=pinRole(role);return got.bytes===want.bytes&&got.sha256===want.sha256&&(!("git_blob"in want)||got.git_blob===want.git_blob);};
  test("local_complete_pass",report.status==="PASS_LOCAL_ALL_FOUR_GATES"&&completion.status===report.status&&completion.accepted===true&&completion.actual_stages===4&&completion.started_stages===4&&completion.provider_executions===0);
  test("local_target_singleton",eq(report.target_order,[D.module])&&eq(report.accepted_modules,[D.module])&&eq(report.final_input_integrity_errors,[])&&eq(report.local_final_integrity_errors,[]));
  test("local_complete_receipt_links",bound("report",completion.result)&&bound("source_consumption",completion.source_consumption)&&bound("source_consumption",report.source_consumption.pin));
  test("local_complete_marker",entry.source===D.source.git_blob&&completion.source===entry.source&&entry.module===D.module&&completion.module===D.module&&entry.automatic_reentry_allowed===false);
  test("local_ready_links",bound("ready",entry.ready)&&bound("ready",entry.three_provider_ready)&&bound("ready",report.three_provider_context.ready));
  for(const role of ["config","adapter"])test("local_"+role+"_links",bound(role,entry[role])&&bound(role,ready[role]));
  test("local_guard_links",bound("guard",entry.fresh_authority)&&bound("guard",entry.reservation)&&bound("guard",entry.current_consumption)&&bound("guard",oldConfig.fresh_authority.pin));
  test("local_original_ready_scope",ready.provider_count===3&&ready.restored_accepted_objects.length===3&&ready.context_files.length===9&&ready.source===D.source.git_blob&&ready.module===D.module&&ready.context===entry.context&&ready.context===oldConfig.context);
  test("local_original_query_contract",eq(ready.selected_target,oldTarget)&&eq(["source","imported_axiom","audit"].map(k=>oldTarget[k+"_queries"].length),[4,8,4])&&oldTarget.literal_declarations===4);
  for(const role of ["source","audit","imported_axiom"]){
    const pin=pinRole(role),records=ready.context_files.filter(r=>r.path==="work/source/"+oldTarget[role+"_relative_path"]);
    test("local_prepared_source:"+role,bound(role,oldConfig.inputs[role].pin)&&pin.git_blob===oldTarget[role+"_git_sha1"]&&records.length===1&&records[0].bytes===pin.bytes&&records[0].sha256===pin.sha256&&records[0].permissions===292);
  }
  test("local_stage_order",eq(report.stages.map(s=>s.kind),requiredStages));
  for(const s of report.stages){
    const role="stage_"+s.kind,suffix=s.kind==="default_replay"?"_default_same_object_replay":"_"+s.kind,label="01_"+D.module+suffix;
    test("local_stage:"+s.kind,s.status==="PASS"&&s.returncode===0&&s.started===true&&s.role==="leaf"&&s.label===label&&s.log.path==="logs/"+label+".log"&&bound(role,s.log));
  }
  const objs=report.generated_objects_preserved.filter(x=>x.module===D.module),mods=report.modules.filter(x=>x.module===D.module);
  test("local_accepted_object",objs.length===1&&mods.length===1&&objs[0].component_accepted===true&&mods[0].accepted===true&&bound("accepted_object",objs[0])&&bound("accepted_object",mods[0].compiled_object)&&objs[0].logical_git_blob===D.object.git_blob);
  test("local_publication_run",pub.repository==="taco-jpg/p196-algorithm"&&pub.target_module===D.module&&pub.target_source===D.source.git_blob&&pub.original_run===D.original_run.run_id&&pub.original_job===D.original_run.job_id&&pub.original_head===D.original_run.head&&pub.publication_run===D.publication_run.run_id);
  for(const role of ["report","completion","source_consumption","ready","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"]){
    const rows=pub.selected.filter(r=>r.role===role);test("local_publication_member:"+role,rows.length===1&&eq(rows[0].original,D.files[role].pin));
  }
  test("raw_object_not_falsely_acquired",I.provider_binary_bytes_acquired_by_author===false&&D.provider_execution_permitted===false&&D.canonical_registry_promotion===false);
  return {schema:"p196.high45bbb.author-check-result.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_TEXT_METADATA_ONLY":"FAIL_SOURCE_TEXT_METADATA",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,python_tests:"NOT_RUN_REQUIRED_BEFORE_HYDRATION",native_invocations:0,provider_executions:0,target_source:source};
}
