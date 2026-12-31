return function reviewReceiver26(P) {
  "use strict";
  const H=new Function(P.hash_helper.body)(),F=P.files,checks=[];
  const json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  function need(id,ok,detail){checks.push({id,passed:!!ok,detail:detail===undefined?null:detail});}
  function exact(id,body,p){const got=H.pin(body);need(id,eq(got,pin(p)),{expected:pin(p),actual:got});}
  function unit(src,name){
    const ls=src.split("\n"),i=ls.findIndex(l=>new RegExp("^( *)def "+name+"\\(").test(l));
    if(i<0)throw Error("Missing Python unit "+name);
    const indent=ls[i].match(/^ */)[0].length;let j=i+1;
    for(;j<ls.length;j++)if(/^\s*(?:def |class )/.test(ls[j])&&ls[j].match(/^ */)[0].length<=indent)break;
    return ls.slice(i,j).join("\n").trimEnd();
  }
  const runner=F["HOSTED_RUNNER.py"],prepare=F["prepare_receiver.py"],tests=F["test_receiver_context.py"];
  const M=JSON.parse(P.selected_manifest.body),D=JSON.parse(F["EXACT_CONTROL_DELTA.json"]);
  const C=JSON.parse(F["CONFIG.unactivated.json"]),closed=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
  const plan=JSON.parse(F["SELECTED26_DEPENDENCY_PLAN.json"]),targets=JSON.parse(F["TARGETS.json"]),T=targets[0];
  const peer=JSON.parse(F["CURRENT_SOURCE_REVIEW.json"]),peerMap=JSON.parse(F["source_peer/PACKET.json"]);
  const context=JSON.parse(F["EXECUTABLE_CONTEXT.json"]),registry=JSON.parse(F["ACCEPTED1038.json"]),ledger=JSON.parse(F["CONSUMED710.json"]),join=JSON.parse(F["JOIN_ACCEPTED1038.json"]);
  exact("manifest.exact",P.selected_manifest.body,P.selected_manifest.pin);
  need("manifest.fixed_git",P.selected_manifest.pin.git_blob==="f19d577fd0ead66dd683f068eb11de63b2663bc8");
  exact("hash.exact",P.hash_helper.body,P.hash_helper.pin);
  need("hash.fixed_git",P.hash_helper.pin.git_blob==="7d7b238906d71611d127b26f82e32e94647fed9b");
  need("manifest.disabled_scope",M.status==="UNACTIVATED_SOURCE_ONLY_PYTHON_TESTS_REQUIRED"&&M.activation===false&&M.native_actions===0&&M.provider_count===26&&M.target_count===1&&M.node_count===27&&M.project_edges===42);
  need("manifest.exact_file_set",M.files.length===20&&Object.keys(F).length===20&&new Set(M.files.map(x=>x.name)).size===20&&M.files.every(x=>Object.hasOwn(F,x.name)));
  for(const r of M.files){
    exact("file."+r.name,F[r.name],r.pin);
    need("file.mode_and_path."+r.name,r.mode==="100644"&&!r.name.startsWith("/")&&!r.name.split("/").some(x=>["",".",".."].includes(x))&&!/\.(?:olean|so|zip|tar|zst)$/.test(r.name));
  }
  for(const [k,r] of Object.entries(P.reference))exact("reference."+k,r.body,r.pin);
  const refKeys={runner:"a0_runner",prepare:"a0_prepare",tests:"a0_tests"};
  let editCount=0;
  for(const c of D.code_edits){
    const original=P.reference[refKeys[c.donor_key]].body;let selected=original;
    exact("delta.original."+c.donor_key,original,c.original);
    for(const [j,e] of c.edits.entries()){
      const n=selected.split(e.before).length-1;
      need("delta.forward_count."+c.donor_key+"."+j,n===e.occurrences,{label:e.label,count:n});
      selected=selected.split(e.before).join(e.after);editCount++;
    }
    need("delta.forward_whole."+c.donor_key,selected===F[c.selected_path]);
    exact("delta.selected."+c.donor_key,selected,c.selected);
    let recovered=selected;
    for(const [j,e] of [...c.edits].reverse().entries()){
      const n=recovered.split(e.after).length-1;
      need("delta.reverse_count."+c.donor_key+"."+j,n===e.occurrences,{label:e.label,count:n});
      recovered=recovered.split(e.after).join(e.before);
    }
    need("delta.inverse_whole."+c.donor_key,recovered===original);
  }
  for(const c of D.data_changes){
    exact("delta.data_before."+c.donor_key,c.before,c.original);
    exact("delta.data_after."+c.donor_key,c.after,c.selected);
    need("delta.data_selected."+c.donor_key,F[c.selected_path]===c.after);
  }
  need("delta.source_control_only",D.status==="SOURCE_CONTROL_ONLY_UNACTIVATED");
  const originalRunner=P.reference.a0_runner.body;
  const critical=["parse_queries","stage","download","native_environment","check_lease","zip_member","decode_historical","restore_one","execute","emit_leaf_failure_excerpt","emit_public_admitted_evidence"];
  const units={};
  for(const n of critical){const a=unit(runner,n),b=unit(originalRunner,n);units[n]=H.pin(a);need("literal_unit."+n,a===b,units[n]);}
  need("literal_unit.archive_token_only",unit(runner,"original_actions_archive").replace('"LATE333_ACTIONS_TOKEN"','"A0_ACTIONS_TOKEN"')===unit(originalRunner,"original_actions_archive"));
  need("literal_unit.initialization_schema_only",unit(runner,"__init__").replace("p196-late333-core26-native-result-v1","p196-a0-core124-native-result-v1")===unit(originalRunner,"__init__"));
  need("literal_resources",runner.slice(runner.indexOf("LEAN_SHA ="),runner.indexOf("class VerificationError"))===originalRunner.slice(originalRunner.indexOf("LEAN_SHA ="),originalRunner.indexOf("class VerificationError")));

  const embedded=JSON.parse(JSON.parse(runner.match(/^TARGETS = json.loads\((.*)\)$/m)[1]));
  need("target.embedded_literal",eq(embedded,targets)&&targets.length===1);
  need("target.exact_module",T.module==="P196.Direct196Overflow.BThreeThreeThreeLateExclusion"&&T.enabled===false&&T.activation_authority==="NONE_UNACTIVATED_REVIEW_REQUIRED");
  const expectedSource={source:"bef9e986b1492d774274e3febf196b1e97e9e4a7",audit:"64455604e6e0f4c5e665ccc724a8fd1c519498e0",imported_axiom:"527ede3c696f83ece41fda2390d9fe6f71a2a777"};
  const endpoint="Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible";
  for(const kind of ["source","audit","imported_axiom"]){
    const body=F[T[kind+"_archive_path"]],actual=H.pin(body);
    need("target."+kind+".identity",actual.git_blob===expectedSource[kind]&&actual.git_blob===T[kind+"_git_sha1"]&&eq([actual.bytes,actual.sha256],T[kind+"_pin"]));
    need("target."+kind+".archive_mapping",T[kind+"_archive_path"]==="source/"+T[kind+"_path"]+".txt"&&T[kind+"_path"]===T[kind+"_relative_path"]);
    const imports=Array.from(body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
    const commands=body.split("\n").filter(l=>l.trimStart().startsWith("#"));
    need("target."+kind+".imports",eq(imports,T[kind+"_imports"]));
    need("target."+kind+".queries",eq(commands,T[kind+"_commands"])&&eq(T[kind+"_queries"],[["axioms",endpoint]]));
  }
  need("target.hierarchical_object",T.object_relative_path===T.module.replaceAll(".","/")+".olean"&&T.source_relative_path===T.module.replaceAll(".","/")+".lean");
  need("target.full_one_no_predicate",T.literal_declarations===1&&T.public_theorem_declarations===1&&T.predicate_declarations===0&&T.imported_axiom_literal_declarations===0);
  const order=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
  need("target.ordered_four_gates",eq(T.required_leaf_stage_order,order)&&T.required_leaf_stage_count===4&&eq(C.required_leaf_actions,order));
  need("target.query_counts_1_0_1_1",eq([T.source_queries.length,0,T.imported_axiom_queries.length,T.audit_queries.length],[1,0,1,1]));
  need("target.core_only_provider_scope",eq(T.provider_scope,{accepted:26,pending:0,targets:1,nodes:27,provider_project_edges:41,total_project_edges:42,standard_runtime_roots:["Lean","Std"],provider_execution_permitted:false}));
  need("source_peer.exact_completed_report",H.pin(F["CURRENT_SOURCE_REVIEW.json"]).git_blob==="d8046576831ce80af71f6253a13c0eb449c999aa"&&peer.schema==="p196-late333-independent-whole-source-api-peer-v1"&&peer.status==="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED"&&peer.actual.failed===0&&peer.findings.length===0);
  need("source_peer.exact_map",H.pin(F["source_peer/PACKET.json"]).git_blob==="d28f239ab1ee9557802915f15e551297b4ba4027"&&peerMap.report.git_blob===T.source_review_blob&&T.source_review_packet==="d28f239ab1ee9557802915f15e551297b4ba4027");
  need("source_peer.core_identity",peer.selected.core.module===T.module&&peer.selected.core.source.git_blob===T.source_git_sha1&&peer.selected.core.full_audit.git_blob===T.audit_git_sha1&&peer.selected.core.imported_audit.git_blob===T.imported_axiom_git_sha1&&peer.selected.core.plan.git_blob===T.source_plan_git_sha1&&peer.selected.core.providers===26&&peer.selected.core.pending===0);
  need("source_peer.runtime_schema_matches",runner.includes('source_review["schema"] == "p196-late333-independent-whole-source-api-peer-v1"')&&runner.includes('source_review["selected"]["core"]["plan"]["git_blob"] == PHYSICAL_CUSTODY_GIT')&&runner.includes('source_review["actual"]["failed"] == 0 and source_review["findings"] == []'));

  const oldClosed=JSON.parse(D.data_changes.find(x=>x.donor_key==="closed").before);
  const oldRows=Object.fromEntries(oldClosed.rows.map(r=>[r.module,r]));
  const rows=Object.fromEntries(closed.rows.map(r=>[r.module,r]));
  const providers=plan.providers, names=Object.keys(providers);
  const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]);
  need("selection.exact26",names.length===26&&closed.rows.length===26&&Object.keys(rows).length===26&&selected.length===26&&eq(selected,closed.topological_order));
  need("selection.plan_counts",plan.inherited_provider_count===26&&plan.pending_provider_count===0&&Object.keys(plan.pending_providers).length===0&&plan.node_count===27&&plan.targets.length===1&&plan.project_import_edges===42);
  need("selection.plan_fixed_pin",H.pin(F["SELECTED26_DEPENDENCY_PLAN.json"]).git_blob==="af9d72c835a7506c642d4cfc148aaf2063a864cb");
  const positions=Object.fromEntries(plan.topological_order.map((m,j)=>[m,j]));
  need("selection.unique_complete_order",plan.topological_order.length===27&&Object.keys(positions).length===27&&Object.keys(plan.graph).length===27&&Object.keys(plan.graph).every(m=>Object.hasOwn(positions,m)));
  let edges=0;
  for(const [m,deps] of Object.entries(plan.graph)){
    need("graph.imports."+m,eq(deps,m===T.module?T.source_imports:providers[m]?.imports));
    need("graph.order."+m,deps.every(d=>["Lean","Std"].includes(d)||(Object.hasOwn(positions,d)&&positions[d]<positions[m])));
    edges+=deps.filter(d=>d.startsWith("P196.")).length;
  }
  const reachable=new Set();function walk(m){if(["Lean","Std"].includes(m)||reachable.has(m))return;reachable.add(m);for(const d of plan.graph[m]||[])walk(d);}walk(T.module);
  need("graph.all_reachable",reachable.size===27&&Object.keys(plan.graph).every(m=>reachable.has(m))&&edges===42);
  need("graph.restoration_order",eq(closed.topological_order,plan.topological_order.filter(m=>m!==T.module)));
  let sourceBytes=0,objectBytes=0;
  for(const m of names){
    const r=rows[m],p=providers[m];
    need("provider.whole_original_row."+m,eq(r,oldRows[m]));
    need("provider.whole_selected_record."+m,eq(r.selected_record,p));
    need("provider.imports."+m,eq(r.imports,p.imports));
    need("provider.original_authority."+m,!!r.original_authority&&Object.keys(r.original_authority).length>0&&eq(r.original_authority,oldRows[m].original_authority));
    need("provider.metadata_no_new_custody."+m,r.current_receiver_bytes_verified===false);
    for(const [kind,suffix] of [["source",".lean"],["object",".olean"]]){
      const p0=r["raw_"+kind],route=r[kind+"_transport"],relative=m.replaceAll(".","/")+suffix;
      need("provider.raw_pin."+m+"."+kind,eq(p0,pin(p[kind]))&&eq(route.raw_pin,p0));
      need("provider.actions_route."+m+"."+kind,route.kind==="actions_artifact_member"&&route.archive==="original334_actions"&&route.member.endsWith("/"+relative)&&r.destination[kind].endsWith("/"+relative));
    }
    sourceBytes+=r.raw_source.bytes;objectBytes+=r.raw_object.bytes;
  }
  need("provider.totals",sourceBytes===461166&&objectBytes===26342944&&closed.raw_totals.provider_sources===sourceBytes&&closed.raw_totals.provider_objects===objectBytes);
  need("provider.categories",eq(closed.categories,{original334_actions:26,historical_physical_carriers:0,individual_accepted_archives:0,m203_ordinary_git_files:0}));
  need("provider.all90_descriptors_retained_only",eq(closed.physical_git_inputs,oldClosed.physical_git_inputs)&&closed.physical_git_inputs.length===90&&closed.unused_transport_metadata.current_carrier_fetches===0&&closed.unused_transport_metadata.selected_original_actions_members===52);
  need("provider.original_archives_literal",eq(closed.archives,oldClosed.archives));
  need("provider.selected_actions_guard",runner.includes('row[kind + "_transport"]["kind"] == "actions_artifact_member" and\n                    row[kind + "_transport"]["archive"] == "original334_actions"'));
  need("provider.restoration_only_selected",unit(runner,"restore_providers").includes('for module in self.closure["topological_order"]:')&&unit(runner,"restore_providers").includes('row = self.expected_providers[module]')&&!/self\.stage\(/.test(unit(runner,"restore_providers")));
  need("provider.restored_count_total_guards",unit(runner,"restore_providers").includes('== 26,')&&unit(runner,"restore_providers").includes('== 461166 and')&&unit(runner,"restore_providers").includes('== 26342944,'));
  const artifact=closed.archives.original334_actions;
  need("transport.exact_original_artifact",artifact.repository==="taco-jpg/p196-algorithm"&&artifact.artifact_id===17973092001&&artifact.run_id===52100455722&&artifact.run_attempt===1&&artifact.job_id===161099927304&&artifact.bytes===472674181&&artifact.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc");
  need("transport.original_qualifications",closed.authority_policy.historical_fourth_gate_imputed===false&&closed.authority_policy.receiver_current_availability_established===false&&closed.status==="EXACT_ORIGINAL_ROUTE_METADATA_UNACTIVATED_NO_CURRENT_OBJECT_CUSTODY");
  exact("registry.configuration_pin",F["ACCEPTED1038.json"],C.accepted_registry_pin);
  exact("ledger.configuration_pin",F["CONSUMED710.json"],C.consumed_ledger_pin);
  need("registry.exact1038",registry.length===1038&&new Set(registry.map(r=>r.module)).size===1038);
  need("ledger.exact710",ledger.count===710&&ledger.consumed_source_ids.length===710&&new Set(ledger.consumed_source_ids).size===710);
  const joinRows=Object.fromEntries(join.rows.map(r=>[r.module,r]));
  for(const m of names){
    const r=rows[m],j=joinRows[m],modules=registry.filter(x=>x.module===m);
    const sources=registry.filter(x=>x.source?.git_blob===r.raw_source.git_blob||x.source?.sha256===r.raw_source.sha256);
    const objects=registry.filter(x=>x.object?.git_blob===r.raw_object.git_blob||x.object?.sha256===r.raw_object.sha256);
    need("snapshot.zero_overlap."+m,modules.length===0&&sources.length===0&&objects.length===0);
    need("snapshot.literal_join."+m,j&&eq(j.source,r.raw_source)&&eq(j.object,r.raw_object)&&eq(j.original_authority,r.original_authority)&&j.registry_module_matches.length===0&&j.registry_source_matches.length===0&&j.registry_object_matches.length===0);
  }
  need("snapshot.selected_source_unconsumed",!ledger.consumed_source_ids.includes(T.source_git_sha1)&&join.selected_target_consumed===false);
  need("snapshot.honest_no_reservation",join.provider_count===26&&join.external_count===26&&join.module_intersection===0&&join.source_collision_count===0&&join.object_collision_count===0&&join.fresh_owner_check_required===true&&join.reservation===null&&join.native_actions===0);
  need("snapshot.raw_registry_not_current_lease",C.task===null&&C.approved_task_id===null&&C.deduplication.selected_target_scope_checked===false&&C.deduplication.no_other_selected_target_launch_active===false&&C.deduplication.no_observed_selected_target_acceptance===false&&C.deduplication.current_core_source_consumption_checked===false);

  const oldConfig=JSON.parse(P.reference.a0_config.body);
  need("activation.disabled_and_unbound",C.enabled===false&&C.activation_id===null&&C.approved_preparation_commit===null&&C.approved_workflow_sha256===null&&C.current_control_review_pin===null&&C.task===null&&C.required_actor.owner===null&&C.required_actor.agentNumber===null);
  need("activation.runner_bound",C.approved_runner_sha256===H.pin(runner).sha256);
  need("activation.target_and_plan_bound",eq(C.target_order,[T.module])&&C.maximum_new_targets===1&&C.physical_custody_sha256===H.pin(F["SELECTED26_DEPENDENCY_PLAN.json"]).sha256);
  need("activation.closed_and_source_peer_bound",eq(C.closed_manifest_pin,[H.pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,H.pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256])&&eq(C.current_source_review_pin,[H.pin(F["CURRENT_SOURCE_REVIEW.json"]).bytes,H.pin(F["CURRENT_SOURCE_REVIEW.json"]).sha256]));
  need("activation.resources_literal",eq(C.limits,oldConfig.limits)&&C.runner_budget_seconds===oldConfig.runner_budget_seconds&&C.runner_budget_seconds===750&&C.limits.cpu_seconds===600&&C.limits.wall_seconds===600&&C.limits.memory_bytes===8589934592&&C.limits.cpu_count===1);
  need("activation.provider_no_execution",eq(C.provider_restoration,{mode:"EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",accepted_modules:26,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
  need("activation.history_not_relabelled",C.prior_accounting.prior_consumed_seconds===null&&C.prior_accounting.all_research_seconds===null&&C.prior_accounting.selected_source===T.source_git_sha1&&C.prior_accounting.prior_selected_source_execution_known===false&&C.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&eq(C.resource_policy.native59_policy_not_relabelled,oldConfig.resource_policy.native59_policy_not_relabelled));
  const act=unit(runner,"validate_activation");
  need("activation.disabled_fails_first",act.indexOf('activation["enabled"] is True')<act.indexOf("os.environ"));
  need("activation.required_normal_route",act.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&act.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&act.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"]'));
  need("activation.actual_owner_lease_guards",act.includes('task["owner"] == actor["owner"]')&&act.includes('task["agentNumber"] == actor["agentNumber"]')&&act.includes('task["fence"] >= 1')&&act.includes('task["status"] == "active"')&&act.includes('task["resultEventId"] is None')&&act.includes('int(time.time() * 1000) < task["expiresAt"]'));
  need("activation.fresh_control_review_required",runner.includes('review.get("status") == "PASS_LATE333_CORE26_RECEIVER_CONTROL_REVIEW"')&&runner.includes('review.get("candidate_runner_sha256") == fingerprint(Path(__file__).resolve())["sha256"]')&&runner.includes('review.get("source_git_blob") == TARGETS[0]["source_git_sha1"]')&&runner.includes('review.get("provider_count") == 26 and review.get("failed") == 0'));
  need("activation.source_guard_before_native",runner.indexOf('source_review["schema"]')<runner.indexOf("run.execute()")&&runner.indexOf('TARGETS[0]["source_git_sha1"] not in ledger["consumed_source_ids"]')<runner.indexOf("run.execute()"));
  need("activation.only_new_token_name",runner.includes('"LATE333_ACTIONS_TOKEN"')&&!runner.includes('"A0_ACTIONS_TOKEN"'));
  const standard=JSON.parse(F["STANDARD_LIBRARY_PINS.json"]);
  need("runtime.exact_standard_inventory",standard.files.length===1471&&new Set(standard.files.map(x=>x.path)).size===1471&&H.pin(F["STANDARD_LIBRARY_PINS.json"]).sha256===C.standard_pins_sha256);
  need("runtime.official_source_checker_qualification",context.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&context.runtime.historical_checker_binary_equality_required===false&&context.runtime.actual_runtime_verified===false&&context.runtime.standard_files===1471);
  need("runtime.compiler_archive_pin",context.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&context.runtime.archive.bytes===343842845&&context.runtime.archive.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
  const testNames=Array.from(tests.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm),m=>m[1]);
  need("pure.nine_tests",eq(testNames,["test_exact26_is_accepted_without_execution","test_missing_pair_is_rejected","test_changed_source_pair_is_rejected","test_changed_object_pair_is_rejected","test_missing_original_authority_is_rejected","test_pending_ancestor_cannot_enter","test_exact_single_theorem_query","test_disabled_configuration_stops_before_environment_or_network","test_source_and_two_audits_remain_exact"]));
  need("pure.no_skips",!/\bunittest\.skip|\bskipTest\b|\bexpectedFailure\b/.test(tests));
  need("pure.one_query_negatives",tests.includes('receiver.parse_queries(b"",queries)')&&tests.includes('receiver.parse_queries(raw+raw,queries)')&&tests.includes('raw.replace(b"Quot.sound",b"sorryAx",1)'));
  need("pure.external_manifest_then_input_hashes",prepare.indexOf('hashlib.sha256(raw).hexdigest()==args.manifest_sha256')<prepare.indexOf("specification.loader.exec_module(receiver)")&&prepare.indexOf('need(pin(body)==row["pin"]')<prepare.indexOf("specification.loader.exec_module(receiver)"));
  need("pure.closed_validator_before_tests",prepare.indexOf("receiver.validate_closed_manifest(closure,plan)")<prepare.indexOf("subprocess.run("));
  need("pure.isolated_test_command",prepare.includes('[sys.executable,"-I",str(root/"test_receiver_context.py")]')&&prepare.includes("timeout=60,check=False")&&prepare.includes('need(len(result.stdout)<=1024*1024'));
  need("pure.environment_no_token_or_native_env",prepare.includes('for k in ("PATH","LANG","LC_ALL","HOME","TMPDIR","SYSTEMROOT")')&&!prepare.includes("ACTIONS_TOKEN")&&!prepare.includes("LEAN_PATH"));
  need("pure.disabled_configuration_required",prepare.includes('config["enabled"] is False and config["task"] is None')&&prepare.includes('config["current_control_review_pin"] is None'));
  need("pure.receipts_before_success_requirement",prepare.indexOf('write_new(output/"evidence/PREPARATION_TESTS.log"')<prepare.indexOf('need(result.returncode==0,')&&prepare.indexOf('write_new(output/"evidence/PREPARATION.json"')<prepare.indexOf('need(result.returncode==0,'));
  need("pure.stage_controls_after_test_success",prepare.indexOf('need(result.returncode==0,')<prepare.indexOf('bindings={"CONFIG.unactivated.json":"ACTIVATION.json"'));
  need("pure.preparation_bootstrap_separate",prepare.includes('"evidence/control/PREPARATION_BOOTSTRAP.json"')&&!prepare.includes('"evidence/control/BOOTSTRAP.json"'));
  need("pure.no_runner_entry",!prepare.includes("receiver.main(")&&!prepare.includes("receiver.Run(")&&!tests.includes("receiver.main(")&&!tests.includes("receiver.Run("));
  need("pure.tests_remain_not_run",M.tests.regressions===9&&M.tests.status==="NOT_RUN"&&M.tests.mandatory_before_native===true);
  const donor=JSON.parse(P.reference.a0_distinct_report.body),donorMap=JSON.parse(P.reference.a0_distinct_peer.body);
  need("prior.a0_distinct_report_binding",donor.status==="PASS_A0_CORE124_RECEIVER_CONTROL_REVIEW"&&donor.candidate_runner_sha256===H.pin(P.reference.a0_runner.body).sha256&&donor.failed===0&&donor.provider_count===124&&donorMap.files.find(x=>x.path==="REVIEW.json").git_blob===H.pin(P.reference.a0_distinct_report.body).git_blob);
  need("prior.donor_source_review_only",donor.Python==="NOT_RUN_9_TESTS_MANDATORY"&&donor.native==="NOT_RUN"&&donor.activation_authority==="NONE_SOURCE_REVIEW_ONLY");
  need("context.no_activation_or_execution",context.provider_execution_permitted===false&&context.canonical_pool_mutation===false&&Object.values(context.operations).every(x=>x===0)&&context.status==="COMPLETE_PROGRAMS_UNACTIVATED_PYTHON_NOT_RUN");
  need("context.full_target_selection",eq(context.selection,plan.targets)&&eq(context.gates,order)&&context.counts.providers===26&&context.counts.pending===0&&context.counts.nodes===27&&context.counts.project_edges===42);
  const failures=checks.filter(x=>!x.passed);
  return {schema:"p196-late333-core26-independent-control-checks-v1",status:failures.length?"FINDINGS":"PASS_SOURCE_CONTROL_METADATA_ONLY",passed:checks.length-failures.length,failed:failures.length,findings:failures,code_edit_count:editCount,manifest_files:20,provider_count:26,graph:{nodes:27,project_edges:edges,pending:0},stage_query_counts:[1,0,1,1],critical_unit_pins:units,Python:"NOT_RUN_9_TESTS_MANDATORY",native:0,object_archive_acquisition:0,provider_build:0,provider_replay:0,ref_workflow_actions:0,checks};
};
