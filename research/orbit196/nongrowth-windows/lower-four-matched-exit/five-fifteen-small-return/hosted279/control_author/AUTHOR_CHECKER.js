const rows=[];const check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=load("n279:assignment"),P=load("n279:paths");
const U=new Function(load("python_literal_static_tools"))();
const baseR=load("n279:baseline:runner"),baseW=load("n279:baseline:workflow"),curR=load("n279:current:runner"),curW=load("n279:current:workflow");
for(const key of ["runner","workflow","template","installation","manifest","identities","executable_delta","metadata_delta"]){const b=load("n279:current:"+key);check("whole_current_identity:"+key,eq(H.fingerprint(b.text),b.pin)&&b.whole_read===true);}
check("executed_runner_exact",baseR.text===load("n279:baseline:executed_runner").text);
check("executed_workflow_exact",baseW.text===load("n279:baseline:executed_workflow").text);
check("executed_manifest_exact",load("n279:baseline:manifest").text===load("n279:baseline:executed_manifest").text);
const act=load("n279:baseline:activation_json"),oldPeer=load("n279:baseline:executed_peer");
check("actual_activation_runner",act.approved_runner_sha256===baseR.pin.sha256);
check("actual_activation_workflow",act.approved_workflow_sha256===baseW.pin.sha256);
check("actual_activation_manifest",eq(act.closed_manifest_pin,[load("n279:baseline:manifest").pin.bytes,load("n279:baseline:manifest").pin.sha256]));
check("actual_activation_genuine_peer",eq(act.current_control_review_pin,[oldPeer.pin.bytes,oldPeer.pin.sha256]));
check("actual_baseline_three_gates",JSON.parse(load("n279:input:baseline_admission").text).status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
check("actual_source_peer_alias",load("n279:input:source_peer").text===load("n279:baseline:source_peer_published").text);
check("actual_source_publication",load("n279:input:source").text===load("n279:baseline:published_source").text);
check("actual_audit_publication",load("n279:input:audit").text===load("n279:baseline:published_audit").text);
const exe=JSON.parse(load("n279:current:executable_delta").text);
for(const [kind,b,c] of [["runner",baseR,curR],["workflow",baseW,curW]]){
 let out=b.text;for(const g of exe[kind].groups){const count=out.split(g.before).length-1;check(kind+"_group_occurrences:"+g.id,count===g.occurrences);out=out.split(g.before).join(g.after);}
 check(kind+"_whole_forward",out===c.text);
 let inv=c.text;for(const g of [...exe[kind].groups].reverse()){if(inv.split(g.after).length-1!==g.occurrences)throw Error(kind+" inverse group "+g.id);inv=inv.split(g.after).join(g.before);}
 check(kind+"_whole_inverse",inv===b.text);
 let bm=b.text,cm=c.text;for(let i=0;i<exe[kind].groups.length;i++){const g=exe[kind].groups[i],mark="__APPROVED_SCOPE_GROUP_"+i+"__";bm=bm.split(g.before).join(mark);cm=cm.split(g.after).join(mark);}
 check(kind+"_all_other_bytes_exact",bm===cm);
}
check("six_eight_groups",exe.runner.groups.length===6&&exe.workflow.groups.length===8);
const rawTarget=curR.text.match(/^TARGETS = (.*)$/m)[1],targets=U.pythonLiteralToJSON(rawTarget),t=targets[0];
check("one_python_target",targets.length===1&&eq(t,load("n279:target")));
check("python_literal_roundtrip",U.pythonLiteral(targets)===rawTarget);
check("no_bare_JSON_identifiers",U.pythonNameTokens(curR.text).filter(x=>["true","false","null"].includes(x.token)).length===0);
check("token_scanner_positive_fixture",U.pythonNameTokens("x=true\ny=false\nz=null\nw='true' # false\n").filter(x=>["true","false","null"].includes(x.token)).length===3);
const s=load("n279:input:source"),a=load("n279:input:audit"),sp=load("n279:input:source_peer"),peer=JSON.parse(sp.text);
check("source_bytes_sha_git",eq(t.source_pin,[s.pin.bytes,s.pin.sha256])&&t.source_git_sha1===s.pin.git_blob_sha1);
check("audit_bytes_sha_git",eq(t.audit_pin,[a.pin.bytes,a.pin.sha256])&&t.audit_git_sha1===a.pin.git_blob_sha1);
check("target_source_peer_pin",t.source_review_blob===sp.pin.git_blob_sha1);
check("source_peer_whole_source",eq(peer.source,s.pin)&&eq(peer.full_literal_audit,a.pin));
check("source_peer_original22",peer.public_interface.original_inputs===22&&peer.public_interface.full_literal_inputs===22);
check("target_module_filename",t.module===A.module&&a.text.split("\n")[0]==="import "+A.module);
const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1]),commands=x=>[...x.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]);
check("exact_source_import_inventory",eq(t.source_imports,imports(s.text)));
check("exact_audit_import_inventory",eq(t.audit_imports,imports(a.text)));
check("exact_source_command_inventory",eq(t.source_commands,commands(s.text))&&t.source_commands.length===2);
check("exact_audit_command_inventory",eq(t.audit_commands,commands(a.text))&&t.audit_commands.length===2);
check("exact_source_namespace",s.text.includes("namespace "+A.namespace+"\n"));
check("exact_literal_namespace",a.text.includes("namespace "+A.audit_namespace+"\n"));
check("exact_qualified_source_queries",eq(t.source_queries,[["check",A.namespace+"."+A.theorem],["axioms",A.namespace+"."+A.theorem]]));
check("exact_qualified_literal_queries",eq(t.audit_queries,[["check",A.audit_namespace+"."+A.literal],["axioms",A.audit_namespace+"."+A.literal]]));
check("one_full_literal_declaration",t.literal_declarations===1&&[...a.text.matchAll(/^theorem /gm)].length===1);
check("original_full22_source_inventory",peer.public_interface.source_queries===2&&peer.public_interface.audit_queries===2);
const tm=JSON.parse(load("n279:current:template").text),mi=JSON.parse(load("n279:current:manifest").text),bi=JSON.parse(load("n279:baseline:manifest").text),ins=JSON.parse(load("n279:current:installation").text);
check("manifest_engine_schema",mi.schema==="p196-closed-accepted-object-carriers-v1"&&mi.complete===true);
check("all43_carrier_records_unchanged",eq(mi.objects,bi.objects)&&mi.objects.length===43);
check("all_accepted_import_edges_unchanged",eq(mi.accepted_imports,bi.accepted_imports));
check("all60_identity_bytes_unchanged",load("n279:current:identities").text===load("n279:baseline:identities").text);
check("selected_provider_assignment_unchanged",curR.text.match(/^SELECTED_PROVIDERS = .*$/m)[0]===baseR.text.match(/^SELECTED_PROVIDERS = .*$/m)[0]);
check("retained_exact_reachable_closure",eq(load("n279:closure_counts"),A.expected)&&load("n279:graph").topological_provider_order.length===43&&eq(load("n279:graph").runtime_leaves,["Std"]));
check("no_baseline274_or_new279_provider",!mi.objects.some(x=>[A.module,"OneEightLow111BaseOneFiveFourEndpointExclusionsCore"].includes(x.module)));
check("manifest_target_order",eq(mi.target_order,[A.module]));
check("physical_identity_binding",tm.physical_custody_sha256===load("n279:current:identities").pin.sha256&&mi.physical_custody_sha256===tm.physical_custody_sha256);
check("closed_manifest_binding",eq(tm.closed_manifest_pin,[load("n279:current:manifest").pin.bytes,load("n279:current:manifest").pin.sha256]));
check("standard_runtime_binding",tm.standard_pins_sha256===load("n279:baseline:standard").pin.sha256);
for(const name of ["LIMITS","RUNNER_BUDGET_NS","FINAL_RESERVE_NS","STANDARD_PINS","PHYSICAL_CUSTODY","PHYSICAL_CUSTODY_GIT","LEAN_SHA","CHECKER_REF","ALLOWED_AXIOMS"]){
 const rx=new RegExp("^"+name+" = [\\s\\S]*?(?=\\n[A-Z_]+ = |\\n\\n)","m");const x=baseR.text.match(rx),y=curR.text.match(rx);check("protected_constant:"+name,!!x&&!!y&&x[0]===y[0]);
}
check("workflow_permissions_retained",curW.text.includes("permissions: {}"));
check("workflow_main_only",curW.text.includes("branches:\n      - main"));
check("workflow_only_current_ACT_trigger",curW.text.includes("- "+A.root+"/ACTIVATION.json")&&!curW.text.includes("workflow_dispatch"));
check("workflow_runner_two_hashes",curW.text.split(curR.pin.sha256).length-1===2);
check("workflow_exact_self_path",curW.text.includes('workflow=fetch("'+A.workflow+'",100000)'));
check("workflow_peer_alias_fetch",curW.text.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
check("workflow_limits_retained",["timeout-minutes: 14","timeout-minutes: 13","LEAN_NUM_THREADS: '1'","compression-level: 0","retention-days: 90"].every(x=>curW.text.includes(x)));
check("runner_current_status_labels",curR.text.includes(A.required_activation_status)&&curR.text.includes(A.success_status));
check("template_disabled",tm.enabled===false&&tm.status==="DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED");
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_actual_actor","required_current_control_review","deduplication"])check("fresh_null:"+k,tm[k]===null);
check("operative_ledger_unset",tm.latest_root_accounting_observation.operative_ledger===false&&tm.latest_root_accounting_observation.exact_total_seconds===null&&tm.latest_root_accounting_observation.known_lower_bound_seconds===null);
check("permanent_unknown_accounting",tm.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&tm.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
check("runner_workflow_template_hashes",tm.approved_runner_sha256===curR.pin.sha256&&tm.approved_workflow_sha256===curW.pin.sha256);
check("template_source_authority_exact",eq(tm.current_source_authority.source,s.pin)&&eq(tm.current_source_authority.audit,a.pin)&&eq(tm.current_source_peer,sp.pin));
check("template_current_peer_alias",tm.operative_peer_alias===P.peer_alias&&ins.files.some(x=>x.path===P.source_peer_alias&&eq(x.pin,sp.pin)));
check("template_current_target_order",eq(tm.target_order,[A.module])&&tm.maximum_new_targets===1&&tm.scope_id===A.scope);
check("template_required_activation_status",tm.required_activation_status===A.required_activation_status);
check("source_inventory_metadata_current",tm.current_scope_qualification.source_module===A.module&&tm.current_scope_qualification.audit_namespace===A.audit_namespace);
check("actual_baseline_history_exact",eq(tm.current_executed_baseline,load("n279:current_baseline"))&&eq(mi.current_execution_baseline,load("n279:current_baseline")));
check("baseline_prior_failure_field_exact",eq(tm.current_executed_baseline.prior_failed_attempt,JSON.parse(load("n279:input:baseline_admission").text).prior_failed_attempt));
check("successful_whole_charge_reused_once",tm.current_executed_baseline.whole_runner_charge_seconds==="78.789030351"&&tm.current_executed_baseline.independent_native_intake_by_author===false);
check("installation_exact_nine_files",ins.files.length===9&&new Set(ins.files.map(x=>x.path)).size===9);
const wanted=[
[A.workflow,curW.pin],[A.root+"/HOSTED_RUNNER.py",curR.pin],[A.root+"/ACTIVATION.TEMPLATE.json",load("n279:current:template").pin],
[A.root+"/ACCEPTED_OBJECT_IDENTITIES_60.json",load("n279:current:identities").pin],[A.root+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json",load("n279:current:manifest").pin],
[A.root+"/STANDARD_LIBRARY_PINS.json",load("n279:baseline:standard").pin],[A.root+"/"+P.source_alias,s.pin],[A.root+"/"+P.audit_alias,a.pin],[P.source_peer_alias,sp.pin]];
for(const[path,pin]of wanted)check("installation_pin:"+path,eq(ins.files.find(x=>x.path===path)?.pin,pin));
check("installation_no_activation",!ins.files.some(x=>x.path.endsWith("/ACTIVATION.json"))&&ins.future_activation.pin===null&&ins.future_activation.included_in_preparation===false);
check("installation_current_peer_pending",ins.required_current_root_review.path===P.peer_alias&&ins.required_current_root_review.pin===null);
check("old_consumed_activation_preserved",ins.original_consumed_activation.preparation_must_not_modify===true&&eq(ins.original_consumed_activation.pin,load("n279:baseline:consumed_activation").pin));
const md=JSON.parse(load("n279:current:metadata_delta").text),replay=new Function("input","document","inverse",load("n274:current:metadata_replayer").text);
for(const d of md.documents){
 const b=load("n279:baseline:"+d.key),c=load("n279:current:"+d.key);
 check("metadata_pins:"+d.key,eq(d.before,b.pin)&&eq(d.after,c.pin));
 check("metadata_whole_forward:"+d.key,JSON.stringify(replay(JSON.parse(b.text),d,false),null,2)+"\n"===c.text);
 check("metadata_whole_inverse:"+d.key,JSON.stringify(replay(JSON.parse(c.text),d,true),null,2)+"\n"===b.text);
}
check("metadata_exact_count",md.documents.length===4&&md.operation_count===176&&md.order_groups===7);
check("identity_delta_empty",md.documents.find(x=>x.key==="identities").operations.length===0);
check("baseline_retained_genuine84_12",load("n279:baseline:peer_json").comparison_count===84&&load("n279:baseline:peer_json").assessment_count===12);
check("source_peer_retained160_8_16",peer.current_results.comparisons===160&&peer.current_results.independent_interval_bounds===8&&peer.current_results.assessments===16);
check("source279_whole_parent_and_same_finish",peer.public_interface.entire_parent_preserved===true&&peer.public_interface.same_original_finish===true&&peer.public_interface.new_public_premises===0);
check("no_extra_HeadTen_or_276_278_provider",!mi.objects.some(x=>["HeadTenTransientReflectedCarries","OneEightLow111FiveThreeTwelveForcedFifteenCore","OneEightLow111FiveThreeThreeUpperTwelveContinuationCore"].includes(x.module)));
return {schema:"p196-native279-current-author-comparisons-v1",author:{logical_agent:"/root/audit_existing",actor:951},rows,counts:{comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},failed:rows.filter(x=>!x.pass),source_review_repeated:0,prior_control_suites:0,native:0,provider:0,ref:0};