function verifyOldestGate(input) {
 const {built,baselineController,baselineWorkflow,scope,project,inventory,grafts,source,audit,sourceReview,sourceReviewText,sourceReviewPin,contract,files,pin}=input;
 const checks=[];function check(name,pass,evidence){const x={name,pass:!!pass};if(evidence!==undefined)x.evidence=evidence;checks.push(x);}
 function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function forward(s,patches){for(const p of patches){if(s.slice(p.start,p.start+p.before.length)!==p.before)throw Error("Forward site "+p.label);s=s.slice(0,p.start)+p.after+s.slice(p.start+p.before.length);}return s;}
 function inverse(s,patches){for(const p of [...patches].reverse()){if(s.slice(p.start,p.start+p.after.length)!==p.after)throw Error("Inverse site "+p.label);s=s.slice(0,p.start)+p.before+s.slice(p.start+p.after.length);}return s;}
 function blocks(s,re){const ms=[...s.matchAll(re)],o={};ms.forEach((m,i)=>o[m[1]]=s.slice(m.index,ms[i+1]?.index??s.length));return o;}
 const old=blocks(baselineController,/^(?:def|class) ([A-Za-z_]\w*)\b/gm),now=blocks(built.controller,/^(?:def|class) ([A-Za-z_]\w*)\b/gm),om=blocks(old.NativeGate,/^    def ([A-Za-z_]\w*)\b/gm),nm=blocks(now.NativeGate,/^    def ([A-Za-z_]\w*)\b/gm);
 check("full_controller_forward",forward(baselineController,built.controller_edits)===built.controller);
 check("full_controller_inverse",inverse(built.controller,built.controller_edits)===baselineController);
 check("full_workflow_forward",forward(baselineWorkflow,built.workflow_edits)===built.workflow);
 check("full_workflow_inverse",inverse(built.workflow,built.workflow_edits)===baselineWorkflow);
 check("exact_26_current_regions",Object.keys(now).length===26&&Object.keys(old).length===27&&!now.seven_reader_module);
 const changed=["load_scope","bind_control_review","preflight","prepare","NativeGate","collect"],same=Object.keys(old).filter(n=>!changed.includes(n)&&n!=="seven_reader_module");
 check("twenty_unchanged_regions",same.length===20);
 for(const n of same)check("unchanged_region_"+n,old[n]===now[n]);
 for(const n of ["sources","objects","require_integrity","direct_dependencies","stage"])check("unchanged_native_method_"+n,om[n]===nm[n]);
 check("only_two_native_methods_change",equal(Object.keys(nm),Object.keys(om))&&Object.keys(nm).length===7&&Object.keys(nm).filter(n=>om[n]!==nm[n]).sort().join(",")==="__init__,execute");
 check("whole_foundation_restorer_unchanged",now.restore_original_imports===old.restore_original_imports);
 check("whole_runtime_provider_loader_unchanged",now.provider_module===old.provider_module);
 check("same_strict_native_limits",old.native_limits===now.native_limits&&old.child_limits===now.child_limits);
 check("same_strict_flags",built.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("same_8gib_1200_seconds",built.controller.includes("CAP=8*1024**3")&&built.controller.includes("BUDGET=1200"));
 check("same_40_minute_workflow_cap",built.workflow.includes("timeout-minutes: 40"));
 check("same_single_cpu_workflow",built.workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 check("same_native_ulimits",built.workflow.includes("ulimit -v 8388608")&&built.workflow.includes("ulimit -s 65536")&&built.workflow.includes("ulimit -t 1200"));
 check("fixed_scope_one_two_three_one",scope.new_module_count===1&&scope.new_endpoint_count===2&&scope.new_native_stages===3&&scope.old_module_count===1&&scope.targets.length===1&&scope.targets[0].endpoints.length===2);
 check("same_selected_counts_in_load_scope",now.load_scope.includes('scope["new_module_count"]==1 and scope["new_endpoint_count"]==2')&&now.load_scope.includes('scope["old_module_count"]==1 and scope["new_native_stages"]==3'));
 check("same_selected_counts_in_control_reader",now.bind_control_review.includes('review["new_module_count"]==1 and review["new_endpoint_count"]==2')&&now.bind_control_review.includes('review["old_module_count"]==1 and review["new_native_stages"]==3'));
 check("same_selected_counts_in_project_guard",now.preflight.includes('project["old_module_count"]==1 and project["new_module_count"]==1')&&now.preflight.includes('project["new_endpoint_count"]==2 and project["new_native_stages"]==3'));
 check("exact_native_receipt_count",nm.execute.includes("len(self.receipts)==3 and len(self.accepted)==1"));
 check("two_complete_audited_endpoints",nm.execute.includes('"endpoint_count":2,"explicit_imported_types":2'));
 check("one_compile_replay_three_processes",nm.execute.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3'));
 check("one_old_source_object_pair",nm.execute.includes('"old_source_object_files_unchanged":2')&&now.prepare.includes('"source_object_files":2')&&nm.__init__.includes('self.bound["old_module_count"]==1 and len(self.bound["dependencies"])==1'));
 check("collect_one_imported_audit",now.collect.includes("for index in range(1,2):")&&!now.collect.includes("range(1,3)"));
 check("unfrozen_all_approval_fields_null",scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 check("zero_old_native_and_ledger",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 check("no_seven_copy_family_controller_symbols",!/SevenAncestor|FiniteSeparatedCopy|UnboundedCentralFamily|SEVEN_INTAKE|ADAPTER_SHA|seven_reader_module/.test(built.controller));
 check("no_seven_reader_invocation",!now.prepare.includes("adapter")&&!now.preflight.includes("seven_reader"));
 check("foundation_only_selected_old_order",equal(project.old_modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums"])&&project.old_module_count===1&&project.native_reexecution_of_old===0);
 check("target_foundation_only_import",equal(scope.targets[0].imports,["P196.Foundations.LychrelDigitSums"]));
 check("project_closed_dag",equal(project.project_order,project.old_modules.map(x=>x.module).concat(scope.targets.map(x=>x.module)))&&equal(project.project_edges[scope.targets[0].module],scope.targets[0].imports)&&project.unselected_dependencies.length===0);
 check("historical_prefix_not_restored",now.restore_original_imports.includes("for item in [old[FOUNDATION]]:")&&now.restore_original_imports.includes("return {FOUNDATION:old[FOUNDATION]}"));
 check("original_66_members_still_authenticated",now.restore_original_imports.includes('len(pins)==spec["original_pinned_members"]==66')&&now.restore_original_imports.includes('len(data)==pin["bytes"] and sha(data)==pin["sha256"]'));
 check("original_foundation_key_still_authenticated",now.restore_original_imports.includes('sha(b"leanprover/lean4:v4.19.0"+bodies[item["object_member"]]+trace)==item["original_accepted_key"]'));
 check("original_runtime_only_provider",now.prepare.includes('set(config["archives"])=={"runtime"}')&&now.prepare.includes("provider.restore_runtime(inputs,WORK)"));
 check("four_original_git_placements",grafts.grafts.length===4&&grafts.original_payload_downloads===0&&grafts.unchanged_selected_entries===true);
 check("one_scope_source_review",scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"&&scope.targets[0].original_source_review!==null);
 const t=scope.targets[0],r=sourceReview;
 for(const [role,text] of [["source",source],["audit",audit]]){
  const p=pin(text);
  check(role+"_exact_target_bytes",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]);
  check(role+"_exact_genuine_review_origin",r[role].commit===t[role+"_origin_commit"]&&r[role].path===t[role+"_origin_path"]&&r[role].bytes===p.bytes&&r[role].sha256===p.sha256&&r[role].git_blob_sha1===p.git_blob);
 }
 check("genuine_review_schema_status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("genuine_review_module_commit_endpoints",r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&equal(r.endpoints,t.endpoints));
 check("genuine_review_no_native_acceptance_or_blocker",r.native_acceptance===false&&r.checks_failed===0&&r.blockers.length===0&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 const rp=pin(sourceReviewText);
 check("genuine_review_copy_identity",rp.bytes===sourceReviewPin.bytes&&rp.sha256===sourceReviewPin.sha256&&rp.git_blob===sourceReviewPin.git_blob&&equal(t.original_source_review,sourceReviewPin));
 const pub={},exp={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[t.module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)).trim();
 const es=[...audit.matchAll(/^example\b/gm)];es.forEach((m,i)=>exp[t.endpoints[i]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)).trim());
 check("exact_two_complete_public_types",Object.keys(pub).length===2&&equal(Object.keys(pub),t.endpoints)&&equal(pub,exp)&&equal(pub,r.full_public_types)&&equal(exp,r.full_expanded_types));
 check("full_type_inventory_exact",equal(inventory.modules[0].full_public_types,pub)&&equal(inventory.modules[0].full_expanded_types,exp)&&inventory.new_module_count===1&&inventory.new_endpoint_count===2);
 check("source_audit_prints_exact",equal([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints)&&equal([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 check("source_audit_imports_exact",equal([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&equal([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
 check("source_namespace_exact",equal([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[t.module])&&equal([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[t.module]));
 check("source_audit_gate_copies_unedited",scope.target_sources_unchanged===true&&t.source_or_audit_edited===false);
 check("review_contract_schema_counts",contract.required_schema==="p196-r126-oldest-prefix-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===1&&contract.new_endpoint_count===2&&contract.old_module_count===1&&contract.new_native_stages===3);
 check("review_contract_six_roles",Object.keys(contract.roles).length===6);
 for(const [role,p] of Object.entries(contract.roles)){const body=files[p.path];const q=body===undefined?null:pin(body);check("exact_review_role_"+role,q&&q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob);}
 for(const [name,p] of Object.entries(built.input_pins)){const text=files[input.prefix+"/"+name];const q=pin(text);check("fixed_input_pin_"+name,q.bytes===p.bytes&&q.sha256===p.sha256);}
 check("all_control_files_exist",built.control_files.every(n=>Object.hasOwn(files,input.prefix+"/"+n)||grafts.grafts.some(x=>x.path===n)));
 check("all_executable_input_files_exist",built.executable_input_files.every(n=>Object.hasOwn(files,input.prefix+"/"+n)||grafts.grafts.some(x=>x.path===n)));
 check("workflow_exact_active_branch",built.workflow.includes("branches: ["+scope.activation_branch+"]"));
 check("workflow_read_only_permissions",built.workflow.includes("contents: read")&&built.workflow.includes("actions: read")&&!built.workflow.includes("write"));
 check("workflow_collects_on_failure",built.workflow.includes("if: always()")&&built.workflow.includes("prepare_oldest_prefix_gate.py collect"));
 check("no_active_workflow_in_prepared_paths",Object.keys(files).every(p=>p.startsWith(input.prefix+"/")));
 return {schema:"p196-r126-oldest-prefix-preparation-static-checks-v1",status:checks.every(x=>x.pass)?"STATIC_PASS_NATIVE_PENDING":"STATIC_CHECK_FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,old_builds:0,old_replays:0,original_artifact_requests:0,original_job_log_requests:0,original_binary_reads:0};
}
