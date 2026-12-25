function reviewFixed23(input,H,enc){
 const checks=[],add=(name,ok)=>{checks.push({name,pass:Boolean(ok)});if(!ok)throw Error(name);};
 const hash=s=>H.sha256(enc(s)),{baseline,controller,deltas,baselineWorkflow,workflow,workflowDeltas,scope,rows,closure,intake,provider,addendum,oldReviews,unchanged}=input;
 let reconstructed=baseline;
 for(const d of deltas){add("controller_delta_occurrences_"+d.label,reconstructed.split(d.old_text).length-1===d.occurrences);reconstructed=reconstructed.split(d.old_text).join(d.new_text);}
 add("complete_controller_delta_exact",reconstructed===controller);
 let wf=baselineWorkflow;
 for(const d of workflowDeltas){add("workflow_delta_occurrences_"+d.label,wf.split(d.old_text).length-1===d.occurrences);wf=wf.split(d.old_text).join(d.new_text);}
 add("complete_workflow_delta_exact",wf===workflow);
 add("exact_original_controller",hash(baseline)==="7033b880b434b7c720c8d7602958e3cafac1917af5627b5707f35f6ac26a404a");
 add("exact_original_provider",hash(provider)==="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"&&enc(provider).length===21943);
 add("exact_original_closure",hash(closure)==="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"&&enc(closure).length===4268);
 add("two_source_targets",scope.targets.length===2&&scope.new_module_count===2);
 add("three_endpoints",scope.targets.flatMap(t=>t.endpoints).length===3&&scope.new_endpoint_count===3);
 add("exact_target_order",JSON.stringify(scope.targets.map(t=>t.module))===JSON.stringify(rows.map(r=>r.module)));
 add("unfrozen_and_no_activation_base",scope.status==="UNFROZEN"&&scope.activation_base===null);
 add("no_pending_119",scope.pending119_dependencies.length===0);
 for(const key of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])add("zero_"+key,scope[key]===0);
 add("canonical_verifier_uninvoked",scope.canonical_verifier_invoked===false);
 add("two_original_dependencies",scope.old_module_count===2&&JSON.parse(closure).project_module_count===2);
 add("original_intake_archive",intake.archive.git_blob==="1f70556031ef5f7113c9a85e8c8b6829f9af1c4f"&&intake.archive.original_pinned_members===66);
 add("native_stage_byte_identical",controller.slice(controller.indexOf("    def stage("),controller.indexOf("    def execute(self):"))===baseline.slice(baseline.indexOf("    def stage("),baseline.indexOf("    def execute(self):")));
 add("unchanged_function_proof_count",unchanged.functions.length===24&&unchanged.functions.every(x=>x.exact_byte_identity));
 add("whole_NativeGate_only_count_literals",unchanged.NativeGate.reversing_two_count_changes_recovers_exact_original_class===true);
 add("actual_compile_axiom_endpoint_check",controller.includes('assert set(compile_axioms)==set(target["endpoints"])'));
 add("same_object_replay_between_compile_and_audit",controller.includes('self.stage(index,"replay",target)\n            audited=self.stage(index,"audit",target)'));
 add("compile_imported_axiom_equality",controller.includes("assert audit_axioms==compile_axioms"));
 add("six_stage_two_target_assert",controller.includes("assert len(self.receipts)==6 and len(self.accepted)==2"));
 add("two_compile_two_replay_six_process_record",controller.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6'));
 add("both_audits_collected",controller.includes("for index in range(1,3):"));
 add("prepare_all_target_pairs",controller.includes('for index,target in enumerate(scope["targets"],1):\n            source=CONTEXT/module_path'));
 add("full_strict_flags",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 add("memory_cap_unchanged",controller.includes("CAP=8*1024**3")&&workflow.includes("ulimit -v 8388608"));
 add("aggregate_budget_unchanged",controller.includes("BUDGET=1200")&&workflow.includes("ulimit -t 1200")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 add("single_CPU_unchanged",controller.includes("assert len(os.sched_getaffinity(0))==1")&&workflow.includes('taskset -c "$R95_CPU"'));
 add("canonical_verifier_pin_retained",controller.includes('VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"'));
 add("root_addendum_exact_pin",hash(addendum.text)===scope.original_source_review.sha256&&enc(addendum.text).length===5477&&addendum.blob===scope.original_source_review.git_blob);
 const ad=JSON.parse(addendum.text);
 add("addendum_source_commit_and_status",ad.reviewed_commit===scope.source_commit&&ad.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("addendum_no_compile_semantic_weakening",ad.no_empty_compile_report_adapter===true&&ad.full_compile_axiom_reports_required===true);
 for(let i=0;i<rows.length;i++){
  const r=rows[i],t=scope.targets[i],ar=ad.targets[i],old=JSON.parse(oldReviews[i].text);
  add("target_"+i+"_revised_bytes",hash(r.source)===t.source_sha256&&enc(r.source).length===t.source_bytes&&r.revised.git_blob===t.source_git_blob);
  add("target_"+i+"_full_audit_bytes",hash(r.auditText)===t.audit_sha256&&enc(r.auditText).length===t.audit_bytes&&r.audit.git_blob===t.audit_git_blob);
  add("target_"+i+"_exact_print_insertion",r.source.replace(r.insertion.text,"")===r.originalSource&&r.source.endsWith(r.insertion.text+r.insertion.before_marker));
  const query=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
  add("target_"+i+"_compile_query_names",JSON.stringify(query(r.source))===JSON.stringify(t.endpoints));
  add("target_"+i+"_audit_query_names",JSON.stringify(query(r.auditText))===JSON.stringify(t.endpoints));
  add("target_"+i+"_full_type_count",(r.auditText.match(/^example\b/gm)||[]).length===t.endpoints.length);
  add("target_"+i+"_direct_import",JSON.stringify(r.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(t.imports));
  add("target_"+i+"_addendum_source_pin",ar.source.sha256===t.source_sha256&&ar.source.git_blob===t.source_git_blob&&ar.source.bytes===t.source_bytes&&ar.source.commit===scope.source_commit);
  add("target_"+i+"_addendum_audit_pin",ar.audit.sha256===t.audit_sha256&&ar.audit.git_blob===t.audit_git_blob&&ar.audit.bytes===t.audit_bytes&&ar.audit.unchanged===true);
  add("target_"+i+"_original_review_pin",hash(oldReviews[i].text)===scope.original_full_source_reviews[i].sha256&&oldReviews[i].blob===scope.original_full_source_reviews[i].git_blob);
  add("target_"+i+"_original_source_review_binding",old.source_commit===r.original.commit&&old.module===r.module&&old.source.sha256===r.original.sha256&&old.source.git_blob===r.original.git_blob);
  add("target_"+i+"_original_audit_review_binding",old.audit.sha256===t.audit_sha256&&old.audit.git_blob===t.audit_git_blob&&old.status==="SOURCE_API_PASS_NATIVE_PENDING"&&old.source_api_blockers.length===0);
 }
 add("no_unapproved_control_characters",!controller.includes("\b")&&!controller.includes("\0"));
 add("Python_preflight_reconstructs_exact_source",controller.includes('assert (ROOT/target["source_path"]).read_bytes()==expected'));
 add("Python_preflight_requires_all_source_queries",controller.includes('assert re.findall(r"(?m)^#print axioms (.+)$",body)==target["endpoints"]'));
 add("Python_preflight_requires_unchanged_audit",controller.includes('assert old_audit==(ROOT/target["audit_path"]).read_bytes()'));
 add("Python_preflight_requires_root_addendum_review",controller.includes('assert reviewed["no_empty_compile_report_adapter"] is True'));
 add("Python_preflight_guards_base",controller.includes('assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)'));
 return {status:"STATIC_CONTROL_DELTA_AND_PIN_CHECKS_PASS_NATIVE_PENDING",checks_passed:checks.length,checks,python_executed:false,native_invocations:0,qualification:"These are V8 exact source/delta/identity checks. No Python preflight, Lean compile, checker replay, or imported audit has run."};
}
