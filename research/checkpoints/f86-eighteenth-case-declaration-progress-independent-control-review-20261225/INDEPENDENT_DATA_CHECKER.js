function verifyDiagnosticControls(I,H) {
"use strict";
const F=I.files, checks=[];
const A=(name,pass,detail)=>{const r={name,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);};
const eq=(a,b)=>H.canon(a)===H.canon(b);
const P=p=>{if(typeof F[p]!=="string")throw new Error("Missing complete input: "+p);return JSON.parse(F[p]);};
const digestCache=new Map();
const fp=s=>{if(!digestCache.has(s))digestCache.set(s,H.fingerprint(s));return digestCache.get(s);};
const same=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
const R=new Map(I.rows.map(r=>[r.path,r]));
A("actual_rows_unique",R.size===I.rows.length);
A("actual_packet_nontruncated",I.actual_packet_truncated===false);
A("actual_candidate_packet_tree",H.buildGitTree(I.rows,H).sha===I.candidate.packet_tree);
const fileBindings=Object.keys(F).filter(p=>!p.startsWith("$")).map(path=>{
 const row=R.get(path), f=fp(F[path]);
 return {path,pass:!!row&&same(f,row)};
});
A("all_complete_current_texts_match_actual_rows",fileBindings.every(r=>r.pass),{count:fileBindings.length,failed:fileBindings.filter(r=>!r.pass).map(r=>r.path)});
for (const [kind,path,deltaPath] of [
 ["controller","run_gate.py","DIAGNOSTIC_CONTROLLER_DELTA.json"],
 ["workflow","WORKFLOW.yml","DIAGNOSTIC_WORKFLOW_DELTA.json"]
]) {
 const D=P(deltaPath);let inverse=F[path];
 for(const g of D.groups.slice().reverse()){
  const n=inverse.split(g.after).length-1;
  A(kind+":inverse_occurrence:"+g.id,n===g.occurrences);
  A(kind+":after_span:"+g.id,same(fp(g.after),g.after_identity));
  if(n!==g.occurrences)throw new Error("Invalid inverse "+kind+":"+g.id);
  inverse=inverse.split(g.after).join(g.before);
 }
 const baseline=F["$baseline/"+path];
 A(kind+":whole_inverse",inverse===baseline);
 A(kind+":declared_before",same(fp(inverse),D.before));
 A(kind+":declared_after",same(fp(F[path]),D.after));
 let forward=inverse;
 for(const g of D.groups){
  const n=forward.split(g.before).length-1;
  A(kind+":forward_occurrence:"+g.id,n===g.occurrences);
  A(kind+":before_span:"+g.id,same(fp(g.before),g.before_identity));
  if(n!==g.occurrences)throw new Error("Invalid forward "+kind+":"+g.id);
  forward=forward.split(g.before).join(g.after);
 }
 A(kind+":whole_forward",forward===F[path]);
}
const C=F["run_gate.py"], W=F["WORKFLOW.yml"];
const scope={accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3};
const originalLimits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
const limits={memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864};
const resource=P("DIAGNOSTIC_RESOURCE_DELTA.json"), logging=P("DIAGNOSTIC_NATIVE_LOGGING_DELTA.json");
A("resource:historical_limits",eq(resource.historical_limits,originalLimits));
A("resource:current_limits",eq(resource.current_limits,limits));
A("resource:complete_wrapper_present",C.includes(resource.resource_wrapper));
A("resource:actual_cpu300",eq(resource.actual_child_RLIMIT_CPU_required,[300,300]));
A("resource:actual_regular_append_fd",resource.actual_child_regular_O_APPEND_stdout_required===true);
A("resource:parent_wall300",resource.parent_wait_timeout_required===300);
A("resource:all_stages_required",resource.all_three_stages_still_required===true);
A("resource:measurement_not_yet_executed",resource.resource_measurement_not_yet_executed===true);
A("logging:single_bound_delta",logging.groups.length===1&&logging.groups[0].id==="append_only_absent_stage_log");
const nativeStart=C.indexOf("        def stage("), nativeEnd=C.indexOf('        record["diagnostic_log_validation"]',nativeStart);
const native=C.slice(nativeStart,nativeEnd), prior=F["$baseline/run_gate.py"];
const priorStart=prior.indexOf("        def stage("), priorEnd=prior.indexOf('        need(len(record["targets"])',priorStart);
const oldNative=prior.slice(priorStart,priorEnd), logGroup=logging.groups[0];
A("native:exact4030",same(fp(native),logging.after)&&fp(native).bytes===4030);
A("native:exact3921_prior",same(fp(oldNative),logging.before)&&fp(oldNative).bytes===3921);
A("native:only_absence_and_ab",native.split(logGroup.after).length===2&&native.replace(logGroup.after,logGroup.before)===oldNative);
A("native:commands_stages_same_object_unchanged",logging.commands_unchanged===true&&logging.stage_count_unchanged===3&&logging.same_object_checks_unchanged===true);
A("native:fresh_no_symlink_log",native.includes('need(not log.exists() and not log.is_symlink(), "Refusing an existing diagnostic stage log")'));
A("native:append_open",native.includes('with log.open("ab") as stream:')&&!native.includes('log.open("wb")'));
A("native:child_fd_regular",resource.resource_wrapper.includes('stat.S_ISREG(os.fstat(1).st_mode)'));
A("native:child_fd_append",resource.resource_wrapper.includes('(fcntl.fcntl(1, fcntl.F_GETFL) & os.O_APPEND) != 0'));
A("native:actual_child_resource_record",resource.resource_wrapper.includes('need(os.write(1, payload) == len(payload)'));
A("native:actual_wall_wait",native.includes('proc.wait(timeout=WALL_SECONDS)')&&resource.resource_wrapper.includes('WALL_SECONDS = LIMITS["wall_seconds"]'));
A("native:timeout_process_group",native.includes('os.killpg(proc.pid, signal.SIGKILL)')&&native.includes('row["returncode"] = 124')&&native.includes('row["timeout"] = True'));

const DS=P("CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json"), DM=P("diagnostic_source/SOURCE_MANIFEST.json");
const SR=P("diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"), SB=P("diagnostic_source_review/INDEPENDENT_BINDINGS.json");
const RA=P("diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
const exactCandidate={commit:"9eb31e62412a27013a7d6c1e2bf929142ac632c5",root:"research/checkpoints/f86-eighteenth-case-declaration-progress-source-20261225",packet_tree:"058d3857cbd6d0603a8efe5d09f2eb134905daa8",whole_tree:"43474a8ef2666d77846306498e91f02d529cb9bb"};
A("source:exact_current_candidate",eq(DS.candidate,exactCandidate)&&eq(SR.candidate,exactCandidate)&&eq(SB.candidate,exactCandidate)&&eq(RA.candidate,exactCandidate));
A("source:exact_genuine_review",DS.review_commit==="f67eb39d839c802adcfcabcd2a38657a29848604"&&fp(F["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="179618a574fc77e284efabe172fb96ea1ddf11139d511769d7310f0e6e481879");
A("source:exact_root_authentication",DS.Root_authentication_commit==="edca0127d5e95c91422a3613a7c9477a35fa49ac"&&fp(F["diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]).sha256==="7d1fce1de574721b98295c1b28421b742a34a05819c705915fda0a9868c0610e");
A("source:root_auth_semantics",RA.status==="PASS_ROOT_AUTHENTICATION_OF_GENUINE_DIRECT_HANDLE_SOURCE_REVIEW"&&RA.review_commit===DS.review_commit&&eq(RA.source,SR.source)&&eq(RA.audit,SR.audit)&&RA.native_acceptance===null&&RA.control_approval===null);
A("source:PASS_UNCOMPILED",SR.schema===1&&SR.status==="PASS_UNCOMPILED"&&SR.compiled===false&&SR.native_acceptance===null&&SR.control_approval===null);
const source=F["diagnostic_source/"+SR.source.file], audit=F["diagnostic_source/"+SR.audit.file];
A("source:current_whole_source",same(fp(source),SR.source)&&SR.source.bytes===107372&&SR.source.sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7");
A("source:current_whole_audit",same(fp(audit),SR.audit)&&SR.audit.bytes===13914&&SR.audit.sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
const short=SR.endpoint.split(".").at(-1), st=source.split("theorem "+short)[1].split(" := by")[0], at=audit.split("\nexample")[1].split(" :=")[0];
A("source:whole_source_type_aliases",st===SR.complete_source_type&&st===SR.full_type);
A("source:whole_literal_audit_aliases",at===SR.complete_literal_audit_type&&at===SR.full_literal_type);
A("source:full17_14_five",eq([SR.original_binders,SR.original_premises,SR.original_conclusion_implications,SR.conclusion_implications],[17,14,5,5]));
A("source:telescope_string",typeof SR.public_telescope==="string"&&SR.public_telescope.startsWith("\n")&&st.startsWith(SR.public_telescope));
A("source:no_new_public_premise",eq(SR.additional_public_premises,[])&&eq(SR.new_public_premises,[])&&SR.whole_prior_conclusion_preserved===true);
A("source:instrumentation_only",SR.instrumentation_only===true&&SR.public_statement_unchanged===true&&SR.public_proof_changed===false&&SR.entire_public_suffix_unchanged===false);
A("source:all49_headers_bodies",eq(SR.declarations,{count:49,private_count:47,public_support_definitions:1,public_endpoint_theorems:1,all_headers_exact:true,all_proof_bodies_exact:true}));
A("source:source_review_not_control_approval",SR.controller_logging_guards_verified_here===false&&SR.diagnostic_output.actual_markers_observed===false&&SR.diagnostic_output.actual_hotspot===null);
const graftFindings=[];
for(const g of DS.grafts)for(const row of g.rows){
 const path=g.prefix+"/"+row.path, actual=R.get(path), body=F[path];
 graftFindings.push({path,pass:typeof body==="string"&&same(fp(body),row)&&!!actual&&same(row,actual)});
}
A("source:all63_current_source_review_graft_joins",graftFindings.length===63&&graftFindings.every(x=>x.pass),{count:graftFindings.length,failed:graftFindings.filter(x=>!x.pass).map(x=>x.path)});
A("source:graft_partition",eq(Object.fromEntries(DS.grafts.map(g=>[g.prefix,g.file_count])),{diagnostic_source:22,diagnostic_source_review:41}));
const SD=P("diagnostic_source/INSTRUMENTATION_DELTA.json");let bare=source;
for(const marker of SD.markers){if(bare.split(marker.text).length!==2)throw new Error("Source marker multiplicity");bare=bare.replace(marker.text,"");}
A("source:whole_marker_inverse",fp(bare).bytes===99899&&fp(bare).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7");
const markerLines=[...source.matchAll(/^  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]+)\\n"$/gm)].map(m=>m[1]+"\n");
A("source:exact50_marker_lines",markerLines.length===50&&new Set(markerLines).size===50&&eq(markerLines,DS.expected_compile_marker_lines));
A("source:logging_requirements_exact",eq(SR.logging_requirements,P("diagnostic_source/LOGGING_REQUIREMENTS.json")));
A("source:source_review_suite_reused",eq([SR.static_verification.check_count,SR.static_verification.failed,SR.static_verification.author_checks_reproduced,SR.static_verification.schema_checks],[174,0,59,14]));
const OC=P("CURRENT_ORIGINAL_INPUT_CONTRACT.json");
A("output:current_exact_resource_line",OC.diagnostic_success_log_contract.exact_resource_line===resource.exact_child_receipt_line);
A("output:current_exact_marker_lines",eq(OC.diagnostic_success_log_contract.compile_markers,markerLines));
A("output:empty_replay",OC.diagnostic_success_log_contract.replay_remainder==="");
A("output:raw_original_bytes_retained",OC.diagnostic_success_log_contract.raw_log_bytes_unchanged===true&&C.includes('"original_log_bytes_unchanged": True'));
A("output:success_requires_strict_logs",C.includes('record["diagnostic_log_validation"] = validate_diagnostic_stage_logs(packet, output, targets, helper)'));
A("output:strict_resource_prefix",C.includes('text.startswith(first_line) and text.count("P196_CASE59_NATIVE_LIMITS ") == 1'));
A("output:strict_marker_prefix",C.includes('need(payload.startswith(prefix), "Compile markers are incomplete, duplicated or reordered")'));
A("output:no_replay_payload",C.includes('need(payload == "", "Official replay emitted unexpected output")'));
A("output:anchored_whole_axiom_payload",C.includes('need(re.fullmatch(pattern, payload) is not None,')&&C.includes('helper.parse_axioms(payload, target)'));

const pins=P("gate_pins.json"), projection=P("DIAGNOSTIC_PIN_PROJECTION.json"), req=P("CONTROL_REVIEW_REQUIREMENTS.json");
const claim=P("ACTUAL_NATIVE_CLAIM.json"), roll=P("DIAGNOSTIC_FENCE2_ROLLOVER.json"), status=P("FINAL_STATUS.json");
const pending=P("INDEPENDENT_CONTROL_REVIEW.json"), bodyMap=P("DIAGNOSTIC_FILE_BINDINGS.json"), seal=P("DIAGNOSTIC_FINAL_MAP_SEAL.json");
A("authority:actual_task_snapshot",eq(claim.task,roll.current_claim)&&eq(claim.task,req.current_claim)&&eq(claim.task,status.task));
A("authority:root64_same_task_fence2",claim.task.taskId==="p196-r64-eighteenth-case-declaration-progress-native-59-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===2&&claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000);
A("authority:historical_fence1_retained",roll.historical_claim.fence===1&&roll.historical_code_commit==="a47eef220a034368d3611e1157b149f831325b07"&&roll.no_native_action_during_gap===true);
A("authority:strict_current_fence",pins.native_task_fence===2&&projection.native_task_fence===2&&C.includes("NATIVE_FENCE = 2\n")&&!C.includes("NATIVE_FENCE = 1\n")&&C.includes('claim["fence"] == NATIVE_FENCE')&&C.includes('pins["native_task_fence"] == NATIVE_FENCE'));
A("authority:issuance_snapshot_not_live_approval",req.claim_is_snapshot_root_live_check_required===true&&claim.private_session_included===false&&claim.authority.includes("Root must check live authority immediately before activation"));
A("disabled:complete59_1_1_3",pins.enabled===false&&status.enabled===false&&eq(pins.new_scope,scope)&&eq(req.approved_scope,scope)&&eq(status.scope,scope));
A("disabled:limits300",eq(pins.limits,limits)&&eq(req.limits,limits)&&eq(status.limits,limits));
A("disabled:placeholder_not_self_approval",pending.approved_scope===null&&pending.approved_limits===null&&pending.approved_immutable_input_sha256===null&&pending.approved_code_sha256===null&&pending.native_acceptance===null&&pending.compiled===false);
A("disabled:unknown_actuals_remain_null",["actual_head","actual_run","actual_object","native_acceptance","current_independent_controls"].every(k=>status[k]===null)&&status.native_executions===0&&status.original_requests===0&&status.ref_mutations===0);
A("disabled:owned_fresh_route",pins.proposed_branch==="research/f86-eighteenth-case-declaration-progress-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eighteenth-case-declaration-progress-native-20261225.yml");
A("disabled:current_required_status",req.required_status==="PASS_EIGHTEENTH_CASE_DECLARATION_PROGRESS59_SOURCE_CONTROL_REVIEW_INACTIVE");
A("maps:complete4684",I.rows.length===4684&&req.current_file_count===4684&&status.current_file_count===4684);
const pinNames=Object.keys(pins.files),wantNames=I.rows.filter(x=>x.path!=="gate_pins.json").map(x=>x.path);
A("maps:exact4683_pin_names",pinNames.length===4683&&eq(pinNames.slice().sort(),wantNames.slice().sort()));
A("maps:all_pins_equal_actual_identity_map",pinNames.every(p=>R.has(p)&&pins.files[p]===R.get(p).sha256));
A("maps:all4681_declared_rows",bodyMap.rows.length===4681&&new Set(bodyMap.rows.map(x=>x.path)).size===4681&&bodyMap.rows.every(x=>R.has(x.path)&&same(x,R.get(x.path))));
A("maps:exact_self_exclusions",eq(bodyMap.excluded_self_and_seal_and_pins,["DIAGNOSTIC_FILE_BINDINGS.json","DIAGNOSTIC_FINAL_MAP_SEAL.json","gate_pins.json"]));
const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
A("maps:exact4682_immutable",Object.keys(immutable).length===4682&&req.immutable_approval_count===4682&&eq(req.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"]));
A("maps:pin_projection_exact",eq(Object.fromEntries(Object.entries(pins).filter(([k])=>k!=="files")),projection));
A("maps:control_descriptor_two_keys",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===fp(F["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
A("maps:closure_descriptor_exact",eq(Object.keys(pins.closure).sort(),["expected_import_count","file","sha256"])&&pins.closure.expected_import_count===59);
A("maps:thirteen_code_hashes",req.code_files.length===13&&new Set(req.code_files).size===13&&eq(Object.keys(req.approved_code_sha256).sort(),req.code_files.slice().sort())&&req.code_files.every(p=>R.get(p)?.sha256===req.approved_code_sha256[p]&&pins.files[p]===req.approved_code_sha256[p]));
A("maps:current_controller_fence_hash",req.approved_code_sha256["run_gate.py"]==="9016af17cd06b52b8059572d8490770fcaf702bc86045803b97025534050f2cc");
A("maps:seal_body_bindings",same(fp(F["DIAGNOSTIC_FILE_BINDINGS.json"]),seal.file_bindings)&&same(fp(F["DIAGNOSTIC_PIN_PROJECTION.json"]),seal.pin_projection)&&same(fp(F["DIAGNOSTIC_DATA_CHECKS.json"]),seal.author_report));
A("maps:seven_seals_PASS",seal.status==="PASS_INACTIVE_DIAGNOSTIC_CASE59_FINAL_MAP_SEAL"&&seal.check_count===7&&seal.checks.length===7&&seal.checks.every(x=>x.pass===true));
const preservation=P("DIAGNOSTIC_BASELINE_PRESERVATION.json"), oldPins=P("history/scalar59_diagnostic_baseline/gate_pins.json"), oldReview=P("prior/scalar59_genuine_control_review/INDEPENDENT_CONTROL_REVIEW.json");
const oldRows=new Map(I.baseline_rows.map(r=>[r.path,r])), archived=new Map(preservation.overwritten_rows.map(x=>[x.original.path,x.archive_path]));
A("baseline:actual4478_tree",I.baseline_rows.length===4478&&H.buildGitTree(I.baseline_rows,H).sha==="15f5b87516275a2fc2dcd5207aaae55068f113b7");
A("baseline:exact4478_rows",preservation.all_baseline_rows.length===4478&&preservation.all_baseline_rows.every(r=>oldRows.has(r.path)&&same(r,oldRows.get(r.path))));
A("baseline:all4478_recoverable",preservation.all_baseline_rows.every(r=>{const current=R.get(archived.get(r.path)||r.path);return current&&same(r,current);}));
A("baseline:fourteen_overwrites_archived",archived.size===14&&preservation.unchanged_count===4464&&preservation.overwritten_count===14&&preservation.overwritten_rows.every(x=>same(x.original,oldRows.get(x.original.path))&&same(x.original,R.get(x.archive_path))));
A("baseline:genuine_prior_review",fp(F["prior/scalar59_genuine_control_review/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="b23f958a40176a4f9f8fa279e1628991234813d26736e58608f64004b8b0121e"&&oldReview.candidate.commit==="0d106300ef46d21ea0a2ca0413605beab671b2e2");
A("baseline:complete4476_prior_approvals",Object.keys(oldReview.approved_immutable_input_sha256).length===4476&&eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
A("baseline:prior_scope_and_limits",eq(oldReview.approved_scope,scope)&&eq(oldReview.approved_limits,originalLimits));
for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","accepted_imports.json","runtime_manifest.json"]){
 A("baseline:unchanged:"+p,F[p]===F["$baseline/"+p]&&pins.files[p]===oldPins.files[p]&&R.get(p).git_blob_sha1===oldRows.get(p).git_blob_sha1);
}
A("baseline:runtime_interface_unchanged",eq(pins.runtime,oldPins.runtime)&&eq(pins.closure,oldPins.closure));
const M=P("accepted_imports.json"), G=P("EXACT_SOURCE_CLOSURE.json"), nb=P("NATIVE_BOUNDARY.json");
A("scope:exact59_original_imports",M.imports.length===59&&M.records.length===0&&M.context_conflicts.length===0&&M.pending_producers.length===0);
A("scope:exact60_97_5",eq([G.accepted_inputs,G.new_modules,G.endpoints,G.native_stages,G.total_nodes,G.project_edges,G.standard_edges],[59,1,1,3,60,97,5])&&Object.keys(G.graph).length===60);
let projectEdges=0,stdEdges=0,missing=[];
for(const [mod,imports]of Object.entries(G.graph))for(const dep of imports){if(dep.startsWith("P196.")){projectEdges++;if(!Object.hasOwn(G.graph,dep))missing.push(dep);}else stdEdges++;}
A("scope:complete_graph_edges",projectEdges===97&&stdEdges===5&&missing.length===0);
const reached=new Set();function reach(n){if(reached.has(n))return;reached.add(n);for(const d of G.graph[n]||[])if(Object.hasOwn(G.graph,d))reach(d);}reach(SR.module);
A("scope:whole_cone_reachable",reached.size===60);
A("scope:only_new_target_import",eq(G.target_graph,{[SR.module]:["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"]}));
A("scope:restore_only59",nb.accepted_inputs_restore_only===59&&nb.accepted_proof_compilation===0&&nb.accepted_replay===0&&nb.canonical_key_updates===0&&nb.canonical_activation===false&&nb.process_cap===3);
A("scope:ordered_stages_same_object",eq(nb.ordered_stages,["compile","official_replay","imported_audit"])&&nb.same_compiled_object_for_replay_and_audit===true&&nb.strict_warnings===true);
A("scope:trace_and_key_absent",nb.trace_sha256===null&&nb.canonical_replay_key===null&&nb.actual_native_execution===null);
const CD=P("DIAGNOSTIC_CONFIG_DELTA.json");
A("config:exact12_operations",CD.operations.length===12&&CD.no_original_body_lost===true);
for(const op of CD.operations){
 const old=F[op.archive_path];
 if(op.path==="gate_pins.json"){const o=JSON.parse(old);delete o.files;A("config:exact_inverse:"+op.path,eq(JSON.parse(op.before),o)&&op.after===F["DIAGNOSTIC_PIN_PROJECTION.json"]);}
 else A("config:exact_inverse:"+op.path,op.before===old&&op.after===F[op.path]);
}
A("controller:33_inverse_groups",P("DIAGNOSTIC_CONTROLLER_DELTA.json").groups.length===33&&P("DIAGNOSTIC_CONTROLLER_DELTA.json").groups.at(-1).id==="actual_fence2_rollover");
A("workflow:10_inverse_groups",P("DIAGNOSTIC_WORKFLOW_DELTA.json").groups.length===10);
const PC=P("CURRENT_PROJECTION_CONTRACT.json"), oldPC=P("history/scalar59_diagnostic_baseline/CURRENT_PROJECTION_CONTRACT.json");
A("transport:unchanged_nine_paths",PC.expected_paths.length===9&&eq(PC.expected_paths,oldPC.expected_paths));
A("transport:unchanged_bounds",PC.raw_total_bound===16777216&&PC.compressed_total_bound===4194304&&PC.chunk_bytes===24576);
A("transport:source_audit_join",PC.source.bytes===107372&&PC.source.sha256===SR.source.sha256&&eq(PC.audit,oldPC.audit));
A("transport:sealed_archive_first",PC.projection_after_sealed_original_zip===true&&PC.original_archive_unmodified===true&&W.includes("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as archive:")&&W.indexOf("with zipfile.ZipFile(out,'w'")<W.indexOf("# Read-only byte projection"));
A("transport:source_projection_literal",W.includes("'bytes': 107372, 'sha256': '83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7'"));
A("transport:one_new_object_only",W.includes("if path.suffix=='.olean' and name not in allowed_objects:")&&W.includes("projected_partial_objects_are_not_accepted"));
A("transport:original_verifier_review_separate",OC.original_data_verifier.independent_code_review==="45114ee10b030d3634b135fb09320484c1f517fe"&&OC.original_data_verifier.verifier_or_decoder_execution_by_gate_author===0);
A("transport:no_future_actuals",["actual_run","actual_head","actual_object","actual_admission"].every(k=>OC.new_route[k]===null));
const failures=P("DIAGNOSTIC_FAILURE_HISTORY.json");
A("history:three_empty_timeouts",failures.attempts.length===3&&failures.attempts.every(x=>x.returncode===124&&x.timeout===true&&x.compile_log_bytes===0)&&failures.successful_new_objects===0);
A("history:no_hotspot_claim",failures.observed_declaration_hotspot===null&&status.performance_improvement_measured===false);
A("current_author:413_exact_records",I.author_report.check_count===413&&I.author_report.failed===0&&JSON.stringify(I.author_report,null,2)+"\n"===F["DIAGNOSTIC_DATA_CHECKS.json"]);
A("current_author:no_historical_suite",I.author_report.historical_source_or_control_suites_rerun===false&&status.historical_suites_rerun===false);
A("actual_git:sole_parent",I.raw_commit.sha===I.candidate.commit&&I.raw_commit.tree.sha===I.candidate.whole_tree&&I.raw_commit.parents.length===1&&I.raw_commit.parents[0].sha==="a47eef220a034368d3611e1157b149f831325b07");
A("actual_git:three_outside_comparisons",I.spine.length===3&&I.spine.every(x=>x.check.whole_hash&&x.check.outside_equal));
A("readback:author_complete",I.author_readback.raw.parents.length===1&&I.author_readback.raw.parents[0].sha===I.candidate.commit&&I.author_readback.rows.length===3&&I.author_readback.rows.every(x=>x.full_read===true));
const failed=checks.filter(x=>!x.pass);
return {schema:1,status:failed.length?"FAIL_CURRENT_DIAGNOSTIC_CONTROLS_DATA":"PASS_CURRENT_DIAGNOSTIC_CONTROLS_DATA",candidate:I.candidate,check_count:checks.length,failed:failed.length,checks,author_current_checks_reproduced:413,author_whole_report_byte_exact:true,historical_source_suites_rerun:false,historical_control_suites_rerun:false,controller_execution:0,helper_execution:0,AST_execution:0,Lean_execution:0,native_execution:0,original_provider_requests:0,refs_mutated:0};
}
