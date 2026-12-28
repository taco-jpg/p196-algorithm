(function verifyHeadsDiagnosticCollector(T,H,G){
 const checks=[];function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pin=s=>G.textPin(s),json=r=>JSON.parse(T[r]);
 const C=json("config"),A=json("API"),K=json("contract"),I=json("inverse"),B=json("baseline_config"),P=T.publisher,W=T.workflow;
 for(const[r,p]of Object.entries(json("static_inputs").roles)){const s=T[r];ck("body_present:"+r,typeof s==="string");if(typeof s==="string"){const a=pin(s);ck("body_git:"+r,a.git_blob===p.git_blob);ck("body_sha256:"+r,a.sha256===p.sha256);ck("body_bytes:"+r,a.bytes===p.bytes);}}
 const expected={head:"8ee4f9063be500ece63be368d48124c71ae52d98",tree:"080cf721151a9dffbd95f6c9371dea43dbb54efb",run:52395630254,job:162070968923,attempt:1,branch:"research/e8-heads-after-seam625-intake01",workflow:".github/workflows/research-e8-heads-after-seam625-intake01.yml",conclusion:"failure"};
 for(const[k,v]of Object.entries(expected))ck("fixed_producer:"+k,C.producer[k]===v);
 ck("fixed_ROOT183",C.fixed_parent.commit==="59a009c7c324501b381587656f26ebdc8014f4e0"&&C.fixed_parent.tree==="5da57892342d6f2606de0168bb8fe7dc1597dc6b");
 const terminal=json("terminal_intent"),guard=json("terminal_guard"),actualRun=terminal.terminal_run,actualJobs=terminal.jobs;
 for(const[k,v]of Object.entries({id:expected.run,head_sha:expected.head,head_branch:expected.branch,path:expected.workflow,status:"completed",conclusion:"failure",run_attempt:1}))ck("terminal_run:"+k,actualRun[k]===v);
 ck("terminal_sole_job",Array.isArray(actualJobs)&&actualJobs.length===1&&actualJobs[0].id===expected.job&&actualJobs[0].run_id===expected.run&&actualJobs[0].status==="completed"&&actualJobs[0].conclusion==="failure");
 ck("terminal_intent_binding",same(C.terminal.complete_run_and_job,pin(T.terminal_intent))&&same(guard.intent,pin(T.terminal_intent)));
 ck("terminal_guard_binding",same(C.terminal.selection,pin(T.terminal_guard)));
 ck("unknown_actual_child_exit",C.terminal.child_exit===null&&guard.child_exit===null);
 ck("unknown_child_resource_cause",C.terminal.child_resource_failure_cause==="UNKNOWN"&&guard.child_resource_failure_cause==="UNKNOWN");
 ck("observed_intake_failure",guard.observed.reconstruction==="success"&&guard.observed.accepted625_restore==="success"&&guard.observed.intake==="failure"&&guard.observed.transport==="skipped"&&guard.observed.metadata_archive==="success"&&guard.observed.receipt_archive==="success");
 ck("observed_outer_error_only",guard.observed.literal_error==="ValueError: Metadata command failed: fixed-after622");
 const selected=[[18096066192,451,"d6d3e20a9e5d8e6eb6e357418adbb3028ad10a4c13da3d95824d4a8f6103cef1","original_upload_receipt"],[18096040093,195412,"f7ee83b365c408e83545582b3f4303fa7ab31612a511026ca04f81e2b6acb360","original_output"]];
 ck("exact_two_selected",C.selected_archives.length===2);
 const match=/EXPECTED = \{\n([\s\S]*?)\n\}\nPREFIX = /.exec(P);ck("EXPECTED_block",!!match);
 const actualExpected=match?Array.from(match[1].matchAll(/^\s+(\d+): \((\d+), "([a-f0-9]{64})", "([^"]+)"\),$/gm),m=>[Number(m[1]),Number(m[2]),m[3],m[4]]):[];
 ck("EXPECTED_exact",same(actualExpected,selected));
 for(let i=0;i<selected.length;i++){const[id,bytes,sha256,label]=selected[i],a=C.selected_archives[i],fresh=guard.fresh_artifacts.find(x=>x.id===id);ck("archive_config:"+id,same([a.id,a.bytes,a.sha256,a.label],selected[i]));ck("archive_terminal:"+id,fresh&&fresh.id===a.id&&fresh.size_in_bytes===a.bytes&&fresh.digest==="sha256:"+a.sha256&&fresh.name===a.name&&!fresh.expired);ck("archive_original_run:"+id,fresh.workflow_run.id===expected.run&&fresh.workflow_run.head_sha===expected.head&&fresh.workflow_run.head_branch===expected.branch);ck("archive_unrequested:"+id,a.state==="UNREQUESTED_ROOT_EXCLUSIVE");}
 ck("explicit_receipt_first",P.includes("        for aid in (18096066192, 18096040093):\n")&&!P.includes("for aid in sorted(EXPECTED):")&&same(C.original_acquisition_order,[18096066192,18096040093])&&same(guard.receipt_first,C.original_acquisition_order));
 ck("natural_order_disclosed",same(C.ordering.natural_numeric_sort,[18096040093,18096066192])&&C.ordering.receipt_first_explicit===true);
 ck("never_request_incomplete",C.excluded_archives.length===1&&C.excluded_archives[0].id===18094908561&&C.excluded_archives[0].bytes===5785724742&&C.excluded_archives[0].state==="NEVER_REQUEST_INCOMPLETE_CARRIER"&&!C.excluded_archives[0].included_in_EXPECTED&&!P.includes("18094908561")&&!W.includes("18094908561"));
 ck("consumed_log_custody",guard.own_log_state==="CONSUMED_FOREVER"&&C.original_custody.ownlog_state==="CONSUMED_FOREVER_NO_REACQUISITION"&&same(C.original_custody.ownlog,guard.ownlog)&&same(C.original_custody.ownlog_API,guard.ownlog_api));
 const ex=json("baseline_execution");ck("executed_baseline_identity",ex.candidate===C.executed_baseline.candidate&&ex.tree===C.executed_baseline.tree&&ex.run.id===C.executed_baseline.run&&ex.run.head_sha===C.executed_baseline.candidate&&ex.run.status==="completed"&&ex.run.conclusion==="success");
 ck("executed_baseline_sole_job",ex.jobs.jobs.length===1&&ex.jobs.jobs[0].id===C.executed_baseline.job&&ex.jobs.jobs[0].conclusion==="success");
 for(const[r,k]of [["baseline_publisher","publisher"],["baseline_workflow","workflow"],["baseline_config","configuration"],["baseline_API","API"],["baseline_execution","execution"]])ck("baseline_full_pin:"+k,same(C.executed_baseline[k],pin(T[r])));
 const ea=json("baseline_collector_author"),ep=json("baseline_peer");ck("baseline_full_author_and_peer_pins",same(C.executed_baseline.author,pin(T.baseline_collector_author))&&same(C.executed_baseline.genuine,pin(T.baseline_peer)));
 ck("baseline_peer_closed",ep.status==="FULL_CLOSED_PASS_UNCHANGED_READY_FOR_ROOT_FIRST_ACTIVATION");
 function apply(file,before,after,record){let s=before;ck("inverse_baseline:"+file,same(pin(s),record.baseline));for(const [j,g]of record.groups.entries()){ck("forward_stage_pin:"+file+":"+j,same(pin(s),g.before_file));ck("group_regions_count:"+file+":"+j,g.regions.length===g.count);for(const [n,r]of g.regions.entries())ck("forward_region:"+file+":"+j+":"+n,s.slice(r.before_start_utf16,r.before_end_utf16)===g.before&&r.after_start_utf16===r.before_start_utf16+n*(g.after.length-g.before.length));for(const r of g.regions.slice().reverse())s=s.slice(0,r.before_start_utf16)+g.after+s.slice(r.before_end_utf16);ck("forward_after_pin:"+file+":"+j,same(pin(s),g.after_file));}ck("complete_forward:"+file,s===after&&same(pin(s),record.current));for(const [j,g]of record.groups.slice().reverse().entries()){ck("reverse_stage_pin:"+file+":"+j,same(pin(s),g.after_file));for(const [n,r]of g.regions.entries())ck("reverse_region:"+file+":"+j+":"+n,s.slice(r.after_start_utf16,r.after_end_utf16)===g.after);for(const r of g.regions.slice().reverse())s=s.slice(0,r.after_start_utf16)+g.before+s.slice(r.after_end_utf16);ck("reverse_before_pin:"+file+":"+j,same(pin(s),g.before_file));}ck("complete_reverse:"+file,s===before);}
 apply("publisher",T.baseline_publisher,P,I.files.publisher);apply("workflow",T.baseline_workflow,W,I.files.workflow);
 ck("only_nine_publisher_groups",I.files.publisher.groups.length===9);
 ck("only_five_workflow_groups",I.files.workflow.groups.length===5);
 const labels=I.files.publisher.groups.map(g=>g.label);ck("publisher_changes_fixed_literals_and_tuple_only",same(labels,["description","collector_namespace","producer_run","producer_job","producer_head","exact_original_archive_metadata","output_prefix","producer_namespace","explicit_receipt_first_tuple"]));
 for(const[r,old,current]of [["config_inverse",T.baseline_config,T.config],["API_inverse",T.baseline_API,T.API]]){const inv=json(r);ck(r+":before_full",inv.before===old&&same(pin(old),inv.baseline));ck(r+":after_full",inv.after===current&&same(pin(current),inv.current));}
 const gd=json("generator_derivation");let gs=gd.before;for(const e of gd.edits){if(e.label==="scope_qualification")gs=gs.replaceAll(gd.global_schema_substitution.before,gd.global_schema_substitution.after);ck("generator_unique:"+e.label,gs.split(e.before).length===2);gs=gs.replace(e.before,e.after);}ck("generator_complete_forward",gs===T.generator&&gs===gd.after&&same(pin(gs),gd.current)&&same(pin(gd.before),gd.baseline));
 const gi=json("generator_inputs"),derived=eval(T.generator)({baselineConfig:T.baseline_config,baselinePublisher:T.baseline_publisher,baselineWorkflow:T.baseline_workflow},C,G);
 for(const r of gi.outputs)ck("exact_deriver_reproduction:"+r,(typeof derived[r]==="string"?derived[r]:JSON.stringify(derived[r],null,2)+"\n")===T[r]);
 const metadata=eval(T.metadata_generator)({baselinePublisher:T.baseline_publisher,baselineWorkflow:T.baseline_workflow,baselineAPI:T.baseline_API,publisher:P,workflow:W,producerWorkflow:T.producer_workflow},C,G);
 for(const r of ["API","contract","API_inverse"])ck("exact_metadata_reproduction:"+r,JSON.stringify(metadata[r],null,2)+"\n"===T[r]);
 ck("complete_11_definitions",A.definitions.length===11&&A.headers===11);
 ck("10_unchanged_non_main",A.definitions.filter(x=>x.complete_definition_unchanged).length===10&&A.unchanged_non_main_definitions===10);
 for(const d of A.definitions){for(const[version,s]of [["baseline",T.baseline_publisher],["current",P]]){const q=d[version];ck("definition_span:"+version+":"+d.name,s.slice(q.start_utf16,q.end_utf16)===q.definition);ck("header_span:"+version+":"+d.name,s.slice(q.start_utf16,q.header_end_utf16)===q.header);ck("definition_pin:"+version+":"+d.name,same(pin(q.definition),q.definition_pin));ck("header_pin:"+version+":"+d.name,same(pin(q.header),q.header_pin));}ck("header_same:"+d.name,d.baseline.header===d.current.header);ck("definition_change_scope:"+d.name,d.name==="main"?d.baseline.definition!==d.current.definition:d.baseline.definition===d.current.definition);}
 const a=A.archive_loop;for(const[v,s]of [["baseline",T.baseline_publisher],["current",P]]){const l=a[v];ck("archive_complete_span:"+v,s.slice(l.start_utf16,l.end_utf16)===l.complete);ck("archive_complete_pin:"+v,same(pin(l.complete),l.complete_pin));ck("archive_body_pin:"+v,same(pin(l.body),l.body_pin));}ck("full_archive_body_byte_exact",a.baseline.body===a.current.body&&a.complete_body_unchanged);
 const normalize=s=>s.replaceAll(C.branch,B.branch).replaceAll(C.producer.branch,B.producer.branch).replaceAll(C.workflow_path,B.workflow_path).replaceAll(C.producer.workflow,B.producer.workflow);
 const assertions=s=>s.split("\n").filter(l=>l.trimStart().startsWith("assert "));
 ck("all_assertion_lines_preserved",same(assertions(normalize(P)),assertions(T.baseline_publisher)));
 for(const t of ['assert original["status"] == "completed" and original["conclusion"] == "failure"','assert jobs["jobs"][0]["conclusion"] == "failure"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert len(data) == size and sha(data) == digest','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD'])ck("retained_guard:"+t,P.includes(t)&&T.baseline_publisher.includes(t));
 for(const t of ['resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','PART = 4 * 1024**2','assert 0 < len(infos) <= 10000'])ck("fixed_limit:"+t,P.includes(t)&&T.baseline_publisher.includes(t));
 ck("download_state_before_endpoint",P.indexOf('STATE["artifacts"].append(record); save()')<P.indexOf('url = request("/actions/artifacts/"'));
 ck("base_tree_before_download_loop",P.indexOf('STATE["base_tree"] = tree')<P.indexOf(C.ordering.selected_loop));
 ck("raw_archive_before_directory_guards",P.indexOf('"OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<P.indexOf('assert 0 < len(infos) <= 10000'));
 ck("directory_before_member_payloads",P.indexOf('"member_payloads_not_read_yet": True')<P.indexOf("raw = z.read(info)"));
 ck("request_whitelist_unchanged",P.includes('assert path in ("/git/blobs", "/git/trees")')&&P.includes('assert path.startswith(("/actions/", "/git/commits/"))'));
 ck("fixed_publisher_workflow_size",W.includes("assert p.stat().st_size == "+pin(P).bytes)&&W.match(/assert p.stat\(\).st_size == (\d+)/g).length===1);
 ck("fixed_publisher_workflow_digest",W.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+pin(P).sha256+"'"));
 ck("physical_workflow_filename",W.includes("      - "+C.workflow_path)&&P.includes('WORKFLOW = "'+C.workflow_path+'"'));
 ck("publisher_source_path",W.includes("p=pathlib.Path('"+C.control_directory+"/publish_original_artifacts.py')")&&W.includes("1260s python3 "+C.control_directory+"/publish_original_artifacts.py"));
 ck("workflow_only_push",W.includes("on:\n  push:\n")&&!W.includes("workflow_dispatch:")&&!W.includes("schedule:"));
 ck("workflow_branch_and_concurrency",W.includes("branches: ["+C.branch+"]")&&W.includes("refs/heads/"+C.branch)&&W.includes("cancel-in-progress: false"));
 ck("workflow_resource_preservation",W.includes("timeout-minutes: 30")&&W.includes("timeout-minutes: 22")&&W.includes("timeout --signal=TERM --kill-after=30s 1260s"));
 ck("workflow_final_no_proof_and_no_refs",W.includes("assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
 ck("diagnostic_observations_and_locations",P.includes('STATE["preflight"]')&&P.includes('STATE["exception_locations"] = trace')&&P.includes('"function": frame.tb_frame.f_code.co_name, "line": frame.tb_lineno'));
 const receipt=A.producer_receipt_contract;ck("complete_producer_receipt_span",T.producer_workflow.slice(receipt.start_utf16,receipt.end_utf16)===receipt.complete_block&&same(pin(receipt.complete_block),receipt.block_pin));
 for(const t of ["ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS","FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE","proof_actions=0","runtime_downloads=0","original_heads_native_retried=False","p196_status='UNDECIDED'"])ck("producer_receipt_contract:"+t,receipt.complete_block.includes(t));
 ck("no_claimed_receipt_semantic_admission",receipt.collector_checks_receipt_semantics===false&&C.source_and_input.collector_checks_original_proof_semantics===false);
 const pa=json("producer_author"),po=json("producer_outer"),pr=json("producer_root"),heads=json("accepted_heads_root");
 ck("producer_author_candidate",pa.candidate===expected.head&&pa.tree===expected.tree&&same(C.producer.author,pin(T.producer_author)));
 ck("producer_root_candidate",pr.candidate===expected.head&&same(C.producer.root_adoption,pin(T.producer_root)));
 ck("producer_controls_exact",same(pa.controls,C.producer.controls)&&same(C.producer.controls.wrapper,pin(T.producer_wrapper))&&same(C.producer.controls.outer,pin(T.producer_outer))&&same(C.producer.controls.workflow,pin(T.producer_workflow)));
 ck("accepted_source_and_object_exact",same(C.source_and_input.accepted_source,heads.source)&&C.source_and_input.accepted_object.git_blob===heads.object.git_blob&&C.source_and_input.accepted_object.sha256===heads.object.sha256&&C.source_and_input.accepted_object.bytes===heads.object.bytes);
 ck("accepted_Heads_three_endpoints",heads.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&heads.accepted_endpoints===3&&C.source_and_input.accepted_Heads_endpoints===3);
 ck("exact_public_types_reused",same(C.source_and_input.exact_public_types,pa.selected_scope.exact_public_types)&&C.source_and_input.exact_public_types.length===3);
 ck("accepted_Seam625_exact",same(C.source_and_input.accepted_parent,po.accepted_parent)&&po.accepted_parent.pairs===625);
 ck("exact102_source_scope",same(C.source_and_input.required102,heads.required102)&&pa.selected_scope.accepted_prerequisites===102);
 ck("exact10d_b190_family",C.source_and_input.validator.git_blob==="10d04259e9d39a12044dc69171236eac33c12ceb"&&C.source_and_input.transport.git_blob==="b1903fadcb370d532e1161c92b711a51f8525fe0"&&po.result_intake.controller_sha256===C.source_and_input.validator.sha256&&po.helpers.result_content.sha256===C.source_and_input.transport.sha256);
 ck("original_LOCAL_binding_metadata_only",same(C.source_and_input.original_native_source_binding,pa.original_source_binding)&&C.actions.LOCAL_reads===0);
 const n=json("preflight");for(const row of n.complete_parent_nodes)ck("canonical_parent_node:"+row.path,!row.truncated&&G.treeHash(row.tree)===row.sha);
 ck("parent_commit_binding",n.parent_commit.sha===C.fixed_parent.commit&&n.parent_commit.tree.sha===C.fixed_parent.tree);
 for(const row of n.checks){const node=n.complete_parent_nodes.find(z=>z.path===row.checked_parent);ck("fresh_namespace:"+row.role,node.sha===row.parent_tree&&!node.tree.some(e=>e.path===row.absent_child));}
 ck("all_four_physical_namespaces_absent",n.checks.length===4&&same(C.namespace_preflight,pin(T.preflight)));
 ck("branch_run_absence_truthfully_unqueried",n.branch_and_prior_runs==="NOT_QUERIED_AUTHOR_ROOT_PREFLIGHT_REQUIRED_BEFORE_FIRST_REF");
 ck("full16_obligations",K.obligations.length===16&&new Set(K.obligations.map(x=>x.id)).size===16);
 ck("contract_exact_controls",same(K.controls,A.current)&&same(A.current.publisher,pin(P))&&same(A.current.workflow,pin(W)));
 ck("contract_order_and_originals",same(K.selected_archives,C.selected_archives)&&same(K.excluded_archives,C.excluded_archives)&&same(K.original_acquisition_order,C.original_acquisition_order));
 ck("all_runtime_acceptance_slots_null",C.actual_collector_run===null&&C.actual_publication===null&&C.actual_successor626===null&&C.actual_required103===null&&K.actual_successor626===null&&K.actual_required103===null);
 ck("no_author_runtime_original_or_proof_actions",Object.values(C.actions).every(x=>x===0)&&C.new_kernel_credit===0&&C.source_changes===0&&C.source_and_input.reproved_or_recompiled_or_replayed===false&&C.no_detached_snapshot===true);
 const pass=checks.filter(x=>x.pass).length,fail=checks.length-pass;return{schema:"p196.heads-diagnostic-collector01-author-static-checks.v1",status:fail?"FAIL":"PASS",passes:pass,failures:fail,checks};
})