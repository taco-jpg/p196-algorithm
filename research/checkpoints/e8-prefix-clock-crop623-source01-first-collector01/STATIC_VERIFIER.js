function verifyPrefixClockCollectorStatic() {
 const H=eval(load("n2_HSource")),G=eval(load("n2_GSource")),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(id,pass,detail={})=>{checks.push({id,pass:!!pass,...detail});};
 const B=load("pcc_baseline_source").text,S=load("pcc_SourceText"),BW=load("pcc_baseline_workflow").text,W=load("pcc_WorkflowText"),P=load("pcc_Paths");
 function transform(input,groups,reverse){let out=input;const gs=reverse?[...groups].reverse():groups;for(const g of gs){const a=reverse?g.after:g.before,b=reverse?g.before:g.after;ck((reverse?"reverse:":"forward:")+g.id,out.split(a).length-1===g.count);out=out.split(a).join(b);}return out;}
 ck("whole_source_forward",transform(B,load("pcc_SourceGroups"),false)===S);
 ck("whole_source_reverse",transform(S,load("pcc_SourceGroups"),true)===B);
 ck("whole_workflow_forward",transform(BW,load("pcc_WorkflowGroups"),false)===W);
 ck("whole_workflow_reverse",transform(W,load("pcc_WorkflowGroups"),true)===BW);
 ck("source_pin",eq(G.textPin(S),Object.fromEntries(Object.entries(load("pcc_SourcePin")).filter(([k])=>k!=="label"))));
 ck("workflow_pin",eq(G.textPin(W),Object.fromEntries(Object.entries(load("pcc_WorkflowPin")).filter(([k])=>k!=="label"))));
 for(const f of load("pcc_FunctionAPI")){ck("complete_function:"+f.name,B.slice(f.before.start_utf16,f.before.end_utf16)===f.before.text&&S.slice(f.after.start_utf16,f.after.end_utf16)===f.after.text);ck("function_pin:"+f.name,eq(G.textPin(f.before.text),f.before.pin)&&eq(G.textPin(f.after.text),f.after.pin));if(f.name!=="main")ck("generic_unchanged:"+f.name,f.before.text===f.after.text);}
 for(const r of load("pcc_UnchangedRegions"))ck("complete_region:"+r.name,r.before.text===r.after.text&&B.slice(r.before.start_utf16,r.before.end_utf16)===r.before.text&&S.slice(r.after.start_utf16,r.after.end_utf16)===r.after.text);
 const T=load("pcc_terminal").value,R=T.run,J=T.jobs.jobs,art=T.artifacts.artifacts,C=load("pcc_Contract");
 ck("producer_run_head",R.id===52177884080&&R.head_sha===C.producer.head);
 ck("producer_attempt_success",R.run_attempt===1&&R.status==="completed"&&R.conclusion==="success");
 ck("producer_workflow_branch",R.head_branch==="research/e8-prefix-clock-crop623-source-prepare01"&&R.path===".github/workflows/research-e8-prefix-clock-crop623-source-prepare01.yml");
 ck("producer_exact_job",J.length===1&&J[0].id===161348171619&&J[0].conclusion==="success");
 ck("exact_two_artifacts",art.length===2&&eq(art.map(a=>a.id).sort((a,b)=>a-b),[18002914529,18004361506]));
 for(const a of C.selected_originals){const t=art.find(x=>x.id===a.id);ck("artifact:"+a.id,!!t&&t.name===a.name&&t.size_in_bytes===a.bytes&&t.digest==="sha256:"+a.sha256&&!t.expired&&t.workflow_run.id===R.id&&t.workflow_run.head_sha===R.head_sha);ck("archive_constant:"+a.id,S.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.role+'")'));}
 ck("receipt_first_order",eq(C.download_order,[18002914529,18004361506])&&S.includes("for aid in sorted(EXPECTED):"));
 ck("log_consumed_override",C.own_producer_log.status==="CONSUMED_FOREVER_NEVER_RETRY"&&C.own_producer_log.guard.git_blob==="6f5478dc954b21d89966af031a4dbe79d19e9040");
 ck("source_branch",S.includes('BRANCH = "'+P.branch+'"'));
 ck("source_workflow",S.includes('WORKFLOW = "'+P.workflow+'"'));
 ck("source_output_prefix",S.includes('PREFIX = "'+P.prefix+'"'));
 ck("source_runtime_ids",S.includes("ORIGINAL_RUN = 52177884080")&&S.includes("ORIGINAL_JOB = 161348171619")&&S.includes('ORIGINAL_HEAD = "8d179bdb1a6bafc63f926a0f25d8b027e798a494"'));
 const guards=[
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"','if not __debug__: raise RuntimeError("Python optimization is forbidden")','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert original["status"] == "completed" and original["conclusion"] == "success"','assert jobs["jobs"][0]["conclusion"] == "success"','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB','assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) == size and sha(data) == digest','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','if pending_bytes >= 1000000 or len(pending) >= 150: flush()','if origin.get("opaque_original_zip"): text = None','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','assert len(raw) == info.file_size','assert path in ("/git/blobs", "/git/trees")','assert not out.exists()'
 ];
 for(let i=0;i<guards.length;i++)ck("unchanged_guard:"+i,B.includes(guards[i])&&S.includes(guards[i]),{literal:guards[i]});
 const wfguards=["timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s","if-no-files-found: error","retention-days: 90","if: always()","test \"$PUBLISH_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']","sparse-checkout-cone-mode: false","fetch-depth: 1","persist-credentials: false"];
 for(let i=0;i<wfguards.length;i++)ck("workflow_guard:"+i,BW.includes(wfguards[i])&&W.includes(wfguards[i]),{literal:wfguards[i]});
 ck("workflow_publisher_hash",W.includes("assert p.stat().st_size == "+load("pcc_SourcePin").bytes)&&W.includes(load("pcc_SourcePin").sha256));
 ck("workflow_exact_checkout_leaf",W.includes("/"+P.source)&&W.includes("p=pathlib.Path('"+P.source+"')"));
 const bp=load("pcc_baseline_publication").value;
 ck("baseline_actually_succeeded",bp.publisher_commit===load("pcc_baseline_commit").sha&&bp.publisher_run===52176379094&&bp.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&bp.files.length===455);
 ck("baseline_no_proof",bp.proof_calls===0&&bp.intake_calls===0&&bp.source_helper_calls===0&&bp.commit_writes===0&&bp.ref_writes===0);
 const desc=load("pcc_target_descriptor").value,plan=load("pcc_proof_plan").value,target=desc.targets[0],source=load("pcc_target_source"),required=load("pcc_required_records").value,map=load("pcc_accepted_map").value;
 ck("one_target_one_endpoint",desc.targets.length===1&&desc.target_order.length===1&&target.endpoints.length===1&&desc.scope.target_count===1&&desc.scope.endpoint_count===1);
 ck("exact_target_module",target.module==="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion");
 ck("target_source_exact",target.git_blob===source.pin.git_blob&&target.sha256===source.pin.sha256&&target.bytes===source.pin.bytes);
 ck("target_template_exact",Object.keys(plan.modules).length===1&&eq(plan.target_order,[target.module])&&plan.modules[target.module].sha256===target.sha256&&plan.modules[target.module].bytes===target.bytes);
 ck("source_imports",eq((source.text.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),target.imports));
 ck("source_options",eq(source.text.match(/^set_option .+$/gm)||[],target.options));
 ck("one_print_endpoint",eq(source.text.match(/^#print axioms .+$/gm)||[],target.print_order.map(x=>"#print axioms "+x)));
 for(const t of target.intended_types){ck("exact_public_type:"+t.name,source.text.includes(t.source_header)&&eq(G.textPin(t.source_header),t.statement_pin));const a=load("pcc_target_API").value.public_endpoints.find(x=>x.name===t.endpoint);ck("current_API_type:"+t.name,!!a&&a.header===t.source_header);}
 ck("same_exact_Crop623",Object.keys(map).length===623&&eq(plan.native_input,load("pcc_preparer_packet").value.accepted_input.tuple));
 ck("accepted101_count",required.count===101&&Object.keys(required.records).length===101&&required.original_record_count===100&&required.accepted_crop_count===1);
 const names=Object.keys(required.records).sort();
 ck("dependency_names_equal",eq(names,[...target.required_project_dependency_names].sort())&&eq(names,[...plan.prefix_clock_crop623_staging.accepted_dependency_names].sort()));
 for(const n of names){ck("complete_accepted_record:"+n,eq(required.records[n],map[n]));for(const imp of required.records[n].imports||[]){if(imp.startsWith("P196."))ck("accepted_import_closed:"+n+"->"+imp,names.includes(imp));}}
 const reachable=new Set();function visit(n){if(reachable.has(n))return;if(!map[n])throw Error("Missing accepted prerequisite "+n);reachable.add(n);for(const i of map[n].imports||[])if(i.startsWith("P196."))visit(i);}
 for(const n of target.imports)visit(n);
 ck("exact_recursive_101_closure",eq([...reachable].sort(),names));
 ck("no_pending_provider",desc.scope.pending_external_source_dependencies.length===0&&target.pending_same_cohort.length===0&&!map[target.module]);
 ck("actual_freeze_unknown",Object.values(C.actual_source).every(x=>x===null)&&C.native_result===null);
 ck("collector_not_semantic_admission",C.source_semantic_validation_by_collector===false&&C.post_collection_root_semantic_admission_required===true);
 const failed=checks.filter(x=>!x.pass);return {schema:"e8-prefix-clock-crop623-first-source-collector-static-checks-v1",count:checks.length,pass_count:checks.length-failed.length,fail_count:failed.length,checks,failures:failed,compiler_invocations:0,source_helper_executions:0,original_acquisitions:0,ref_mutations:0};
}
