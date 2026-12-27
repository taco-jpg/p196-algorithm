function checkReceiver(files,H,R){
 const checks=[];const eq=(a,b)=>R.stable(a)===R.stable(b);const c=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence:evidence??null});
 const plan=JSON.parse(files["RECEIVE_PLAN.json"]),src=files["receive_originals.py"],val=files["validate_originals.py"];
 const baseline=R.blocks(files["baseline/receive_three.py"]),current=R.blocks(src);
 const bm=Object.fromEntries(baseline.list.map(x=>[x.name,x.body])),cm=Object.fromEntries(current.list.map(x=>[x.name,x.body]));
 const ids=[[51978201218,17924315699],[51965385590,17918488547],[52119975011,17979653518],[52137135594,17986867919]];
 c("prepared_status",plan.status==="PREPARED_NOT_AUTHORIZED_TO_RUN");
 for(const k of ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])c("unbound_"+k,plan[k]===null);
 c("exact_counts",plan.group_count===4&&plan.selected_module_count===7&&plan.selected_member_count===61);
 c("single_request_limits",plan.original_download_limit===4&&plan.per_original_download_limit===1&&plan.automatic_retry===false);
 c("no_execution_claim",plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true);
 c("workflow_pin",eq(H(files["workflow_candidate.yml.txt"]),plan.workflow_pin));
 for(const [name,pin] of Object.entries(plan.input_pins))c("input:"+name,eq(H(files[name]),pin));
 const cases=plan.cases.map(row=>{c("case_pin:"+row.case_id,eq(H(files[row.path]),row.pin));return JSON.parse(files[row.path]);});
 c("exact_original_order",eq(cases.map(x=>[x.original.run_id,x.original.artifact_id]),ids));
 c("module_order",eq(cases.flatMap(x=>x.providers.map(p=>p.module)),plan.module_order)&&new Set(plan.module_order).size===7);
 c("accepted174_separate",cases[3].purpose==="remaining-five-accepted174-provider"&&cases.slice(0,3).every(x=>x.purpose==="four-composition-missing-imports"));
 let endpoints=0,objects=0;
 for(const g of cases){
  const original=g.original,prefix="case:"+g.case_id+":",scope=g.original_scope;
  c(prefix+"schema",g.schema==="p196-original-group-receiving-case-v1");
  c(prefix+"archive_latch",g.archive_latch.owner==="Root95"&&g.archive_latch.state==="UNREQUESTED0"&&g.archive_latch.requests===0);
  c(prefix+"terminal_parser_closed",g.original_terminal_latch==="CLOSED_SPENT1"&&g.saved_parser_latch==="CLOSED_SPENT1");
  c(prefix+"raw_zip_caps",g.limits.max_zip_bytes===original.zip_bytes&&g.limits.max_zip_uncompressed_bytes===original.tar_bytes&&g.limits.max_tar_gzip_bytes===original.tar_bytes);
  c(prefix+"complete_original_pins",/^[a-f0-9]{40}$/.test(original.head)&&[original.zip_sha256,original.tar_sha256].every(x=>/^[a-f0-9]{64}$/.test(x)));
  c(prefix+"original_scope",eq(H(files["cases/"+g.case_id+"/ORIGINAL_SCOPE.json"]),g.original_scope_pin)&&eq(JSON.parse(files["cases/"+g.case_id+"/ORIGINAL_SCOPE.json"]),scope));
  c(prefix+"historical_context",Object.keys(g.expected_old_objects).length===g.original_old_module_count&&scope.old_module_count===g.original_old_module_count);
  c(prefix+"measured_object_cap",g.limits.max_object_bytes===Math.max(...g.providers.map(p=>p.object.bytes)));
  c(prefix+"exact_member_count",g.selected_member_count===3+7*g.providers.length);
  c(prefix+"full_partition",g.providers.every(p=>g.original_partition.accepted.includes(p.module)));
  const targets=scope.targets,accepted=Object.fromEntries(g.original_accepted_records.map(r=>[r.module,r]));
  let last=0;const paths=new Set(Object.values(g.shared_member_paths));
  for(const p of g.providers){
   const q=prefix+p.module+":",r=p.accepted_record,index=p.original_target_index;
   c(q+"ordinal",Number.isInteger(index)&&index>last&&targets[index-1].module===p.module);last=index;
   c(q+"record",eq(r,accepted[p.module])&&r.status==="STANDALONE_ACCEPTED_MODULE");
   c(q+"source_origin",r.source_commit===original.head&&r.original_source_packet_commit===g.original_source_packet_commit);
   c(q+"pins",r.source_bytes===p.source.bytes&&r.source_sha256===p.source.sha256&&eq(r.object,p.object));
   c(q+"authority",p.accepted_key===null&&r.trace===null&&r.canonical_replay_key===null&&r.canonical_verifier_invoked===false&&r.ledger_written===false);
   c(q+"no_old_replay",r.old_module_builds===0&&r.old_module_replays===0&&r.old_mathematical_credit===0);
   const short=p.module.split(".").pop()+".lean.txt",s=files["cases/"+g.case_id+"/sources/"+short],a=files["cases/"+g.case_id+"/audits/"+short];
   c(q+"source_body",eq(H(s),p.source));c(q+"audit_body",eq(H(a),p.audit));
   c(q+"imports",eq(s.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),p.imports));
   c(q+"dependency_projection",eq(Object.keys(p.direct_dependency_pins).sort(),p.imports.slice().sort()));
   c(q+"full_types",eq(r.endpoints,p.full_type.endpoints)&&r.explicit_imported_types===r.endpoints.length&&eq(Object.keys(p.full_type.full_public_types).sort(),r.endpoints.slice().sort()));
   c(q+"axioms",eq(Object.keys(r.observed_axioms).sort(),r.endpoints.slice().sort())&&Object.values(r.observed_axioms).every(v=>new Set(v).size===v.length&&v.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
   c(q+"context_checker",r.dependency_context_sha256===g.dependency_context_sha256&&r.checker.sha256===g.runtime.checker_sha256);
   const modulePath=p.module.replaceAll(".","/");
   c(q+"source_member",p.member_paths.source==="actual-target-files/"+modulePath+".lean");
   c(q+"object_member",p.member_paths.object==="actual-target-files/"+modulePath+".olean");
   c(q+"audit_member",p.member_paths.audit==="original-target-inputs/"+p.module+"/audit.lean.txt");
   c(q+"record_member",p.member_paths.accepted_record==="accepted-modules/"+p.module+".json");
   for(const [i,k] of ["compile","replay","audit"].entries()){
    const n=String(index).padStart(2,"0")+"-"+k;
    c(q+"stage_"+k,r.stage_receipts[i].name===n&&r.stage_receipts[i].status==="PASS"&&p.member_paths[k+"_receipt"]==="stages/"+n+".json");
   }
   for(const name of Object.values(p.member_paths)){c(q+"unique_member:"+name,!paths.has(name)&&!name.includes("..")&&!name.startsWith("/"));paths.add(name);}
   for(const st of p.saved_stage_records){
    c(q+"saved_stage_"+st.kind,st.module===p.module&&st.status==="PASS"&&st.returncode===0&&st.failure===null&&!st.warning_seen&&!st.timed_out&&!st.interrupted);
    c(q+"saved_context_"+st.kind,st.dependency_context_sha256===g.dependency_context_sha256);
    c(q+"saved_direct_"+st.kind,eq(st.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,p.direct_dependency_pins[dep].object]))));
   }
   endpoints+=r.endpoints.length;objects+=p.object.bytes;
  }
  c(prefix+"member_union",paths.size===g.selected_member_count);
  c(prefix+"unchanged_proof_limits",g.runtime.address_space_limit_bytes===8589934592&&g.runtime.max_native_wall_seconds===1200&&eq(g.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 }
 c("full9_old_endpoints",endpoints===9,endpoints);
 c("19_reused_receiver_blocks",["require","sha","pins","json_bytes","no_duplicates","parse","relative","write_new","record_state","bounded_read","NoRedirect","api_json","git_show","actual_head","copy_bounded","tree_lookup","publish_blob","publish_files","interrupted"].every(k=>bm[k]===cm[k]));
 c("only_permitted_api_posts",src.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&!/\["git",\s*"(push|fetch|update-ref)"/.test(src));
 c("exact_original_allowlist",src.includes("suffix in ORIGINAL_READS")&&src.includes("suffix in ORIGINAL_ZIPS"));
 c("one_download_call_site",(src.match(/with api\("actions\/artifacts\//g)||[]).length===1);
 c("latch_precedes_download",cm.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<cm.receive.indexOf('with api("actions/artifacts/'));
 c("persist_precedes_download",cm.receive.indexOf("record_state()")<cm.receive.indexOf('with api("actions/artifacts/'));
 c("publish_before_next_original",cm.main.indexOf("parent = publish_group(")>cm.main.indexOf("members, verified, work = receive("));
 c("terminal_endpoints_absent",!src.includes("/logs")&&!src.includes("workflow_dispatch")&&!src.includes("rerun"));
 c("strict_zip_safety",src.includes('"Special/encrypted ZIP member"')&&src.includes('"Duplicate ZIP name"')&&src.includes('"Single exact raw bundle member"'));
 c("strict_tar_safety",src.includes('"Only regular nonsparse tar members"')&&src.includes('"Duplicate tar member"')&&src.includes('"Tar member bounds"'));
 c("exact_object_length_before_read",src.includes('require(item.size == spec["exact_bytes"]')&&src.includes('cap = spec["max_bytes"]'));
 c("partial_bytes_retained",src.includes("saved.flush()")&&src.includes('"retained_zip"')&&src.includes('"retained_tar_gzip"'));
 c("known_published_groups_retained",cm.main.includes('group["status"] != "CLOSED_VERIFIED_PUBLISHED"'));
 c("complete_hashes",val.includes('record == provider["accepted_record"] == accepted[module]')&&val.includes('receipt["sha256"] == sha(raw)')&&val.includes('sha(context_raw) == case["dependency_context_sha256"]'));
 c("all_original_maps",val.includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&val.includes('stage["object_hashes_after"] == after'));
 c("two_current_controls",cm.review_gate.includes("len(reviewers) == 2")&&cm.review_gate.includes('report["reviewer"] != "Incoming / incoming_repair_gate"'));
 c("six_activation_fields",cm.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 c("unmodified_workflow_resources",files["workflow_candidate.yml.txt"].includes("ulimit -v 1048576")&&files["workflow_candidate.yml.txt"].includes("ulimit -t 180")&&files["workflow_candidate.yml.txt"].includes("600 python3")&&files["workflow_candidate.yml.txt"].includes("cancel-in-progress: false"));
 return {schema:"p196-four-bundle-seven-author-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,accepted_objects_bytes:objects,full_original_endpoint_count:endpoints,python_executions:0,native_processes:0,original_requests:0,object_payload_reads:0};
}
