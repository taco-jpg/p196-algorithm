(function independentlyReviewHeadsDiagnostic(T,H,G){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:ok===true,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),P=s=>G.textPin(s),J=r=>JSON.parse(T[r]);
 const h=J("handoff"),c=J("config"),a=J("API"),k=J("contract"),pub=T.publisher,wf=T.workflow,bp=T.baseline_publisher,bw=T.baseline_workflow;
 const inv=J("inverse"),packet=J("packet02"),fresh=J("fresh_metadata_evidence"),whole=J("whole_inputs02"),plan=whole.plan;
 const pinEq=(id,text,p)=>{const q=P(text);for(const key of ["git_blob","sha256","bytes"])ck(id+":"+key,q[key]===p[key]);};
 for(const r of h.complete_primary_inventory){const text=T[r.roles[0]];ck("primary_complete:"+r.git_blob,typeof text==="string"&&r.complete_UTF8_body_read===true&&r.opaque===false);if(typeof text==="string")pinEq("primary_identity:"+r.git_blob,text,r);}
 ck("primary_count72",h.complete_primary_inventory.length===72&&new Set(h.complete_primary_inventory.map(r=>r.git_blob)).size===72);
 ck("primary_bytes",h.complete_primary_inventory.reduce((n,r)=>n+r.bytes,0)===12704077&&h.complete_primary_UTF8_bytes===12704077);
 const expectedSource={publisher:"158bdec979d9b1ab51f16a558a3c90841c37f190",workflow:"3be071b99225807aa83ab08fdb34f26cc19b3b5b"};
 for(const name of ["publisher","workflow"]){ck("selected_exact_control:"+name,h.controls[name].git_blob===expectedSource[name]);pinEq("control:"+name,T[name],h.controls[name]);ck("API_control:"+name,same(a.current[name],h.controls[name]));ck("packet_control:"+name,same(packet.controls[name],h.controls[name]));}
 function positional(file,old,current,r){
  ck("inverse_start:"+file,same(P(old),r.baseline));let s=old;
  for(const [i,g]of r.groups.entries()){
   ck("stage_before:"+file+":"+i,same(P(s),g.before_file));ck("nonempty_group:"+file+":"+i,g.before.length>0&&g.after.length>0&&g.count===g.regions.length);
   let end=-1;
   for(const [j,x]of g.regions.entries()){ck("disjoint_source_span:"+file+":"+i+":"+j,x.before_start_utf16>=end&&x.before_end_utf16===x.before_start_utf16+g.before.length&&s.slice(x.before_start_utf16,x.before_end_utf16)===g.before);ck("recorded_destination_span:"+file+":"+i+":"+j,x.after_start_utf16===x.before_start_utf16+j*(g.after.length-g.before.length)&&x.after_end_utf16===x.after_start_utf16+g.after.length);end=x.before_end_utf16;}
   for(const x of g.regions.slice().reverse())s=s.slice(0,x.before_start_utf16)+g.after+s.slice(x.before_end_utf16);
   ck("stage_after:"+file+":"+i,same(P(s),g.after_file));
  }
  ck("full_forward:"+file,s===current&&same(P(s),r.current));
  for(const [i,g]of r.groups.slice().reverse().entries()){for(const [j,x]of g.regions.entries())ck("reverse_selected_span:"+file+":"+i+":"+j,s.slice(x.after_start_utf16,x.after_end_utf16)===g.after);for(const x of g.regions.slice().reverse())s=s.slice(0,x.after_start_utf16)+g.before+s.slice(x.after_end_utf16);ck("reverse_stage:"+file+":"+i,same(P(s),g.before_file));}
  ck("full_inverse:"+file,s===old);
 }
 positional("publisher",bp,pub,inv.files.publisher);positional("workflow",bw,wf,inv.files.workflow);
 ck("publisher_change_surface",same(inv.files.publisher.groups.map(x=>x.label),["description","collector_namespace","producer_run","producer_job","producer_head","exact_original_archive_metadata","output_prefix","producer_namespace","explicit_receipt_first_tuple"]));
 ck("workflow_change_surface",same(inv.files.workflow.groups.map(x=>x.label),["description","collector_namespace","current_control_path","publisher_exact_bytes","publisher_exact_SHA256"]));
 for(const [r,b,n]of [["config_inverse","baseline_config","config"],["API_inverse","baseline_API","API"],["packet02_inverse","historical_packet","packet02"]]){const x=J(r);ck("full_metadata_before:"+r,x.before===T[b]&&same(P(T[b]),x.baseline));ck("full_metadata_after:"+r,x.after===T[n]&&same(P(T[n]),x.current));}
 const names=Array.from(pub.matchAll(/^[ ]*def ([A-Za-z_][A-Za-z_0-9]*)\(/gm),m=>m[1]);
 ck("independent_function_inventory",same(names,["redirect_request","sha","git_blob","save","stop","request","upload_blob","download","main","flush","add"])&&same(names,a.definitions.map(x=>x.name)));
 ck("eleven_headers_ten_fixed_bodies",a.headers===11&&a.unchanged_non_main_definitions===10&&a.definitions.length===11);
 for(const d of a.definitions){for(const [side,text]of [["baseline",bp],["current",pub]]){const x=d[side];ck("API_full_declaration_span:"+side+":"+d.name,text.slice(x.start_utf16,x.end_utf16)===x.definition);ck("API_header_span:"+side+":"+d.name,text.slice(x.start_utf16,x.header_end_utf16)===x.header);ck("API_header_end:"+side+":"+d.name,x.header_end_utf16===x.start_utf16+x.header.length);ck("API_header_syntax:"+side+":"+d.name,new RegExp("^ *def "+d.name+"\\([^\\n]*\\):$").test(x.header));pinEq("API_definition:"+side+":"+d.name,x.definition,x.definition_pin);pinEq("API_header:"+side+":"+d.name,x.header,x.header_pin);}
  ck("exact_signature_preserved:"+d.name,d.baseline.header===d.current.header);
  ck("complete_body_change_scope:"+d.name,d.name==="main"?d.baseline.definition!==d.current.definition:d.baseline.definition===d.current.definition);
 }
 const cls=s=>s.slice(s.indexOf("class NoRedirect("),s.indexOf("\ndef sha("));
 ck("complete_redirect_class_unchanged",cls(pub)===cls(bp));
 for(const side of ["baseline","current"]){const x=a.archive_loop[side],s=side==="baseline"?bp:pub;ck("archive_region:"+side,s.slice(x.start_utf16,x.end_utf16)===x.complete&&x.complete===x.header+"\n"+x.body);pinEq("archive_complete:"+side,x.complete,x.complete_pin);pinEq("archive_body:"+side,x.body,x.body_pin);}
 ck("archive_full_body_unchanged4508",a.archive_loop.current.body===a.archive_loop.baseline.body&&P(a.archive_loop.current.body).bytes===4508);
 ck("baseline_complete_loop4545",P(a.archive_loop.baseline.complete).bytes===4545);
 ck("sole_tuple_change",a.archive_loop.current.header==="        for aid in (18096066192, 18096040093):"&&a.archive_loop.baseline.header==="        for aid in sorted(EXPECTED):");
 const terminal=J("terminal_intent"),guard=J("terminal_guard");
 const pe={id:52395630254,head_sha:"8ee4f9063be500ece63be368d48124c71ae52d98",head_branch:"research/e8-heads-after-seam625-intake01",path:".github/workflows/research-e8-heads-after-seam625-intake01.yml",run_attempt:1,status:"completed",conclusion:"failure"};
 for(const [key,v]of Object.entries(pe))ck("saved_terminal_run:"+key,terminal.terminal_run[key]===v);
 ck("saved_terminal_sole_failed_job",terminal.jobs.length===1&&terminal.jobs[0].id===162070968923&&terminal.jobs[0].run_id===pe.id&&terminal.jobs[0].status==="completed"&&terminal.jobs[0].conclusion==="failure");
 const pairs=[[18096066192,451,"d6d3e20a9e5d8e6eb6e357418adbb3028ad10a4c13da3d95824d4a8f6103cef1","original_upload_receipt"],[18096040093,195412,"f7ee83b365c408e83545582b3f4303fa7ab31612a511026ca04f81e2b6acb360","original_output"]];
 const block=pub.slice(pub.indexOf("EXPECTED = {"),pub.indexOf("PREFIX = "));
 const parsed=Array.from(block.matchAll(/(\d+): \((\d+), "([a-f0-9]{64})", "([^"]+)"\)/g),m=>[+m[1],+m[2],m[3],m[4]]);
 ck("only_exact_two_archives",same(parsed,pairs));
 ck("explicit_actual_acquisition_order",same(c.original_acquisition_order,pairs.map(x=>x[0]))&&same(h.selected_order,c.original_acquisition_order)&&same(guard.receipt_first,c.original_acquisition_order)&&same(a.archive_loop.actual_acquisition_order,c.original_acquisition_order));
 for(const [i,p]of pairs.entries()){const r=c.selected_archives[i],z=guard.fresh_artifacts.find(x=>x.id===p[0]);ck("selected_record:"+p[0],same([r.id,r.bytes,r.sha256,r.label],p));for(const [key,v]of Object.entries({id:r.id,size_in_bytes:r.bytes,digest:"sha256:"+r.sha256,name:r.name,expired:false}))ck("original_metadata:"+p[0]+":"+key,z?.[key]===v);ck("original_producer:"+p[0],z?.workflow_run.id===pe.id&&z.workflow_run.head_sha===pe.head_sha&&z.workflow_run.head_branch===pe.head_branch);ck("original_exclusive:"+p[0],r.state==="UNREQUESTED_ROOT_EXCLUSIVE");}
 ck("incomplete_excluded_everywhere",c.excluded_archives.length===1&&c.excluded_archives[0].id===18094908561&&c.excluded_archives[0].included_in_EXPECTED===false&&!pub.includes("18094908561")&&!wf.includes("18094908561"));
 ck("consumed_ownlog_metadata_only",guard.own_log_state==="CONSUMED_FOREVER"&&c.original_custody.ownlog_state==="CONSUMED_FOREVER_NO_REACQUISITION"&&same(c.original_custody.ownlog,guard.ownlog)&&same(c.original_custody.ownlog_API,guard.ownlog_api));
 ck("unknown_child_exit_and_cause",guard.child_exit===null&&c.terminal.child_exit===null&&guard.child_resource_failure_cause==="UNKNOWN"&&c.terminal.child_resource_failure_cause==="UNKNOWN");
 const ex=J("baseline_execution");
 ck("actually_executed_baseline",ex.candidate==="d3415d948f5f55c6100414e54fbcc782bbc5ebef"&&ex.run.id===52389691497&&ex.run.head_sha===ex.candidate&&ex.run.run_attempt===1&&ex.run.status==="completed"&&ex.run.conclusion==="success");
 ck("baseline_successful_job",ex.jobs.jobs.length===1&&ex.jobs.jobs[0].id===162050814305&&ex.jobs.jobs[0].conclusion==="success");
 for(const [r,key]of [["baseline_publisher","publisher"],["baseline_workflow","workflow"],["baseline_config","configuration"],["baseline_API","API"],["baseline_execution","execution"]])ck("baseline_full_binding:"+r,same(P(T[r]),h.executed_baseline[key]));
 const fixedGuards=[
 'assert os.environ["GITHUB_REPOSITORY"] == REPO','assert os.environ["GITHUB_REF_NAME"] == BRANCH','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"','if not __debug__: raise RuntimeError("Python optimization is forbidden")',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]','assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1','assert original["status"] == "completed" and original["conclusion"] == "failure"','assert jobs["jobs"][0]["conclusion"] == "failure"',
 'assert path in ("/git/blobs", "/git/trees")','assert method == "GET" and body is None','assert path.startswith(("/actions/", "/git/commits/"))',
 'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]','assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) <= size','assert len(data) == size and sha(data) == digest',
 'resource.setrlimit(resource.RLIMIT_CORE, (0, 0))','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','assert len(raw) == info.file_size',
 'assert path.startswith(PREFIX + "/") and path not in seen_paths','assert p.scheme == "https" and p.hostname and not p.username and not p.password','STATE["failed_api_request"]','STATE["exception_locations"] = trace','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'
 ];
 for(const s of fixedGuards)ck("unchanged_guard:"+s,pub.includes(s)&&bp.includes(s));
 ck("one_download_call_site",Array.from(pub.matchAll(/data = download\(aid\)/g)).length===1);
 ck("no_child_process_execution",!/subprocess|os\.system|Popen|runpy|importlib|lake env|lean --/.test(pub));
 ck("source_checks_before_API_token_use",pub.indexOf('save()\n    os.sched_setaffinity')<pub.indexOf('current = request('));
 const loop=a.archive_loop.current.body,rawFlush=loop.indexOf('            flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"');
 ck("raw_archive_commit_before_zip",rawFlush>=0&&rawFlush<loop.indexOf("with zipfile.ZipFile"));
 const directoryFlush=loop.indexOf('                flush()\n                STATE.setdefault("archive_directories", []).append(directory); save()');
 ck("directory_commit_before_size_guards",directoryFlush>=0&&directoryFlush<loop.indexOf("assert 0 < len(infos)"));
 ck("payload_read_after_safety_checks",loop.indexOf("raw = z.read(info)")>loop.indexOf("assert kind != stat.S_IFDIR"));
 const oq=J("ordering_qualification");
 ck("flush_qualification_bound",same(oq.publisher,h.controls.publisher)&&same(oq.API,h.API)&&same(oq.contract,h.contract)&&same(oq.configuration,h.configuration));
 ck("no_extra_end_of_first_member_flush",loop.slice(loop.lastIndexOf('STATE["artifacts"]')).indexOf("flush()")<0&&oq.statements.some(x=>x.includes("no unconditional extra flush"))&&pub.includes('EXACT_ARCHIVE_AND_MEMBERS_PREPARED";')===false);
 ck("final_flush_preserved",pub.slice(a.archive_loop.current.end_utf16).startsWith("        flush()\n"));
 ck("workflow_exact_publisher_size",wf.includes("assert p.stat().st_size == 16818")&&wf.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+P(pub).sha256+"'"));
 ck("workflow_fixed_immutable_actions",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("workflow_only_push",wf.includes("on:\n  push:\n")&&!/workflow_dispatch|schedule:/.test(wf));
 ck("workflow_sole_source_checkout",wf.includes("/"+c.control_directory+"/publish_original_artifacts.py")&&!wf.includes("IMMUTABLE_RECOVERY.json")&&wf.includes("persist-credentials: false"));
 ck("workflow_time_and_failure_receipt",wf.includes("timeout --signal=TERM --kill-after=30s 1260s")&&wf.includes("timeout-minutes: 22")&&wf.includes("timeout-minutes: 30")&&wf.includes("if: always()")&&wf.includes("if-no-files-found: error"));
 ck("workflow_end_gate",wf.includes("assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0")&&wf.includes("assert r['output_tree']==r['current_tree']"));
 const rc=a.producer_receipt_contract;
 ck("producer_receipt_complete_span",T.producer_workflow.slice(rc.start_utf16,rc.end_utf16)===rc.complete_block&&same(P(rc.complete_block),rc.block_pin));
 ck("producer_receipt_exact_retry_field",rc.complete_block.includes("original_heads_native_retried=False")&&!rc.complete_block.includes("original_seam_native_retried"));
 ck("producer_receipt_failure_and_success_statuses",rc.complete_block.includes("FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE")&&rc.complete_block.includes("ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS")&&rc.collector_checks_receipt_semantics===false);
 const hr=J("accepted_heads_root"),pa=J("producer_author"),pr=J("producer_root"),po=J("producer_outer");
 ck("accepted_Heads_same_source",same(c.source_and_input.accepted_source,hr.source)&&hr.source.git_blob==="abe7ef02df68ac3becf4b86f21830c40ab33d631");
 ck("accepted_Heads_same_object",c.source_and_input.accepted_object.git_blob===hr.object.git_blob&&c.source_and_input.accepted_object.sha256===hr.object.sha256&&c.source_and_input.accepted_object.bytes===hr.object.bytes);
 ck("accepted_Heads_same_three_types",same(c.source_and_input.exact_public_types,hr.exact_public_types)&&hr.accepted_endpoints===3&&same(hr.exact_public_types,pa.selected_scope.exact_public_types));
 ck("same_Seam625_parent",same(c.source_and_input.accepted_parent,po.accepted_parent)&&c.source_and_input.accepted_parent.pairs===625&&hr.accepted_input_map.git_blob==="0e8597cce89d654c7aae0ac55851fa1d9c9786ad"&&hr.accepted_input_map.sha256===po.accepted_parent.modules_sha256);
 ck("required102_exact",same(c.source_and_input.required102,hr.required102)&&pa.selected_scope.accepted_prerequisites===102);
 ck("10d_b190_family_preserved",c.source_and_input.validator.git_blob==="10d04259e9d39a12044dc69171236eac33c12ceb"&&c.source_and_input.transport.git_blob==="b1903fadcb370d532e1161c92b711a51f8525fe0"&&po.result_intake.controller_sha256===c.source_and_input.validator.sha256&&po.helpers.result_content.sha256===c.source_and_input.transport.sha256);
 ck("df79_c458_ancestry_metadata",c.source_and_input.historical_helpers.prior.path.endsWith("_df79_history.py")&&c.source_and_input.historical_helpers.historical.path.endsWith("_c458_history.py"));
 ck("producer_controls_and_root",pr.candidate===pe.head_sha&&pa.candidate===pe.head_sha&&same(pa.controls,c.producer.controls)&&same(P(T.producer_wrapper),c.producer.controls.wrapper)&&same(P(T.producer_workflow),c.producer.controls.workflow));
 for(const key of ["actual_collector_run","actual_publication","actual_successor626","actual_required103"])ck("no_new_actual_claim:"+key,h[key]===null&&c[key]===null);
 ck("no_proof_credit",h.new_kernel_credit===0&&h.source_changes===0&&c.source_and_input.reproved_or_recompiled_or_replayed===false);
 ck("sixteen_consumption_obligations",k.obligations.length===16&&new Set(k.obligations.map(x=>x.id)).size===16);
 const currentCommit=fresh.records.find(x=>x.role==="candidate_commit").body,parentCommit=fresh.records.find(x=>x.role==="parent_commit").body;
 ck("fresh_subject_commit",currentCommit.sha===h.candidate&&currentCommit.tree.sha===h.tree&&currentCommit.parents.length===1&&currentCommit.parents[0].sha===h.sole_parent);
 ck("fresh_fixed_parent",parentCommit.sha===h.sole_parent&&parentCommit.tree.sha===h.fixed_parent.tree);
 const pick=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),byPath=Object.fromEntries(plan.nodes.map(n=>[n.path,n])),bySha={};
 ck("exact48additions8nodes",plan.files.length===48&&plan.nodes.length===8&&new Set(plan.files.map(x=>x.path)).size===48);
 for(const node of plan.nodes){
  const rec=fresh.records.find(x=>x.kind==="tree"&&x.sha===node.sha),actual=rec?.body;
  ck("fresh_complete_direct_node:"+node.path,!!actual&&actual.sha===node.sha&&actual.truncated===false&&Array.isArray(actual.tree));
  if(!actual)continue;bySha[node.sha]=actual;
  ck("fresh_canonical_hash:"+node.path,G.treeHash(actual.tree)===node.sha);
  ck("fresh_full_membership:"+node.path,actual.tree.length===node.entries.length&&new Set(actual.tree.map(e=>e.path)).size===actual.tree.length);
  const rebuilt=new Map((node.before?.entries||[]).map(e=>[e.path,pick(e)]));
  if(node.before){ck("original_parent_node_hash:"+node.path,G.treeHash(node.before.entries)===node.before.sha&&whole.parent_nodes[node.path].sha===node.before.sha);}
  for(const file of plan.files){const slash=file.path.lastIndexOf("/"),dir=file.path.slice(0,slash),base=file.path.slice(slash+1);if(dir===node.path){ck("new_leaf_not_overwrite:"+file.path,!rebuilt.has(base));rebuilt.set(base,{path:base,mode:"100644",type:"blob",sha:file.pin.git_blob});}}
  for(const child of plan.nodes){if(child.path===node.path)continue;const slash=child.path.lastIndexOf("/"),dir=slash<0?"":child.path.slice(0,slash),base=slash<0?child.path:child.path.slice(slash+1);if(dir===node.path)rebuilt.set(base,{path:base,mode:"040000",type:"tree",sha:child.sha});}
  ck("independently_rebuilt_node_hash:"+node.path,G.treeHash([...rebuilt.values()])===node.sha);
  for(const e of actual.tree){const expect=rebuilt.get(e.path);ck("complete_actual_entry:"+node.path+"/"+e.path,!!expect&&same(pick(e),expect));}
  for(const file of plan.files){if(file.path.slice(0,file.path.lastIndexOf("/"))===node.path){const e=actual.tree.find(x=>x.path===file.path.split("/").pop());ck("actual_new_blob_bytes:"+file.path,e?.size===file.pin.bytes);}}
 }
 function resolve(path){let sha=h.tree,entry;for(const [i,part]of path.split("/").entries()){entry=bySha[sha]?.tree.find(x=>x.path===part);if(!entry)return null;if(i<path.split("/").length-1){if(entry.type!=="tree")return null;sha=entry.sha;}}return entry;}
 for(const file of plan.files){const e=resolve(file.path);ck("full_candidate_leaf:"+file.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===file.pin.git_blob&&e.size===file.pin.bytes);const row=h.complete_primary_inventory.find(r=>r.git_blob===file.pin.git_blob);ck("candidate_leaf_full_custody:"+file.path,!!row&&row.candidate_paths.includes(file.path));}
 ck("no_reports_mutation",!plan.files.some(f=>f.path.startsWith("reports/"))&&!plan.nodes.some(n=>n.path.startsWith("reports/")));
 ck("two_runtime_leaves",whole.runtime.paths.length===2&&whole.runtime.no_input_proof_or_native_source_checkout===true);
 for(const r of whole.runtime.paths){const e=resolve(r.path);ck("runtime_complete_path:"+r.path,!!e&&e.sha===r.git_blob&&e.size===r.bytes&&e.mode===r.mode&&r.opaque===false&&r.inherited===false);}
 ck("workflow_and_publisher_runtime_only",same(whole.runtime.paths.map(r=>r.git_blob).sort(),[h.controls.publisher.git_blob,h.controls.workflow.git_blob].sort()));
 const reps=J("actual_metadata02").records;
 ck("seven_Contents_one_alias",reps.length===8&&reps.filter(r=>r.kind==="contents").length===7&&reps.filter(r=>r.kind==="commit_tree_alias").length===1);
 for(const rec of reps){const actual=bySha[rec.expected.sha];if(rec.kind==="contents"){ck("complete_Contents_count:"+rec.path,Array.isArray(rec.body)&&rec.body.length<1000&&rec.body.length===actual.tree.length);ck("complete_Contents_ref:"+rec.path,rec.url.endsWith("?ref="+h.candidate));const entries=[];for(const x of rec.body){const e=actual.tree.find(y=>y.path===x.name);ck("Contents_identity:"+x.path,!!e&&x.path===rec.path+"/"+x.name&&x.sha===e.sha&&x.type===(e.type==="tree"?"dir":"file")&&(e.type!=="blob"||x.size===e.size));if(e)entries.push({...pick(e),sha:x.sha});}ck("Contents_whole_hash:"+rec.path,G.treeHash(entries)===rec.expected.sha);}else ck("historical_commit_alias_resolved_by_fresh_root",rec.body.sha===h.candidate&&rec.url.endsWith("/git/trees/"+h.candidate)&&rec.body.truncated===false&&G.treeHash(rec.body.tree)===h.tree&&same(rec.body.tree.map(pick),actual.tree.map(pick)));}
 const recovery=J("reset_recovery"),oldPlan=J("historical_tree_plan"),oldPacket=J("historical_packet");
 ck("unknown_historical_not_selected",recovery.historical_predicted_root==="97f38232f575d2f148472092a236d98b2b28f3e2"&&recovery.interrupted_sequence.actual_dispatched_prefix==="UNKNOWN"&&recovery.interrupted_sequence.candidate_commit==="UNKNOWN"&&recovery.status==="HISTORICAL_TREE_AND_COMMIT_OUTCOMES_UNKNOWN_UNSELECTED_NO_RECREATION");
 ck("no_old_uncertain_tree_recreation",plan.nodes.every(n=>!oldPlan.nodes.some(o=>o.sha===n.sha)));
 ck("unchanged_selected_executables_after_reset",same(oldPacket.controls,packet.controls)&&same(packet.controls,h.controls)&&packet.production_controls_changed===false);
 const aliases=plan.files.filter(x=>x.role==="reset_recovery");
 ck("three_exact_recovery_aliases",aliases.length===3&&same(aliases.map(x=>x.path),recovery.recovery_selection.distinct_plain_JSON_receipt_paths)&&aliases.every(x=>x.pin.git_blob===P(T.reset_recovery).git_blob&&x.path.endsWith(".json")));
 ck("recovery_alias_not_extra_workflow",plan.files.filter(x=>x.path.startsWith(".github/workflows/")&&x.path.endsWith(".yml")).length===1);
 for(let i=0;i<8;i++){const op=J("recovery_node_"+i),created=H.unwrap(op.create_response);ck("current_create_observed:"+i,created.sha===plan.nodes[i].sha&&op.expected===created.sha&&op.no_recreation===true);}
 const mf=J("author_manifest"),cu=J("author_custody"),rb=J("author_readbacks");
 ck("full_author_manifest_matches",same(mf.rows,h.complete_primary_inventory)&&mf.payload_count===72&&mf.complete_UTF8_bytes===12704077);
 ck("author_readback_count_and_scope",rb.payload_count===72&&rb.complete_UTF8_bytes===12704077&&rb.identity_checks===216&&rb.all_pass===true);
 ck("full_author_custody_candidate",cu.candidate===h.candidate&&cu.tree===h.tree&&cu.sole_parent===h.sole_parent&&same(cu.manifest,P(T.author_manifest))&&same(cu.full_readbacks,P(T.author_readbacks)));
 ck("manifest_packet_and_report",same(mf.packet,P(T.packet02))&&same(mf.author_report,P(T.author_report)));
 ck("all_author_actions_zero",Object.values(h.actions).every(v=>v===0)&&h.no_detached_snapshot===true);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196.heads-intake01-first-diagnostic-collector.genuine-independent-checks.v1",status:failures.length?"FAIL":"PASS",candidate:h.candidate,tree:h.tree,passed:checks.length-failures.length,failed:failures.length,checks,execution_scope:"Independent pure JavaScript source/API/inverse/metadata/canonical/custody checks only. No collector/Python/proof execution."};
})