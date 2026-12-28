function VerifySeventhCollector(I,B,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(id,ok,detail){if(!ok)throw Error(id);checks.push({check:id,result:"PASS",...(detail===undefined?{}:{detail})});}
 function tx(k){const f=I.files[k],s=B[f.git_blob];ck("identity:"+k,typeof s==="string"&&eq(G.textPin(s),f),f);return s;}
 function js(k){return JSON.parse(tx(k));}
 const C=js("config"),old=js("baseline_config"),p=tx("publisher"),w=tx("workflow"),bp=tx("baseline_publisher"),bw=tx("baseline_workflow"),A=js("API"),BA=js("baseline_API"),D=js("inverse"),K=js("contract"),S=js("source_scope"),F=js("fresh_bindings"),BT=js("baseline_terminal"),PT=js("producer_terminal"),PH=js("producer_handoff"),PA=js("producer_adoption"),PP=js("producer_packet"),PD=js("producer_descriptor"),plan=js("producer_proof_plan"),R=js("required105"),M=js("input_map"),IR=js("input_root"),source=tx("source"),SA=js("source_API"),SR=js("source_genuine"),root=js("root160_state");
 const got=eval("("+tx("generator")+")")(C,old,bp,bw,G);
 ck("publisher_exact_derivative",got.publisher===p);ck("workflow_exact_derivative",got.workflow===w);ck("inverse_exact_derivative",eq(got.inverse,D));
 for(const [role,before,after,groups]of [["publisher",bp,p,D.publisher],["workflow",bw,w,D.workflow]]){
  let s=before;
  for(const g of groups){const positions=[];let at=0;while((at=s.indexOf(g.before,at))!==-1){positions.push(at);at+=g.before.length;}ck(role+"_literal_positions:"+g.name,eq(positions,g.before_positions_utf16)&&positions.length===g.count);let t="",cursor=0,out=[];for(const at of positions){t+=s.slice(cursor,at);out.push(t.length);t+=g.after;cursor=at+g.before.length;}t+=s.slice(cursor);ck(role+"_new_positions:"+g.name,eq(out,g.after_positions_utf16));s=t;}
  ck(role+"_complete_forward",s===after);
  for(const g of [...groups].reverse())for(const at of [...g.after_positions_utf16].reverse()){ck(role+"_reverse_region:"+g.name+":"+at,s.slice(at,at+g.after.length)===g.after);s=s.slice(0,at)+g.before+s.slice(at+g.after.length);}
  ck(role+"_complete_reverse",s===before);
 }
 ck("exact_9_12_5_14_groups_regions",D.publisher.length===9&&D.publisher_region_count===12&&D.workflow.length===5&&D.workflow_region_count===14);
 ck("unchanged_algorithm_and_limits",D.algorithm_changes===0&&D.archive_loop_body_changes===0&&D.limits_changes===0);
 ck("API_file_pins",eq(A.current_publisher,I.files.publisher)&&eq(A.current_workflow,I.files.workflow)&&eq(A.baseline_publisher,I.files.baseline_publisher)&&eq(A.baseline_workflow,I.files.baseline_workflow));
 ck("eleven_complete_callables",A.declarations.length===11&&[...p.matchAll(/^ *def /gm)].length===11);
 let whole=0;
 for(const d of A.declarations){
  for(const [side,s,f]of [["before",bp,d.before],["after",p,d.after]]){
   ck(side+"_body_slice:"+d.name,s.slice(f.body_start_utf16,f.body_end_utf16)===f.body);
   ck(side+"_body_pin:"+d.name,eq(G.textPin(f.body),f.pin));
   ck(side+"_header_slice:"+d.name,s.slice(f.header_start_utf16,f.header_end_utf16)===f.header);
   ck(side+"_header_pin:"+d.name,eq(G.textPin(f.header),f.header_pin));
   ck(side+"_header_containment:"+d.name,f.header_start_utf16>=f.body_start_utf16&&f.header_end_utf16<=f.body_end_utf16&&!f.header.endsWith("\n")&&/^\s*def [A-Za-z_]\w*\(.*\):$/.test(f.header));
  }
  ck("unchanged_header:"+d.name,d.before.header===d.after.header&&d.header_unchanged);
  const b=BA.declarations.find(x=>x.name===d.name).after;ck("baseline_exact_complete_span:"+d.name,b.body===d.before.body&&b.header===d.before.header&&b.body_start_utf16===d.before.body_start_utf16&&b.body_end_utf16===d.before.body_end_utf16);
  ck("body_change_flag:"+d.name,d.complete_body_unchanged===(d.before.body===d.after.body));
  if(d.name!=="main"){ck("unchanged_full_body:"+d.name,d.before.body===d.after.body);whole++;}
 }
 ck("ten_complete_unchanged_bodies",whole===10&&A.unchanged_complete_bodies===10);
 for(const side of ["baseline","current"]){const f=A.complete_archive_loop[side],s=side==="baseline"?bp:p;ck("archive_body_slice:"+side,s.slice(f.start_utf16,f.end_utf16)===f.text);ck("archive_body_hash:"+side,eq(G.textPin(f.text),f.pin));}
 ck("complete_archive_body_unchanged",A.complete_archive_loop.baseline.text===A.complete_archive_loop.current.text&&A.complete_archive_loop.equal);
 ck("redirect_class_unchanged",A.full_NoRedirect_class.before.text===A.full_NoRedirect_class.after.text);
 ck("receipt_first_descending_ID_tuple",eq(C.download_order,[18032320775,18030739550])&&p.includes("for aid in (18032320775, 18030739550):")&&!p.includes("sorted(EXPECTED)"));
 ck("two_selected_originals",C.originals.length===2&&eq(C.originals.map(a=>a.id),C.download_order));
 const expected="EXPECTED = {\n"+C.originals.map(a=>`    ${a.id}: (${a.bytes}, "${a.sha256}", "${a.label}"),`).join("\n")+"\n}";
 ck("exact_EXPECTED_dictionary",p.includes(expected));
 for(const a of C.originals){const t=PT.artifacts.artifacts.find(x=>x.id===a.id);ck("original_size_digest_name:"+a.id,!!t&&t.size_in_bytes===a.bytes&&t.digest==="sha256:"+a.sha256&&t.name===a.name&&!t.expired);ck("original_producer_binding:"+a.id,t.workflow_run.id===C.producer.run&&t.workflow_run.head_sha===C.producer.head&&t.workflow_run.head_branch===C.producer.branch);}
 ck("producer_terminal_success",PT.head===C.producer.head&&PT.run===C.producer.run&&PT.job===C.producer.job&&PT.attempt===1&&PT.jobs.jobs.length===1&&PT.jobs.jobs[0].conclusion==="success");
 ck("baseline_actually_executed_success",BT.run===52247252233&&BT.job===161570062546&&BT.attempt===1&&BT.candidate.commit===C.baseline.commit&&BT.jobs.length===1&&BT.jobs[0].conclusion==="success");
 const bs=root.current_runtime.Leading716.source02_first_collector;
 ck("baseline_consumed_originals_preserved",bs.status==="SUCCESS_COMPLETE_ORIGINALS_CONSUMED"&&bs.ownlog==="CONSUMED_FOREVER"&&bs.originals.every(x=>x.status==="CONSUMED_FOREVER"));
 ck("baseline_terminal_fullpin",bs.candidate===C.baseline.commit&&eq(bs.terminal,I.files.baseline_terminal));
 ck("published_parent_baseline_producer",F.parent_commit.sha===C.fixed_parent.commit&&F.parent_commit.tree.sha===C.fixed_parent.tree&&F.baseline_commit.sha===C.baseline.commit&&F.baseline_commit.tree.sha===C.baseline.tree&&F.producer_commit.sha===C.producer.head&&F.producer_commit.tree.sha===C.producer.tree);
 const nodes=new Map(F.complete_canonical_nodes.map(x=>[x.sha,x]));
 for(const n of nodes.values())ck("canonical_node:"+n.sha,n.truncated===false&&G.treeHash(n.tree)===n.sha);
 for(const [tree,rows]of [[C.baseline.tree,F.baseline_paths],[C.producer.tree,F.producer_paths]])for(const r of rows){let cur=tree;const parts=r.path.split("/");for(let i=0;i<parts.length;i++){const n=nodes.get(cur);ck("binding_node:"+r.path+":"+i,!!n);const e=n.tree.find(x=>x.path===parts[i]);ck("binding_entry:"+r.path+":"+i,!!e);if(i+1===parts.length)ck("binding_leaf:"+r.path,e.mode==="100644"&&e.type==="blob"&&e.sha===r.git_blob&&e.size===r.bytes);else{ck("binding_tree:"+r.path+":"+i,e.type==="tree");cur=e.sha;}}}
 ck("baseline_two_producer_six_bound_paths",F.baseline_paths.length===2&&F.producer_paths.length===6);
 ck("single_checkout_leaf",eq(w.split("\n").filter(l=>/^ +\/research\//.test(l)).map(l=>l.trim().slice(1)),[C.publisher_path]));
 ck("workflow_current_source_guard",w.includes("assert p.stat().st_size == "+I.files.publisher.bytes)&&w.includes(I.files.publisher.sha256));
 ck("workflow_pinned_actions",w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("workflow_branch_path_permissions",w.includes("branches: ["+C.branch+"]")&&w.includes("'refs/heads/"+C.branch+"'")&&w.includes("permissions:\n  contents: write\n  actions: read\n"));
 ck("workflow_local_and_wall_guards",w.includes("persist-credentials: false")&&w.includes("sparse-checkout-cone-mode: false")&&w.includes("timeout-minutes: 30")&&w.includes("1260s python3 "+C.publisher_path));
 ck("workflow_no_dispatch_or_cancel",!w.includes("workflow_dispatch")&&w.includes("cancel-in-progress: false"));
 ck("limits_identical",eq(C.limits,old.limits)&&eq(K.unchanged_limits,C.limits)&&eq(A.limits,C.limits));
 const guards=[
 'ORIGINAL_RUN = 52248310505','ORIGINAL_JOB = 161573432175','ORIGINAL_HEAD = "c81a5e5edeaab6b99625733eb7506061a9c4ce29"',
 'assert original["status"] == "completed" and original["conclusion"] == "success"','assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert original["head_branch"] == "'+C.producer.branch+'"','assert original["path"] == "'+C.producer.workflow+'"',
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert path in ("/git/blobs", "/git/trees")','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"','finally:\n        TOKEN = None'];
 for(const g of guards)ck("retained_exact_guard:"+g,p.includes(g));
 ck("raw_bytes_preserved_before_zip",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data))"));
 ck("directory_saved_before_limits",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf("assert 0 < len(infos) <= 10000"));
 ck("no_recompression",p.includes('"recompression": False')&&!p.includes("ZIP_DEFLATED"));
 ck("no_commit_ref_mutations",!/request\(["']\/git\/(?:refs|commits)[^\n]*["']POST["']/.test(p)&&p.includes('assert path in ("/git/blobs", "/git/trees")'));
 ck("no_proof_subprocess_invocations",!/\b(?:subprocess|os\.system|Popen|lake|lean4checker)\b/.test(p));
 ck("one_target_two_endpoints",eq(C.target_order,["P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile"])&&C.public_endpoints.length===2&&eq(PD.target_order,C.target_order)&&eq(plan.target_order,C.target_order)&&Object.keys(plan.modules).length===1);
 ck("source_pin",eq(G.textPin(source),C.prepared_source)&&eq(S.source,C.prepared_source));
 ck("source_API_and_peer",SA.source.git_blob===C.prepared_source.git_blob&&SA.public_endpoints.length===2&&SR.status==="PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&SR.source.git_blob===C.prepared_source.git_blob);
 for(const t of PD.targets[0].intended_types){ck("public_header:"+t.endpoint,source.includes(t.source_header));ck("public_type_pin:"+t.endpoint,eq(G.textPin(t.statement),t.statement_pin));ck("endpoint_catalog:"+t.endpoint,C.public_endpoints.includes(t.endpoint)&&SA.public_endpoints.some(x=>x.name===t.endpoint));}
 ck("only_direct_Sixth_import",eq(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]));
 for(const o of PD.targets[0].options)ck("unchanged_source_option:"+o,source.includes(o));
 ck("actual625_identity",IR.actual_input.kind==="ACTUAL_SIXTH_ON_CARRY625"&&IR.actual_input.pairs===625&&eq(IR.actual_input.map,C.accepted_input.map)&&Object.keys(M).length===625);
 ck("prepared_plan_input",eq(plan.native_input,C.accepted_input.identity));
 ck("required105_exact_names",R.count===105&&Object.keys(R.records).length===105&&eq(R.ordered_required_modules,Object.keys(R.records).sort())&&eq(R.ordered_required_modules,PD.targets[0].required_project_dependency_names));
 for(const [name,r]of Object.entries(R.records)){ck("complete_record:"+name,eq(M[name],r));for(const imp of r.imports||[])if(imp.startsWith("P196."))ck("dependency_edge:"+name+"->"+imp,Object.hasOwn(R.records,imp));}
 const reached=new Set();function visit(n){if(reached.has(n))return;ck("reachable_record:"+n,Object.hasOwn(R.records,n));reached.add(n);for(const imp of R.records[n].imports||[])if(imp.startsWith("P196."))visit(imp);}visit("P196.NeutralNineCap.EightBulkPhaseNineSixthProfile");
 ck("exact_transitive105",eq([...reached].sort(),R.ordered_required_modules));
 ck("accepted_Sixth_reused_target_absent",R.records["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]!==undefined&&!Object.hasOwn(M,C.target_order[0]));
 ck("producer_selected_exact_template",eq(PH.controls.proof_plan,C.prepared_proof_plan)&&eq(PP.controls.proof_plan,C.prepared_proof_plan));
 ck("producer_root_scope",PA.scope.required_project_dependencies===105&&PA.scope.modules===1&&PA.scope.endpoints===2&&PA.candidate.commit===C.producer.head);
 ck("no_pending_providers_or_Fifth",eq(PD.targets[0].pending_same_cohort,[])&&eq(S.pending_sources,[])&&!PD.targets[0].imports.some(x=>x.includes("Fifth")));
 for(const k of ["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result"])ck("actual_slot_null:"+k,C[k]===null&&K[k]===null);
 ck("first_ref_null",K.first_ref===null);ck("root_exclusive",C.original_status==="UNREQUESTED_ROOT_EXCLUSIVE"&&C.root_exclusive&&C.ownlog.includes("UNREQUESTED"));ck("no_author_actions",Object.values(C.actions).every(x=>x===0));
 return {schema:"p196.e8.seventh-carry625-source01-first-collector-static-checks.v1",status:"PASS_SOURCE_CONTROL_API_SCOPE_ONLY_UNACTIVATED",checks,check_count:checks.length,passed:checks.length,failed:0,counts:{callable_headers:11,complete_unchanged_bodies:10,source_groups:9,source_regions:12,workflow_groups:5,workflow_regions:14,required_records:105,input_records:625,targets:1,endpoints:2},compiler_executed:false,original_requests:0};
}
