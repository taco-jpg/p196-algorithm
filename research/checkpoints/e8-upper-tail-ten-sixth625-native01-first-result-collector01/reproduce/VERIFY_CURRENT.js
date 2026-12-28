function VerifyUpperTailNativeResultCollector(I,T,G,H){
 const checks=[];const ck=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const J=r=>JSON.parse(T[r]);const pin=r=>G.textPin(T[r]);
 for(const [r,p]of Object.entries(I.inputs)){const q=pin(r);ck("full_identity:"+r,eq(p,q),{expected:p,actual:q});}
 const c=J("config"),bc=J("old_config"),term=J("terminal"),api=J("api"),inv=J("inverse"),rt=J("runtime"),ct=J("contract"),ss=J("source_scope");
 const p=T.publisher,w=T.workflow,bp=T.old_publisher,bw=T.old_workflow;
 ck("fixed_ROOT167",c.fixed_parent.commit==="b74b22c1ee9f48dd906f1e2c4e9d53de476d7791"&&c.fixed_parent.tree==="1dc3f70dc25ff8160ceaa78d4722e7bfad087739",c.fixed_parent);
 ck("current_metadata_is_terminal_bound",c.status==="ROOT_TERMINAL_AND_ORIGINAL_IDENTITIES_BOUND"&&c.terminal_basis_is_authoritative===true);
 ck("terminal_full_pin",eq(c.producer.terminal,pin("terminal")));
 ck("producer_exact",c.producer.head===I.producer.head&&c.producer.run===I.producer.run&&c.producer.job===I.producer.job&&c.producer.attempt===1);
 for(const [field,expected]of Object.entries({id:c.producer.run,head_sha:c.producer.head,head_branch:c.producer.branch,path:c.producer.workflow,run_attempt:1,status:"completed",conclusion:"failure"}))
  ck("terminal_run:"+field,term.run[field]===expected,{actual:term.run[field],expected});
 ck("terminal_candidate",term.candidate===c.producer.head);
 ck("terminal_job_single",term.jobs.jobs.length===1);
 const job=term.jobs.jobs[0];for(const [field,expected]of Object.entries({id:c.producer.job,run_id:c.producer.run,status:"completed",conclusion:"failure"}))
  ck("terminal_job:"+field,job[field]===expected,{actual:job[field],expected});
 ck("no_excluded_original",eq(term.excluded_artifacts,[])&&eq(c.excluded_artifacts,[])&&eq(ct.excluded_artifacts,[]));
 ck("exact_two_distinct_originals",c.originals.length===2&&new Set(c.originals.map(x=>x.id)).size===2);
 for(let i=0;i<c.originals.length;i++){const a=c.originals[i],b=term.originals[i],exp=I.originals[i];ck("original_complete:"+i,eq(a,exp)&&eq(a,Object.fromEntries(Object.entries(b).filter(([x])=>x!=="status"))),{id:a.id,name:a.name,bytes:a.bytes,sha256:a.sha256});ck("original_root_reserved:"+i,b.status==="UNREQUESTED_ROOT_EXCLUSIVE");}
 ck("actual_receipt_then_data",eq(c.download_order,[18051847520,18052172124])&&eq(c.download_order,c.originals.map(x=>x.id).sort((a,b)=>a-b))&&eq(c.download_order,term.download_order)&&eq(c.download_order,inv.download_order));
 ck("publisher_expected_literal",p.includes("EXPECTED = {\n"+c.originals.map(a=>"    "+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}"));
 ck("ownlog_metadata_reference_only",c.ownlog==="CONSUMED_FOREVER_NO_REQUEST"&&eq(c.saved_ownlog,term.ownlog)&&eq(c.saved_ownlog_API,term.ownlog_API)&&term.ownlog_status==="CONSUMED_FOREVER");
 ck("precise_failure_not_inferred",c.exact_native_failure_cause===null&&ss.precise_target_stage===null&&ss.precise_failure_cause===null&&ct.precise_failure_cause===null&&c.gate_observation===term.gate_observation);
 ck("first_activation_not_claimed",c.first_ref===null&&c.candidate===null&&c.candidate_tree===null&&ct.first_ref===null);
 ck("collector_result_not_known",Object.values(c.unknown_until_collection).every(v=>v===null)&&ct.native_theorem_admission===null&&ss.theorem_admission===null&&ss.successor_map===null);
 ck("no_forbidden_author_actions",Object.values(c.actions).every(v=>v===0)&&eq(c.actions,ct.actions));
 const generated=eval("("+T.derivation_generator+")")(c,bc,bp,bw,G);
 for(const role of ["publisher","workflow"])ck("generator_whole_reproduction:"+role,generated[role]===T[role],{pin:pin(role)});
 ck("generator_inverse_reproduction",JSON.stringify(generated.inverse,null,2)+"\n"===T.inverse);
 for(const [role,old,cur,groups]of [["publisher",bp,p,inv.publisher],["workflow",bw,w,inv.workflow]]){
  ck("group_count:"+role,groups.length===(role==="publisher"?10:5));
  ck("occurrence_count:"+role,groups.reduce((n,g)=>n+g.count,0)===(role==="publisher"?13:14));
  let f=old;
  for(const g of groups){let out="",cursor=0;ck("forward_count:"+role+":"+g.name,g.before_positions_utf16.length===g.count&&g.after_positions_utf16.length===g.count);
   for(let j=0;j<g.count;j++){const x=g.before_positions_utf16[j];ck("forward_region:"+role+":"+g.name+":"+j,f.slice(x,x+g.before.length)===g.before,{offset:x});out+=f.slice(cursor,x);ck("new_offset:"+role+":"+g.name+":"+j,out.length===g.after_positions_utf16[j]);out+=g.after;cursor=x+g.before.length;}f=out+f.slice(cursor);
  }
  ck("forward_whole:"+role,f===cur);
  let b=cur;for(const g of [...groups].reverse()){for(let j=g.count-1;j>=0;j--){const x=g.after_positions_utf16[j];ck("reverse_region:"+role+":"+g.name+":"+j,b.slice(x,x+g.after.length)===g.after,{offset:x});b=b.slice(0,x)+g.before+b.slice(x+g.after.length);}}
  ck("reverse_whole:"+role,b===old);
 }
 const extract=eval("("+T.old_extractor+")"),be=extract(bp,G),ne=extract(p,G);
 ck("complete_callable_counts",be.definitions.length===11&&ne.definitions.length===11&&api.function_count===11&&api.definitions.length===11);
 for(let i=0;i<api.definitions.length;i++){const r=api.definitions[i];ck("API_complete_record:"+r.name,eq(r.baseline,be.definitions[i])&&eq(r.current,ne.definitions[i]));
  for(const [side,s]of [["baseline",bp],["current",p]]){const z=r[side];ck("header_containment:"+side+":"+r.name,z.definition_start_utf16<=z.header_start_utf16&&z.header_start_utf16<=z.header_end_utf16&&z.header_end_utf16<=z.definition_end_utf16&&z.definition_end_utf16<=s.length);ck("literal_header:"+side+":"+r.name,s.slice(z.header_start_utf16,z.header_end_utf16)===z.header&&z.header===z.definition.split("\n")[0]);ck("literal_body:"+side+":"+r.name,s.slice(z.definition_start_utf16,z.definition_end_utf16)===z.definition&&eq(G.textPin(z.definition),z.definition_pin)&&eq(G.textPin(z.header),z.header_pin));}
  ck("all_headers_unchanged:"+r.name,r.baseline.header===r.current.header&&r.header_equal===true);
  ck("complete_body_scope:"+r.name,r.definition_equal===(r.name!=="main")&&(r.baseline.definition===r.current.definition)===(r.name!=="main"));
 }
 ck("generic_and_nested_counts",api.unchanged_headers===11&&api.unchanged_complete_bodies===10&&eq(api.changed_complete_body_names,["main"]));
 const bm=be.definitions.find(x=>x.name==="main").definition,nm=ne.definitions.find(x=>x.name==="main").definition;
 const main=bm.split(bc.slug).join(c.slug).split(bc.producer.branch.slice(9)).join(c.producer.branch.slice(9)).replace('original["conclusion"] == "success"','original["conclusion"] == "failure"').replace('jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "failure"');
 ck("only_five_main_literal_occurrences",main===nm&&api.main_regions.length===5);
 ck("class_byte_identity",be.class_region.text===ne.class_region.text&&eq(api.class_region.baseline,be.class_region)&&eq(api.class_region.current,ne.class_region));
 ck("archive_byte_identity",be.archive_loop.text===ne.archive_loop.text&&eq(api.archive_loop.baseline,be.archive_loop)&&eq(api.archive_loop.current,ne.archive_loop)&&ne.archive_loop.pin.bytes===4545);
 ck("API_source_pins",eq(api.baseline,pin("old_publisher"))&&eq(api.current,pin("publisher"))&&eq(api.workflow,pin("workflow"))&&eq(api.source_inverse,pin("inverse")));
 const guards=[
 ['first_attempt','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],['first_push','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
 ['single_run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],['current_run','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]'],
 ['producer_head_attempt','assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1'],
 ['producer_failure','assert original["status"] == "completed" and original["conclusion"] == "failure"'],
 ['job_failure','assert jobs["jobs"][0]["conclusion"] == "failure"'],
 ['source_optimization','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
 ['one_cpu','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
 ['memory','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
 ['cpu_seconds','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
 ['wall_seconds','signal.setitimer(signal.ITIMER_REAL, 1200)'],
 ['only_immutable_writes','assert path in ("/git/blobs", "/git/trees")'],
 ['sorted_originals','for aid in sorted(EXPECTED):'],
 ['archive_parts','PART = 4 * 1024**2'],['expanded_cap','MAX_EXPANDED = 512 * 1024**2'],['member_cap','MAX_MEMBER = 64 * 1024**2'],
 ['member_count_cap','assert 0 < len(infos) <= 10000'],['expanded_check','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
 ['member_check','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
 ['safe_paths','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
 ['regular_and_unencrypted','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],
 ['raw_length_digest','assert len(data) == size and sha(data) == digest'],
 ['blob_identity','assert response["sha"] == expected'],
 ['whole_member_crc','raw = z.read(info)'],
 ['raw_preinspection','"member_payloads_not_read_yet": True'],
 ['no_retry_status','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY']
 ];
 for(const [id,literal]of guards)ck("preserved_guard:"+id,p.includes(literal),{literal});
 const arch=ne.archive_loop.text;
 const rawAt=arch.indexOf('"/PARTS.json"'),rawFlush=arch.indexOf("            flush()",rawAt),zipAt=arch.indexOf("with zipfile.ZipFile("),dirAt=arch.indexOf('"/archive_directories/"'),dirFlush=arch.indexOf("                flush()",dirAt),guardAt=arch.indexOf("assert 0 < len(infos)"),readAt=arch.indexOf("raw = z.read(info)");
 ck("raw_directory_before_member_guards",0<=rawAt&&rawAt<rawFlush&&rawFlush<zipAt&&zipAt<dirAt&&dirAt<dirFlush&&dirFlush<guardAt&&guardAt<readAt,{rawAt,rawFlush,zipAt,dirAt,dirFlush,guardAt,readAt});
 ck("unchanged_limits",eq(c.limits,bc.limits)&&eq(ct.limits,c.limits)&&inv.limits_changes===0);
 ck("workflow_exact_size_guard",w.includes("assert p.stat().st_size == "+pin("publisher").bytes)&&pin("publisher").bytes===15217);
 ck("workflow_exact_digest_guard",w.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+pin("publisher").sha256+"'"));
 ck("workflow_shape_and_caps",w.includes("timeout --signal=TERM --kill-after=30s 1260s python3 "+c.publisher_path)&&w.includes("timeout-minutes: 30")&&w.includes("cancel-in-progress: false")&&w.includes("persist-credentials: false"));
 ck("workflow_physical_path_and_filter",c.workflow_path===".github/workflows/research-"+c.slug+".yml"&&w.includes("      - "+c.workflow_path+"\n")&&w.includes("      - "+c.control_dir+"/**\n"));
 const sparse=w.match(/sparse-checkout: \|\n([\s\S]*?)\n\s*sparse-checkout-cone-mode: false/);
 const paths=sparse?sparse[1].trim().split(/\n/).map(x=>x.trim().replace(/^\//,"")):[];
 ck("one_exact_sparse_consumer",eq(paths,[c.publisher_path])&&eq(paths,rt.checkout_paths)&&rt.leaves.length===1);
 ck("runtime_publisher_identity",rt.leaves[0].path===c.publisher_path&&rt.leaves[0].mode==="100644"&&rt.leaves[0].type==="blob"&&eq({git_blob:rt.leaves[0].git_blob,sha256:rt.leaves[0].sha256,bytes:rt.leaves[0].bytes},pin("publisher")));
 ck("runtime_workflow_identity",rt.workflow.path===c.workflow_path&&eq(rt.workflow.pin,pin("workflow"))&&eq(rt.fixed_parent,c.fixed_parent));
 ck("native_no_invocation",!p.includes("subprocess")&&!p.includes("os.system(")&&!p.includes("/logs")&&!p.includes("/rerun")&&!p.includes("/dispatches")&&!p.includes('request("/git/refs')&&!p.includes('request("/git/commits", "POST"'));
 ck("historical_receipt_markers",p.includes("BEGIN_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT")&&p.includes("END_E8_FOUNDATION_ARTIFACT_PUBLICATION_RECEIPT"));
 const ci=J("config_inverse");function objApply(x,reverse){const y=JSON.parse(JSON.stringify(x));for(const g of reverse?[...ci.groups].reverse():ci.groups){let n=y;for(const f of g.path.slice(0,-1))n=n[f];const present=reverse?g.before_present:g.after_present;if(present)n[g.path.at(-1)]=reverse?g.before:g.after;else delete n[g.path.at(-1)];}return JSON.stringify(y,null,2)+"\n";}
 ck("config_forward_exact",objApply(J("pending_config"),false)===T.config);
 ck("config_reverse_exact",objApply(c,true)===T.pending_config);
 ck("config_terminal_change_count",ci.groups.length===18);
 const bmeta=J("baseline_metadata"),bcust=J("fifth_native_original_custody"),bacc=J("fifth_native_acceptance");
 ck("executed_baseline_commit",bmeta.commit.sha===c.baseline.head&&bmeta.commit.tree.sha===c.baseline.tree&&bmeta.commit.parents.length===1&&bmeta.commit.parents[0].sha===c.baseline.parent);
 ck("baseline_actual_success_custody",bcust.collector.head===c.baseline.head&&bcust.collector.run===c.baseline.run&&bcust.collector.job===c.baseline.job&&bcust.collector.attempt===1&&bcust.collector.conclusion==="success");
 ck("baseline_actual_acceptance_binding",bacc.status==="ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT"&&eq(bacc.original_custody,pin("fifth_native_original_custody")));
 const trees=new Map();for(const r of bmeta.trees){const q=r.response;ck("baseline_complete_tree:"+r.cache_role,!q.truncated&&G.treeHash(q.tree)===q.sha);trees.set(q.sha,q);}
 for(const [role,path]of Object.entries(bmeta.ordinary_file_paths)){let sha=bmeta.commit.tree.sha,entry=null;const parts=path.split("/");for(let i=0;i<parts.length;i++){const q=trees.get(sha);entry=q?.tree.find(x=>x.path===parts[i]);ck("baseline_physical_component:"+role+":"+i,!!entry);if(!entry)break;sha=entry.sha;}const r=role==="API"?"old_api":role==="packet"?"baseline_packet":"old_"+role;ck("baseline_physical_exact_leaf:"+role,entry?.type==="blob"&&entry.mode==="100644"&&entry.sha===pin(r).git_blob&&entry.size===pin(r).bytes,{path,pin:pin(r)});}
 const src=T.source,sa=J("source_api"),sd=J("source_dependencies"),ad=J("source_admission"),req=J("required105"),desc=J("descriptor"),plan=J("source_plan"),nh=J("current_native_handoff"),ng=J("native_root_genuine");
 ck("same_actual_native_candidate",ng.candidate.commit===c.producer.head&&ng.candidate.tree===c.producer.tree&&nh.activation_candidate.commit===c.producer.head);
 ck("producer_author_root_pins",eq(c.producer.author_handoff,pin("current_native_handoff"))&&eq(c.producer.root_genuine,pin("native_root_genuine")));
 ck("source_identity_through_authorities",eq(ad.source,pin("source"))&&eq(ng.source,pin("source"))&&eq(ss.source,pin("source"))&&eq(c.source_scope.source,pin("source")));
 ck("source_admission_through_native",eq(ng.source_admission,pin("source_admission"))&&eq(ss.source_admission,pin("source_admission"))&&eq(c.source_scope.source_admission,pin("source_admission")));
 ck("one_target_two_endpoints",ss.targets===1&&ss.endpoints===2&&desc.targets.length===1&&plan.target_order.length===1&&eq(ss.target_order,plan.target_order)&&eq(ss.public_endpoints,sa.public_endpoint_names)&&ss.public_endpoints.length===2);
 ck("descriptor_full_type_binding",eq(ss.intended_types,desc.targets[0].intended_types)&&ss.complete_public_headers.length===2);
 for(const h of ss.complete_public_headers){ck("public_header_exact:"+h.name,src.slice(h.start_utf16,h.end_utf16)===h.header&&eq(h.pin,G.textPin(h.header)));}
 for(const t of desc.targets[0].intended_types){ck("public_intended_statement_exact:"+t.name,src.slice(t.start_utf16,t.type_end_utf16)===t.statement&&eq(G.textPin(t.statement),t.statement_pin)&&src.startsWith(t.source_header,t.start_utf16));}
 ck("source_plan_unchanged",eq(ad.actual_plan,pin("source_plan"))&&eq(ss.actual_frozen_source_plan,pin("source_plan"))&&plan.modules[plan.target_order[0]].sha256===pin("source").sha256);
 ck("required105_binding",req.count===105&&Object.keys(req.records).length===105&&req.ordered_required_modules.length===105&&new Set(req.ordered_required_modules).size===105&&eq(ad.required105,pin("required105"))&&eq(ss.required105,pin("required105")));
 ck("actual625_context_exact",eq(req.input,ad.accepted_input.identity)&&eq(ss.accepted_input,ad.accepted_input)&&ss.accepted_pairs===625&&eq(nh.scope.accepted_input,ad.accepted_input));
 ck("all_required_names_preserved",eq(ss.ordered_required_modules,req.ordered_required_modules)&&eq(new SetKeys(plan.upper_tail_ten_sixth625_staging.accepted_dependency_names),new SetKeys(req.ordered_required_modules)));
 function SetKeys(a){return [...a].sort();}
 const indexes=new Map(req.ordered_required_modules.map((m,i)=>[m,i]));
 for(const [m,r]of Object.entries(req.records)){ck("complete_supplier_record:"+m,typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256)&&Array.isArray(r.imports)&&r.provenance!==undefined);for(const x of r.imports)if(indexes.has(x))ck("dependency_before_consumer:"+m+":"+x,indexes.get(x)<indexes.get(m));}
 ck("base104_count",Object.keys(sd.complete_accepted_base_records).length===104);
 for(const [m,r]of Object.entries(sd.complete_accepted_base_records))ck("full_original104_record_identity:"+m,eq(req.records[m],r));
 const sixth=sd.separately_accepted_Sixth;
 ck("accepted_sixth_is_input_only",req.records[sixth.module]?.source_sha256===sixth.source.sha256&&req.records[sixth.module]?.object_sha256===sixth.object.sha256&&ss.input_union===false&&ss.accepted_proof_rebuilds===0&&ss.accepted_proof_replays===0&&ss.source_mathematical_reproofs===0);
 ck("no_source_invocation_or_new_credit",ss.collector_invokes_source_or_helpers===false&&ss.source_changed===false&&ss.collected_execution===null&&ss.collected_target_receipt===null&&ss.collected_object===null&&ct.source_or_proof_helpers_invoked===false);
 return{schema:"p196.e8.upper-tail-native01-first-result-collector-author-checks.v1",status:checks.every(x=>x.pass)?"PASS_FULL_CURRENT_COLLECTOR_STATIC_BINDINGS":"FAIL",producer:I.producer,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,reused_source_reviews_not_reproved:true,actual_cause:null,original_requests:0,ownlog_requests:0,opaque_body_reads:0,LOCAL_remote_GET:0,compiler_calls:0,ref_actions:0,runtime_actions:0};
}
