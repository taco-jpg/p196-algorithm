function verifyUpperTailSourceCollector(i,H,G,parse,derive){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(label,ok,evidence=null)=>checks.push({label,pass:!!ok,evidence});
 const c=i.config,a=i.api,d={publisher:i.publisher,workflow:i.workflow,inverse:i.inverse};
 ck("parent.fixed",i.parent.sha===c.fixed_parent.commit&&i.parent.tree.sha===c.fixed_parent.tree);
 ck("generator.exact_attributed_root_derivative",eq(derive(i.baseline_publisher,i.baseline_workflow,c,G),d)&&c.generator_author==="spatial_cap_search");
 for(const role of ["publisher","workflow"]){
  let t=i["baseline_"+role];const v=i.inverse[role];
  ck(role+".baseline_full",eq(G.textPin(t),v.baseline));
  for(let n=0;n<v.groups.length;n++){const x=v.groups[n];
   ck(role+".group."+n+".input",eq(G.textPin(t),x.input));
   ck(role+".group."+n+".occurrences",t.split(x.before).length-1===x.occurrences&&x.occurrences>0);
   t=t.split(x.before).join(x.after);
   ck(role+".group."+n+".output",eq(G.textPin(t),x.output));
  }
  ck(role+".complete_forward",t===i[role]&&eq(G.textPin(t),v.current));
  for(let n=v.groups.length-1;n>=0;n--){const x=v.groups[n];
   ck(role+".reverse."+n+".input",eq(G.textPin(t),x.output));
   ck(role+".reverse."+n+".occurrences",t.split(x.after).length-1===x.occurrences);
   t=t.split(x.after).join(x.before);ck(role+".reverse."+n+".output",eq(G.textPin(t),x.input));
  }
  ck(role+".complete_inverse",t===i["baseline_"+role]);
 }
 ck("inverse.group_counts",i.inverse.publisher.groups.length===9&&i.inverse.workflow.groups.length===5);
 ck("inverse.publisher_regions",i.inverse.publisher.groups.reduce((s,x)=>s+x.occurrences,0)===12);
 ck("inverse.workflow_regions",i.inverse.workflow.groups.reduce((s,x)=>s+x.occurrences,0)===14);
 const old=parse(i.baseline_publisher,G),cur=parse(i.publisher,G);
 ck("API.complete_definitions",old.length===11&&cur.length===11&&a.complete_declarations.length===11);
 for(let n=0;n<cur.length;n++){const r=a.complete_declarations[n],x=old[n],y=cur[n];
  ck("API."+y.name+".baseline_span",eq(r.baseline,x));ck("API."+y.name+".current_span",eq(r.current,y));
  ck("API."+y.name+".header_containment",y.start_utf16<y.header_end_utf16&&y.header_end_utf16<=y.end_utf16);
  ck("API."+y.name+".header_identity",x.header===y.header&&r.header_unchanged);
  ck("API."+y.name+".complete_body",y.name==="main"?!r.complete_body_unchanged:x.definition===y.definition&&r.complete_body_unchanged);
 }
 ck("API.summary",eq(a.summary,{headers:11,headers_unchanged:11,whole_bodies_unchanged:10,changed_bodies:["main"]}));
 for(const role of ["baseline","current"]){const r=a.archive_loop[role],s=role==="baseline"?i.baseline_publisher:i.publisher;
  ck("archive."+role+".full_span",s.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin));
 }
 const bl=a.archive_loop.baseline.text,cl=a.archive_loop.current.text;
 ck("archive.only_tuple_header_changed",bl.slice(bl.indexOf("\n")+1)===cl.slice(cl.indexOf("\n")+1)&&eq(G.textPin(cl.slice(cl.indexOf("\n")+1)),a.archive_loop.body_pin));
 ck("archive.explicit_order",i.publisher.includes("for aid in ("+c.download_order.join(", ")+"):")&&!i.publisher.includes("for aid in sorted(EXPECTED):")&&eq(c.download_order,[18060586959,18060102499]));
 ck("archive.body_qualification",a.archive_loop.body_byte_identical&&a.archive_loop.qualification.includes("Only the fixed receipt-first tuple"));
 const guards=[
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert original["status"] == "completed" and original["conclusion"] == "success"','assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert path in ("/git/blobs", "/git/trees")','assert path.startswith(("/actions/", "/git/commits/"))','assert len(data) == size and sha(data) == digest',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
 'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
 'assert name not in names and "\\\\" not in name and "\\0" not in name','if origin.get("opaque_original_zip"): text = None',
 'FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY','"commit_writes": 0, "ref_writes": 0','"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0',
 'TOKEN = os.environ.pop("GH_TOKEN")','finally:\n        TOKEN = None'
 ];for(const s of guards)ck("guard."+s,i.publisher.includes(s)&&i.baseline_publisher.includes(s));
 ck("archive.raw_first_before_zip",i.publisher.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<i.publisher.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 for(const s of ["permissions:\n  contents: write\n  actions: read","cancel-in-progress: false","timeout-minutes: 30","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout --signal=TERM --kill-after=30s 1260s","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"])ck("workflow.guard."+s,i.workflow.includes(s)&&i.baseline_workflow.includes(s));
 const pp=G.textPin(i.publisher);
 ck("workflow.current_publisher_length",i.workflow.includes("assert p.stat().st_size == "+pp.bytes));
 ck("workflow.current_publisher_digest",i.workflow.includes("'"+pp.sha256+"'"));
 ck("workflow.only_publisher_checkout",i.workflow.match(/sparse-checkout: \|\n\s+([^\n]+)\n\s+sparse-checkout-cone-mode: false/)?.[1]==="/"+c.control_dir+"/publish_original_artifacts.py");
 const t=i.terminal;
 for(const [k,v]of[["id",c.producer.run],["head_sha",c.producer.head],["head_branch",c.producer.branch],["path",c.producer.workflow],["run_attempt",1],["status","completed"],["conclusion","success"]])ck("producer.run."+k,t.run[k]===v);
 ck("producer.job",t.jobs.jobs.length===1&&t.jobs.jobs[0].id===c.producer.job&&t.jobs.jobs[0].conclusion==="success");
 for(const name of ["Restore the exact existing distinct Sixth-on-Carry625 input and original source bundle","Stage Upper-tail Ten Refinement over the exact original distinct Sixth-on-Carry625","Validate metadata and freeze the actual pending source bundle","Upload original intake metadata and complete source preparation evidence","Preserve actual upload receipt","Require completed source preparation and preserved actual bundle"])ck("producer.step."+name,t.jobs.jobs[0].steps.some(x=>x.name===name&&x.conclusion==="success"));
 ck("producer.commit",i.producer_commit.sha===c.producer.head&&i.producer_commit.tree.sha===c.producer.tree);
 ck("producer.download_order",eq(t.download_order,c.download_order)&&eq(i.guard.originals.order,c.download_order)&&eq(i.contract.download_order,c.download_order));
 for(let n=0;n<c.originals.length;n++){const x=c.originals[n],z=t.selected[n];
  for(const k of ["id","bytes","sha256","name","label","status"])ck("original."+n+"."+k,x[k]===z[k]);
  ck("original."+n+".immutable_metadata",z.metadata.id===x.id&&z.metadata.size_in_bytes===x.bytes&&z.metadata.digest==="sha256:"+x.sha256&&!z.metadata.expired&&z.metadata.workflow_run.id===c.producer.run&&z.metadata.workflow_run.head_sha===c.producer.head);
  ck("original."+n+".publisher_literal",i.publisher.includes(x.id+": ("+x.bytes+', "'+x.sha256+'", "'+x.label+'")'));
  ck("original."+n+".producer_archive_name",i.producer_workflow.includes("name: "+x.name.replace("-"+c.producer.run+"-1","-${{ github.run_id }}-${{ github.run_attempt }}")));
 }
 ck("ownlog.consumed",t.ownlog_status==="CONSUMED_FOREVER"&&i.guard.ownlog.status==="CONSUMED_FOREVER"&&c.producer_ownlog==="CONSUMED_FOREVER");
 ck("original.author_has_not_requested",i.guard.originals.status==="UNREQUESTED_ROOT_EXCLUSIVE"&&i.contract.author_actions.original_requests===0&&i.contract.author_actions.ownlog_requests===0);
 const rs=a.producer_receipt.complete_span;
 ck("producer.receipt.complete_span",i.producer_workflow.slice(rs.start_utf16,rs.end_utf16)===rs.text&&eq(G.textPin(rs.text),rs.pin));
 for(const s of [c.receipt_contract.status,c.receipt_contract.false_key,"proof_actions=0","runtime_downloads=0","original_intake_main_calls=0","new_targets_uncompiled=True","new_acceptance_claimed=False","p196_status='UNDECIDED'"])ck("producer.receipt."+s,rs.text.includes(s));
 ck("producer.receipt.retry_false_literal",rs.text.includes(c.receipt_contract.false_key+"=False"));
 ck("receipt.preservation_not_semantic_acceptance",a.producer_receipt.qualification.includes("preserv")&&c.receipt_contract.actual_status_unread&&i.contract.future.actual_source_admission===null);
 const bc=i.baseline_admission.collector;
 ck("baseline.actual_executed_success",bc.head===c.baseline.candidate&&bc.run===c.baseline.run&&bc.job===c.baseline.job&&bc.attempt===1&&bc.conclusion==="success");
 ck("baseline.commit",i.baseline_commit.sha===c.baseline.candidate&&i.baseline_commit.tree.sha===c.baseline.tree);
 for(const[role,bind,expected]of[["baseline",i.baseline_binding,{[c.baseline.publisher_path]:c.baseline.publisher.git_blob,[c.baseline.workflow_path]:c.baseline.workflow.git_blob}],["producer",i.producer_binding,{[c.producer.workflow]:c.producer.workflow_pin.git_blob,"research/ci/e8_upper_tail_ten_sixth625_source_prepare02_v1/plan.json":G.textPin(i.producer_outer_text).git_blob}]]){
  ck(role+".deployed.no_missing",bind.missing.length===0);
  for(const[path,sha]of Object.entries(expected))ck(role+".deployed."+path,bind.leaves[path]?.sha===sha&&bind.leaves[path]?.mode==="100644");
  for(const[sha,node]of Object.entries(bind.nodes))ck(role+".canonical_node."+sha,node.sha===sha&&!node.truncated&&G.treeHash(node.tree)===sha);
 }
 const p=i.producer_plan,o=JSON.parse(i.producer_outer_text),r=i.required105,stage=p.upper_tail_ten_sixth625_staging;
 ck("scope.one_module_two_endpoints",p.target_counts.modules===1&&p.target_counts.printed_endpoints===2&&Object.keys(p.modules).length===1&&o.staging.target_count===1&&o.staging.printed_endpoints===2);
 ck("scope.target_exact",eq(p.target_order,[c.prepared_source.module])&&eq(o.staging.target_order,p.target_order));
 ck("scope.source_identity",eq(G.textPin(i.source_text),c.prepared_source.pin)&&p.modules[c.prepared_source.module].sha256===c.prepared_source.pin.sha256&&p.modules[c.prepared_source.module].bytes===c.prepared_source.pin.bytes);
 ck("scope.full_plan_identity",eq(G.textPin(i.producer_plan_text),c.prepared_plan)&&o.staging.proof_plan.sha256===c.prepared_plan.sha256);
 ck("scope.source_api_exact",eq(G.textPin(i.source_api_text),c.prepared_source.api)&&eq(i.source_api.public_endpoint_names,c.prepared_source.public_endpoints.map(x=>x.name)));
 for(let n=0;n<c.prepared_source.public_endpoints.length;n++){const e=c.prepared_source.public_endpoints[n],short=e.name.split(".").at(-1),q=i.source_api.own_declarations.find(x=>x.name===short||x.name===e.name);
  ck("endpoint."+short+".source_header",i.source_text.includes(e.header)&&eq(G.textPin(e.header),e.header_pin));
  ck("endpoint."+short+".api_source_span",!!q&&i.source_text.slice(q.header_start_utf16,q.header_end_utf16)===e.header&&q.header===e.header);
  ck("endpoint."+short+".same_return_width",e.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&e.header.includes("(hk : 0<k)")&&e.header.includes("(hw : "+(n===0?5:6)+"≤(R 0).length)"));
  ck("endpoint."+short+".actual_tail",n===0?e.header.includes("(ha : capCell k R 11 4=6)")&&e.header.includes("(hc : capCell k R 11 2=2)")&&e.header.includes("capCell k R 11 5≠10"):e.header.includes("(hy : capCell k R 9 5=10)")&&e.header.includes("sixthLastLowAtNine k R=1")&&e.header.includes("sixthLastLowAtTen k R=1")&&e.header.includes("fifthLastLowAtEleven k R=1"));
 }
 ck("scope.no_pending_source_provider",i.required105.pending_external_source_dependencies.length===0&&p.scope.pending_external_source_dependencies.length===0&&c.prepared_source.explicit_scope.pending_external_providers===0);
 ck("scope.required105_identity",eq(G.textPin(i.required105_text),c.required105));
 ck("scope.required105_full_count",r.count===105&&Object.keys(r.records).length===105&&i.accepted105.count===105);
 ck("scope.required105_exact_names",eq(Object.keys(r.records).sort(),stage.accepted_dependency_names)&&eq(Object.keys(r.records).sort(),o.staging.required_project_dependency_names));
 ck("scope.required105_same_full_records",eq(r.records,i.accepted105.records));
 for(const[name,v]of Object.entries(r.records)){
  ck("record."+name+".exact",eq(v,i.accepted105.records[name]));
  ck("record."+name+".complete_fields",typeof v.source==="string"&&typeof v.object==="string"&&/^[0-9a-f]{64}$/.test(v.source_sha256)&&/^[0-9a-f]{64}$/.test(v.object_sha256)&&Array.isArray(v.imports)&&!!v.provenance);
  ck("record."+name+".project_import_closure",v.imports.every(x=>!x.startsWith("P196.")||Object.hasOwn(r.records,x)));
 }
 ck("scope.actual625_identity",eq(r.input,c.accepted_input.identity)&&eq(o.accepted_input,c.accepted_input.identity)&&eq(i.contract.actual625,c.accepted_input.identity));
 ck("scope.no_union_or_reproof",r.input_union===false&&r.canonical_map_created===false&&r.accepted_sources_recompiled===false&&r.accepted_sources_replayed===false&&i.contract.accepted_sources_recompiled===false&&i.contract.accepted_sources_replayed===false);
 ck("scope.helper_family",p.intake_sha256===c.accepted_input.current_controller.sha256&&stage.source_control_installations.some(x=>x.sha256===c.accepted_input.current_controller.sha256)&&c.accepted_input.current_transport.git_blob==="39b5d8e10f8d772e7acc0b05b42ee113174d4fd7");
 for(const f of c.accepted_input.mandatory_adjacent_providers)ck("scope.adjacent."+f.filename,stage.source_control_installations.some(x=>x.path.endsWith("/"+f.filename)&&x.sha256===f.pin.sha256&&x.bytes===f.pin.bytes));
 ck("scope.preparation2_mathsource2",c.source_preparation_number===2&&c.mathematical_source_number===2&&i.contract.source.source_preparation_number===2&&i.contract.source.mathematical_source_number===2);
 ck("scope.future_all_null",Object.values(i.contract.future).every(x=>x===null)&&["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result","new_runtime_map"].every(k=>c[k]===null));
 ck("scope.no_original_runtime_ref_author_actions",Object.values(i.contract.author_actions).every(x=>x===0)&&i.contract.source_helpers_invoked_by_collector===false);
 ck("scope.source_uncompiled",i.contract.source.status==="UNCOMPILED"&&i.guard.source_status==="UNCOMPILED");
 ck("scope.required105.true_order_claim",r.order_verified_dependency_before_consumer===true);
 const order=r.ordered_required_modules,positions=new Map(order.map((name,n)=>[name,n]));
 ck("scope.required105.order_exact_members",order.length===105&&new Set(order).size===105&&eq([...order].sort(),Object.keys(r.records).sort()));
 for(const name of order)for(const dep of r.records[name].imports.filter(x=>x.startsWith("P196.")))ck("record."+name+".dependency_before."+dep,positions.get(dep)<positions.get(name));
 ck("scope.OOM_unlocalized_unmeasured",c.OOM_location===null&&c.performance_measured===false&&i.contract.source.OOM_location===null&&i.contract.source.performance_measured===false);
 ck("archive.receipt_id_is_larger",c.download_order[0]>c.download_order[1]&&i.contract.order_note.includes("sorted(EXPECTED)"));
 ck("guard.author_binding_not_root_global_replacement",i.guard.not_root_global_guard_replacement===true);
 let g=i.ancestor_generator_text;
 ck("generator.ancestor_exact",eq(G.textPin(g),i.generator_derivation.ancestor));
 for(let n=0;n<i.generator_derivation.groups.length;n++){const z=i.generator_derivation.groups[n];ck("generator.group."+n+".input",eq(G.textPin(g),z.input)&&g.split(z.before).length-1===z.occurrences);g=g.split(z.before).join(z.after);ck("generator.group."+n+".output",eq(G.textPin(g),z.output));}
 ck("generator.complete_current",g===i.generator_text&&eq(G.textPin(g),c.generator));
 for(const z of i.generator_derivation.groups.slice().reverse())g=g.split(z.after).join(z.before);
 ck("generator.complete_reverse",g===i.ancestor_generator_text);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.e8.upper-tail-source02-first-collector-static-checks.v1",status:failed.length?"FAIL":"PASS",checks,summary:{passed:checks.length-failed.length,failed:failed.length,total:checks.length},source_proof_repeated:false,compiler_invoked:false,originals_requested:false,opaque_bodies_read:false,refs_written:false};
}
