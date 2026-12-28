(function verifyHeadsNative03Collector(I,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(label,ok)=>checks.push({label,pass:!!ok});
 const t=I.texts,j=r=>JSON.parse(t[r]),c=j("config"),d=j("derived"),v=j("inverse"),api=j("api"),contract=j("contract"),terminal=j("terminal"),required=j("required102"),map=j("input_map"),sp=j("source_plan"),sa=j("source_API"),ad=j("source_admission"),outer=j("producer_outer");
 for(const [role,p] of Object.entries(I.index.inputs))ck("full-input."+role,eq(G.textPin(t[role]),p));
 ck("deriver.unchanged",G.textPin(t.deriver).git_blob==="b828863aac331c5e6bdf86a77c965c48ffe0d073");
 const derived=eval("("+t.post_current+")")(j("generator_input"),G,eval(t.deriver));
 ck("derivation.full-exact",eq(derived,d));
 const post=j("post_adaptation"),P=eval(t.utilityP);
 ck("post-adaptation.before",post.baseline_text===t.post_deriver&&eq(G.textPin(t.post_deriver),post.baseline));
 ck("post-adaptation.after",post.current_text===t.post_current&&eq(G.textPin(t.post_current),post.current));
 ck("post-adaptation.forward",P.apply(post.baseline_text,post.groups)===post.current_text);
 ck("post-adaptation.reverse",P.apply(post.current_text,post.groups,true)===post.baseline_text);
 ck("post-adaptation.exact-seven-groups",eq(post.groups.map(x=>x.label),["function_name","exact_producer_head","exact_producer_run","exact_producer_job","description","data_artifact","receipt_artifact"]));
 for(const role of ["publisher","workflow"]){
  let s=t["baseline_"+role];
  ck(role+".baseline-pin",eq(G.textPin(s),v.baseline[role]));
  for(let n=0;n<v.groups[role].length;n++){
   const x=v.groups[role][n],pos=[];let at=-1;while((at=s.indexOf(x.before,at+1))>=0)pos.push(at);
   ck(role+".forward."+n+".positions",eq(pos,x.positions_utf16)&&pos.length===x.count);
   ck(role+".forward."+n+".before",eq(G.textPin(s),x.before_source));
   for(const p of [...pos].reverse())s=s.slice(0,p)+x.after+s.slice(p+x.before.length);
   ck(role+".forward."+n+".after",eq(G.textPin(s),x.after_source));
  }
  ck(role+".full-forward",s===t[role]&&s===d[role]&&eq(G.textPin(s),v.current[role]));
  for(let n=v.groups[role].length-1;n>=0;n--){
   const x=v.groups[role][n],pos=x.positions_utf16.map((p,k)=>p+k*(x.after.length-x.before.length));
   ck(role+".reverse."+n+".before",eq(G.textPin(s),x.after_source));
   for(const p of [...pos].reverse()){ck(role+".reverse."+n+"."+p,s.slice(p,p+x.after.length)===x.after);s=s.slice(0,p)+x.before+s.slice(p+x.after.length);}
   ck(role+".reverse."+n+".after",eq(G.textPin(s),x.before_source));
  }ck(role+".full-reverse",s===t["baseline_"+role]);
 }
 ck("delta.exact-counts",eq(v.group_counts,{publisher:{groups:11,regions:13},workflow:{groups:7,regions:16}}));
 ck("delta.publisher-allowlist",eq(v.groups.publisher.map(x=>x.label),["subject_description","collector_identity","producer_run","producer_job","producer_head","exact_original_archive_tuples","immutable_original_prefix","producer_branch","producer_workflow","receipt_first_acquisition_only","restore_baseline_natural_sorted_archive_header"]));
 ck("delta.workflow-allowlist",eq(v.groups.workflow.map(x=>x.label),["subject_description","collector_identity","publisher_directory","publisher_byte_guard","publisher_digest_guard","bind_final_publisher_byte_guard","bind_final_publisher_digest_guard"]));
 ck("API.deltas-exact",eq(api.literal_deltas,v.groups)&&eq(api.post_derivation_groups,d.post_groups));
 const parse=eval(t.parser),old=parse(t.baseline_publisher,G),cur=parse(t.publisher,G),oldAPI=j("baseline_API").complete_declarations.map(x=>x.current);
 ck("API.parser-executed-baseline-equivalence",eq(old,oldAPI));
 ck("API.declaration-count",old.length===11&&cur.length===11&&api.complete_declarations.length===11);
 for(let n=0;n<cur.length;n++){
  const a=old[n],b=cur[n],r=api.complete_declarations[n];
  ck("API."+b.name+".baseline",eq(a,r.baseline));ck("API."+b.name+".current",eq(b,r.current));
  ck("API."+b.name+".header",a.header===b.header&&r.headers_equal);
  ck("API."+b.name+".body",b.name==="main"?!r.complete_body_equal:(a.definition===b.definition&&r.complete_body_equal));
  ck("API."+b.name+".contained",b.start_utf16<=b.header_end_utf16&&b.header_end_utf16<=b.end_utf16&&t.publisher.slice(b.start_utf16,b.end_utf16)===b.definition);
 }
 ck("API.summary",eq(api.declaration_summary,{definitions:11,unchanged_headers:11,unchanged_complete_bodies:10,changed_bodies:["main"]}));
 for(const r of ["baseline","current"]){const s=r==="baseline"?t.baseline_publisher:t.publisher,a=api.complete_archive_loop[r];ck("archive."+r+".exact-span",s.slice(a.start_utf16,a.end_utf16)===a.text&&eq(G.textPin(a.text),a.pin));}
 ck("archive.full-loop-unchanged",api.complete_archive_loop.baseline.text===api.complete_archive_loop.current.text&&d.complete_archive_loop_unchanged===true);
 ck("archive.natural-order",eq(c.actual_acquisition_order,[18077907827,18078612085])&&eq(c.archives.map(x=>x.id),c.actual_acquisition_order)&&t.publisher.includes("for aid in sorted(EXPECTED):"));
 ck("archive.generator-input-only-receipt-first",eq(j("generator_input").unchanged_generator_input.config.archives.map(x=>x.id),[18078612085,18077907827]));
 ck("archive.exact-restoration-poststage",d.post_groups.publisher.length===1&&d.post_groups.publisher[0].before==="for aid in [18078612085, 18077907827]:"&&d.post_groups.publisher[0].after==="for aid in sorted(EXPECTED):");
 ck("archive.orders-cross-bound",eq(api.ordering.actual_acquisition,c.actual_acquisition_order)&&eq(api.ordering.unchanged_generator_input,c.generator_input_order)&&eq(contract.acquisition_order,c.actual_acquisition_order)&&eq(contract.generator_input_order,c.generator_input_order));
 const guards=[
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert path in ("/git/blobs", "/git/trees")','assert path.startswith(("/actions/", "/git/commits/"))',
 'assert len(data) == size and sha(data) == digest',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
 'signal.setitimer(signal.ITIMER_REAL, 1200)','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
 'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','if origin.get("opaque_original_zip"): text = None',
 'FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY','"commit_writes": 0, "ref_writes": 0','"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0',
 'TOKEN = os.environ.pop("GH_TOKEN")','finally:\n        TOKEN = None'];
 guards.forEach((s,n)=>ck("unchanged-publisher-guard."+n,t.publisher.includes(s)&&t.baseline_publisher.includes(s)));
 ck("producer.exact-success-guards",t.publisher.includes('original["status"] == "completed" and original["conclusion"] == "success"')&&t.publisher.includes('jobs["jobs"][0]["conclusion"] == "success"'));
 ck("archive.raw-parts-before-extraction",t.publisher.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<t.publisher.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 ck("archive.directory-before-guards",t.publisher.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<t.publisher.indexOf("assert 0 < len(infos) <= 10000"));
 const wg=["permissions:\n  contents: write\n  actions: read","cancel-in-progress: false","timeout-minutes: 30","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout --signal=TERM --kill-after=30s 1260s","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 wg.forEach((s,n)=>ck("unchanged-workflow-guard."+n,t.workflow.includes(s)&&t.baseline_workflow.includes(s)));
 ck("workflow.publisher-size",t.workflow.includes("assert p.stat().st_size == "+d.pins.publisher.bytes));
 ck("workflow.publisher-sha",t.workflow.includes("'"+d.pins.publisher.sha256+"'"));
 ck("workflow.sparse-only-publisher",t.workflow.match(/sparse-checkout: \|\n\s+([^\n]+)\n\s+sparse-checkout-cone-mode: false/)?.[1]==="/"+c.control_directory+"/publish_original_artifacts.py");
 ck("workflow.exact-current-ref",t.workflow.includes("github.ref == 'refs/heads/"+c.branch+"'"));
 for(const [role,expected]of [["parent",c.fixed_parent],["producer",{commit:c.producer.head,tree:c.producer.tree}],["baseline",{commit:c.baseline.head,tree:c.baseline.tree}]]){
  const x=j(role+"_commit_pin");ck(role+".immutable-commit",x.sha===expected.commit&&x.tree.sha===expected.tree);
 }
 ck("producer.single-fixed-parent",eq(j("producer_commit_pin").parents.map(x=>x.sha),["560d41a94b4d595131523441ea3c93cfe2bfe92a"]));
 ck("parent.single-prior-root",eq(j("parent_commit_pin").parents.map(x=>x.sha),["2c6099322308bfd0e3aa8f7abd06e6272b500bde"]));
 const success=j("baseline_success").collector;
 ck("baseline.actually-successful",success.commit===c.baseline.head&&success.run_id===52324186387&&success.job_id===161826283195&&success.status==="completed"&&success.conclusion==="success");
 for(const [k,x]of Object.entries({id:c.producer.run,head_sha:c.producer.head,head_branch:c.producer.branch,path:c.producer.workflow,run_attempt:1,status:"completed",conclusion:"success"}))ck("terminal."+k,terminal.run_metadata[k]===x);
 ck("terminal.producer-exact",eq(terminal.producer,c.producer));
 const job=terminal.jobs.jobs[0];ck("terminal.exact-job",terminal.jobs.jobs.length===1&&job.id===c.producer.job&&job.run_id===c.producer.run&&job.status==="completed"&&job.conclusion==="success");
 for(const num of [6,7,8,9,10,11,12,13])ck("terminal.successful-step."+num,job.steps.some(x=>x.number===num&&x.conclusion==="success"&&x.status==="completed"));
 ck("terminal.exact-selection",eq(terminal.selected_archives,c.archives)&&terminal.other_artifacts.length===0&&terminal.artifact_metadata.artifacts.length===2);
 for(const [n,a]of c.archives.entries()){
  const m=terminal.artifact_metadata.artifacts.find(x=>x.id===a.id);
  ck("original."+n+".unrequested",a.state==="UNREQUESTED_ROOT_EXCLUSIVE"&&a.order===n+1);
  ck("original."+n+".metadata",m.size_in_bytes===a.bytes&&m.digest==="sha256:"+a.sha256&&!m.expired&&m.workflow_run.id===c.producer.run&&m.workflow_run.head_sha===c.producer.head&&m.name===a.name);
  ck("original."+n+".literal",t.publisher.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));
  ck("original."+n+".deployed-name",t.producer_workflow.includes("name: "+a.name.replace("-"+c.producer.run+"-1","-${{ github.run_id }}-${{ github.run_attempt }}")));
 }
 ck("original.only-two-tuples",t.publisher.match(/^    [0-9]+: \(/gm)?.length===2);
 ck("ownlog.permanently-consumed-no-body-read",terminal.ownlog_state==="CONSUMED_FOREVER"&&c.producer_ownlog.state==="CONSUMED_FOREVER"&&eq(c.producer_ownlog.pin,terminal.ownlog)&&c.producer_ownlog.body_read_by_author===false&&!Object.values(I.index.inputs).some(p=>p.git_blob===terminal.ownlog.git_blob||p.git_blob===terminal.ownlog_api.git_blob));
 const r=api.producer_receipt_contract;
 ck("receipt.exact-deployed-span",t.producer_workflow.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin));
 ck("receipt.exact-false-fields",r.text.includes("original622_recompiled=False,original622_replayed=False")&&eq(r.false_fields,{original622_recompiled:false,original622_replayed:false}));
 ck("receipt.status",r.text.includes("status='VERIFIED_NEW_GATE_RETAINED'")&&r.expected_success_status==="VERIFIED_NEW_GATE_RETAINED"&&r.fallback_status==="FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE");
 ck("receipt.data-artifact-fields",r.actual_data_artifact_id===18077907827&&r.text.includes("ACTUAL_ARTIFACT_ID: ${{ steps.archive.outputs.artifact-id }}")&&r.text.includes("ACTUAL_ARTIFACT_DIGEST: ${{ steps.archive.outputs.artifact-digest }}"));
 ck("receipt.not-acquired-or-semantically-accepted",r.no_actual_receipt_read&&r.semantic_validation_by_collector===false&&c.receipt_contract.actual_receipt_read===false);
 for(const [role,expected]of [["baseline",{[".github/workflows/research-e8-seventh-carry625-native02-first-result-collector01.yml"]:c.baseline.workflow.git_blob,["research/ci/e8_seventh_carry625_native02_first_result_collector01_v1/publish_original_artifacts.py"]:c.baseline.publisher.git_blob}],["producer",{[c.producer.workflow]:G.textPin(t.producer_workflow).git_blob,["research/ci/e8_heads_source03_seam625_native03_v1/wrapper_plan.json"]:G.textPin(t.producer_outer).git_blob,["research/ci/e8_heads_source03_seam625_native03_v1/run_native.py"]:G.textPin(t.producer_wrapper).git_blob}]]){
  const binding=j(role+"_binding_pin");ck(role+".physical-no-missing",binding.missing.length===0);
  for(const[p,id]of Object.entries(expected))ck(role+".physical."+p,binding.leaves[p]?.sha===id&&binding.leaves[p]?.mode==="100644");
  for(const[id,node]of Object.entries(binding.nodes))ck(role+".canonical."+id,node.sha===id&&!node.truncated&&G.treeHash(node.tree)===id);
 }
 const ns=j("namespace_binding_pin");
 ck("namespace.all-four-absent",ns.root===c.fixed_parent.tree&&ns.requested.length===4&&ns.missing.length===4&&Object.keys(ns.leaves).length===0);
 for(const[id,node]of Object.entries(ns.nodes))ck("namespace.canonical."+id,node.sha===id&&!node.truncated&&G.treeHash(node.tree)===id);
 ck("namespace.no-author-ref-query",c.remote_branch_check==="ROOT_RESERVED_NO_AUTHOR_REF_REQUEST");
 ck("ownership.exact-retained",Object.keys(j("OwnershipPin")).length>0);
 ck("input.actual-map625",Object.keys(map).length===625&&ad.accepted_input.accepted_map_size===625&&eq(ad.accepted_input.actual_map,G.textPin(t.input_map)));
 ck("input.exact102-inventory",required.record_count===102&&Object.keys(required.records).length===102&&required.topological_order.length===102&&new Set(required.topological_order).size===102&&eq(ad.required102,G.textPin(t.required102)));
 const order=new Map(required.topological_order.map((x,n)=>[x,n]));
 for(const name of required.topological_order){
  const rec=required.records[name];
  ck("record."+name+".full-exact",eq(rec,map[name]));
  ck("record."+name+".source-object-bound",typeof rec.source_sha256==="string"&&/^[a-f0-9]{64}$/.test(rec.source_sha256)&&/^[a-f0-9]{64}$/.test(rec.object_sha256));
  for(const dep of rec.imports.filter(x=>x.startsWith("P196.")))ck("record."+name+".before."+dep,order.has(dep)&&order.get(dep)<order.get(name));
 }
 ck("input.family",eq(ad.helper_family,api.source_scope.accepted_family)&&eq(ad.helper_family,contract.accepted_input.helper_family)&&ad.helper_family[0]==="10d04259e9d39a12044dc69171236eac33c12ceb");
 ck("input.Crop-context-only",contract.accepted_input.Crop_context_only===true&&!Object.hasOwn(required.records,"P196.NeutralNineCap.EightBulkCropClock")&&Object.hasOwn(required.records,"P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"));
 ck("source.full-byte",eq(G.textPin(t.source),c.scope.source)&&eq(ad.source,c.scope.source));
 ck("source.exact-module-target",sp.target_order.length===1&&sp.target_order[0]===c.scope.module&&c.scope.target_count===1);
 const module=sp.modules[c.scope.module];ck("source.exact-plan-entry",module.sha256===c.scope.source.sha256&&module.bytes===c.scope.source.bytes&&eq(module.endpoints,c.scope.public_endpoints));
 ck("source.exact-endpoint-count",sa.public_types.length===3&&eq(sa.public_types.map(x=>x.name),c.scope.public_endpoints)&&eq(api.source_scope.public_types,sa.public_types));
 for(const [n,p]of sa.public_types.entries()){
  ck("source.public."+n+".span",t.source.slice(p.start_utf16,p.type_end_utf16)===p.type&&eq(G.textPin(p.type),p.type_pin));
  ck("source.public."+n+".body",eq(G.textPin(t.source.slice(p.start_utf16,p.end_utf16)),p.definition_pin));
  ck("source.public."+n+".same-return",p.type.includes("0<k")&&p.type.includes("ReturningRightCaps (304*k) R"));
 }
 ck("source.success-does-not-admit",c.scope.status==="SUCCESSFUL_NATIVE_WORKFLOW_PENDING_ORIGINAL_SEMANTIC_ADMISSION"&&c.scope.actual_native_admission===null&&c.scope.new_kernel_credit===0&&terminal.diagnosis.actual_root_admission===null);
 ck("source.review-reused",j("source_peer").source?.git_blob===c.scope.source.git_blob||t.source_peer.includes(c.scope.source.git_blob));
 ck("producer.packet-current",j("producer_packet").selected_controls.workflow.git_blob===G.textPin(t.producer_workflow).git_blob&&j("producer_packet").source.git_blob===c.scope.source.git_blob);
 ck("producer.outer-source-input",outer.proof.target_count===1&&outer.proof.endpoint_count===3&&outer.proof.accepted_input_pairs===625&&outer.proof.plan_sha256===G.textPin(t.source_plan).sha256&&eq(outer.scope.actual_input_map,G.textPin(t.input_map)));
 ck("producer.source-plan-distinct-from-input-plan",outer.proof.plan_sha256!==outer.scope.actual_input_plan.sha256);
 ck("collector.no-semantic-acceptance",contract.new_theorem_admission===null&&contract.new_runtime_map===null&&contract.result_tree===null&&contract.result_receipt===null&&contract.original_requests_by_author===0);
 ck("collector.author-actions-zero",Object.values(contract.actions).every(x=>x===0));
 ck("collector.two-runtime-paths",j("checkout").exact_runtime_paths===2&&eq(j("checkout").paths.map(x=>x.path).sort(),contract.runtime_paths.slice().sort()));
 ck("collector.limits-equal",eq(api.unchanged_resource_limits,contract.resource_limits));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.e8-heads-source03-seam625-native03-first-result-collector-static.v1",status:failed.length?"FAIL":"PASS",checks,summary:{passed:checks.length-failed.length,failed:failed.length,total:checks.length},no_Python_execution:true,no_Lean_execution:true,no_original_requests:true,no_ref_writes:true};
})
