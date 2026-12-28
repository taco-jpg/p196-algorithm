function verifyFirstOriginalCollector(i,H,G,parse,derive){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(label,ok)=>checks.push({label,pass:!!ok});
 const c=i.generator_inputs.config,d=i.derived,v=i.inverse,api=i.api,t=i.terminal;
 ck("generator.exact",eq(derive(i.generator_inputs,G),d));
 for(const [label,actual,expected] of [["parent",i.parent,c.fixed_parent],["producer",i.producer_commit,{commit:c.producer.head,tree:c.producer.tree}],["baseline",i.baseline_commit,{commit:c.baseline.head,tree:c.baseline.tree}]])ck(label+".commit",actual.sha===expected.commit&&actual.tree.sha===expected.tree);
 for(const role of ["publisher","workflow"]){
  let s=i.generator_inputs.baseline[role];
  ck(role+".baseline",eq(G.textPin(s),v.baseline[role]));
  for(let n=0;n<v.groups[role].length;n++){
   const x=v.groups[role][n],positions=[];let at=-1;
   while((at=s.indexOf(x.before,at+1))>=0)positions.push(at);
   ck(role+".group."+n+".positions",eq(positions,x.positions_utf16)&&positions.length===x.count);
   ck(role+".group."+n+".before",eq(G.textPin(s),x.before_source));
   for(let k=positions.length-1;k>=0;k--)s=s.slice(0,positions[k])+x.after+s.slice(positions[k]+x.before.length);
   ck(role+".group."+n+".after",eq(G.textPin(s),x.after_source));
  }
  ck(role+".forward",s===d[role]&&eq(G.textPin(s),v.current[role]));
  for(let n=v.groups[role].length-1;n>=0;n--){
   const x=v.groups[role][n],positions=x.positions_utf16.map((p,k)=>p+k*(x.after.length-x.before.length));
   ck(role+".inverse."+n+".before",eq(G.textPin(s),x.after_source));
   for(let k=positions.length-1;k>=0;k--){const p=positions[k];ck(role+".inverse."+n+"."+k,s.slice(p,p+x.after.length)===x.after);s=s.slice(0,p)+x.before+s.slice(p+x.after.length);}
   ck(role+".inverse."+n+".after",eq(G.textPin(s),x.before_source));
  }
  ck(role+".inverse.exact",s===i.generator_inputs.baseline[role]);
 }
 ck("delta.counts",eq(v.group_counts,Object.fromEntries(["publisher","workflow"].map(role=>[role,{groups:v.groups[role].length,regions:v.groups[role].reduce((n,x)=>n+x.count,0)}]))));
 ck("delta.publisher.allowed",eq(v.groups.publisher.map(x=>x.label),["subject_description","collector_identity","producer_run","producer_job","producer_head","exact_original_archive_tuples","immutable_original_prefix","producer_branch","producer_workflow",...(c.producer.conclusion==="failure"?["exact_failed_producer","exact_failed_original_job"]:[]),...(c.archives[0].id>c.archives[1].id?["receipt_first_acquisition_only"]:[])]));
 ck("delta.workflow.allowed",eq(v.groups.workflow.map(x=>x.label),["subject_description","collector_identity","publisher_directory","publisher_byte_guard","publisher_digest_guard"]));
 const old=parse(i.generator_inputs.baseline.publisher,G),cur=parse(d.publisher,G);
 ck("API.count",old.length===11&&cur.length===11&&api.complete_declarations.length===11);
 for(let n=0;n<cur.length;n++){
  const a=old[n],b=cur[n],r=api.complete_declarations[n];
  ck("API."+b.name+".baseline",eq(a,r.baseline));ck("API."+b.name+".current",eq(b,r.current));
  ck("API."+b.name+".header",a.header===b.header&&r.headers_equal);
  ck("API."+b.name+".body",b.name==="main"?!r.complete_body_equal:(a.definition===b.definition&&r.complete_body_equal));
  ck("API."+b.name+".span",d.publisher.slice(b.start_utf16,b.end_utf16)===b.definition&&b.header_end_utf16<=b.end_utf16);
 }
 ck("API.summary",eq(api.declaration_summary,{definitions:11,unchanged_headers:11,unchanged_complete_bodies:10,changed_bodies:["main"]}));
 for(const role of ["baseline","current"]){const s=role==="baseline"?i.generator_inputs.baseline.publisher:d.publisher,r=api.complete_archive_loop[role];ck("archive."+role+".fullspan",s.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin));}
 ck("archive.unchanged_body",api.complete_archive_loop.baseline.text.slice(api.complete_archive_loop.baseline.text.indexOf("\n")+1)===api.complete_archive_loop.current.text.slice(api.complete_archive_loop.current.text.indexOf("\n")+1));
 ck("archive.receipt_first",c.archives.length===2&&c.archives[0].label==="original_upload_receipt"&&c.archives[1].label==="original_output"&&(c.archives[0].id>c.archives[1].id?d.publisher.includes("for aid in ["+c.archives.map(a=>a.id).join(", ")+"]:"):d.publisher.includes("for aid in sorted(EXPECTED):")));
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
 guards.forEach((s,n)=>ck("guard."+n,d.publisher.includes(s)&&i.generator_inputs.baseline.publisher.includes(s)));
 ck("producer.exact_conclusion_guard",d.publisher.includes('original["status"] == "completed" and original["conclusion"] == "'+c.producer.conclusion+'"')&&d.publisher.includes('jobs["jobs"][0]["conclusion"] == "'+c.producer.conclusion+'"'));
 ck("archive.preserve_before_extract",d.publisher.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<d.publisher.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 const wg=["permissions:\n  contents: write\n  actions: read","cancel-in-progress: false","timeout-minutes: 30","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout --signal=TERM --kill-after=30s 1260s","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 wg.forEach((s,n)=>ck("workflow.guard."+n,d.workflow.includes(s)&&i.generator_inputs.baseline.workflow.includes(s)));
 ck("workflow.publisher_size",d.workflow.includes("assert p.stat().st_size == "+d.pins.publisher.bytes));
 ck("workflow.publisher_digest",d.workflow.includes("'"+d.pins.publisher.sha256+"'"));
 ck("workflow.sparse_exact",d.workflow.match(/sparse-checkout: \|\n\s+([^\n]+)\n\s+sparse-checkout-cone-mode: false/)?.[1]==="/"+c.control_directory+"/publish_original_artifacts.py");
 for(const [k,x]of Object.entries({id:c.producer.run,head_sha:c.producer.head,head_branch:c.producer.branch,path:c.producer.workflow,run_attempt:1,status:"completed",conclusion:c.producer.conclusion}))ck("terminal."+k,t.producer_run[k]===x);
 const j=t.producer_jobs.jobs[0];
 ck("terminal.job",t.producer_jobs.jobs.length===1&&j.id===c.producer.job&&j.conclusion===c.producer.conclusion&&j.status==="completed");
 for(const x of i.critical_steps)ck("terminal.step."+x.name,j.steps.some(s=>s.name===x.name&&s.conclusion===x.conclusion&&s.status==="completed"));
 for(let n=0;n<c.archives.length;n++){
  const a=c.archives[n],s=t.selected[n],m=t.artifact_metadata.artifacts.find(x=>x.id===a.id);
  ck("original."+n+".exactselection",eq(a,s));ck("original."+n+".unrequested",s.state==="UNREQUESTED_ROOT_EXCLUSIVE");
  ck("original."+n+".metadata",m.size_in_bytes===a.bytes&&m.digest==="sha256:"+a.sha256&&!m.expired&&m.workflow_run.id===c.producer.run&&m.workflow_run.head_sha===c.producer.head);
  ck("original."+n+".literal",d.publisher.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));
  ck("original."+n+".name",i.producer_workflow.includes("name: "+a.name.replace("-"+c.producer.run+"-1","-${{ github.run_id }}-${{ github.run_attempt }}")));
 }
 ck("ownlog.consumed",t.ownlog_status==="CONSUMED_FOREVER"&&i.contract.producer_ownlog==="CONSUMED_FOREVER");
 ck("ownlog.savedidentity",eq(G.textPin(i.ownlog),t.ownlog));
 ck("diagnostic.qualification",i.diagnostic_assertions.length>0&&i.diagnostic_assertions.every(s=>i.ownlog.includes(s)));
 const r=api.producer_receipt_contract;
 ck("receipt.exactspan",i.producer_workflow.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin));
 ck("receipt.complete_producer_workflow",r.start_utf16===0&&r.end_utf16===i.producer_workflow.length&&r.text===i.producer_workflow);
 for(const s of ["ACTUAL_ARTIFACT_ID","ACTUAL_ARTIFACT_DIGEST"])ck("receipt.field."+s,r.text.includes(s));
 const bound=[
 ["baseline",i.baseline_binding,{"research/ci/e8_seventh_carry625_native02_first_result_collector01_v1/publish_original_artifacts.py":c.baseline.publisher.git_blob,".github/workflows/research-e8-seventh-carry625-native02-first-result-collector01.yml":c.baseline.workflow.git_blob}],
 ["producer",i.producer_binding,{[c.producer.workflow]:G.textPin(i.producer_workflow).git_blob}]];
 for(const [role,binding,expected]of bound){
  ck(role+".binding.complete",binding.missing.length===0);
  for(const[p,sha]of Object.entries(expected))ck(role+".binding."+p,binding.leaves[p]?.sha===sha&&binding.leaves[p]?.mode==="100644");
  for(const[sha,node]of Object.entries(binding.nodes))ck(role+".tree."+sha,node.sha===sha&&!node.truncated&&G.treeHash(node.tree)===sha);
 }
 ck("scope.no_kernel_credit",c.scope.kernel_credit===0&&["UNCOMPILED_SOURCE_PREPARATION_FAILURE","ACCEPTED_PROOF_METADATA_INTAKE_FAILURE"].includes(c.scope.status));
 ck("scope.no_result_claim",i.contract.new_theorem_admission===null&&i.contract.new_runtime_map===null&&i.contract.result_tree===null&&i.contract.original_requests_by_author===0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.first-original-collector-static.v2",status:failed.length?"FAIL":"PASS",checks,summary:{passed:checks.length-failed.length,failed:failed.length,total:checks.length},no_Lean_execution:true,no_original_requests:true,no_ref_writes:true};
}
