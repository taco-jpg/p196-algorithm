function(x){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource")),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const c=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const pin=(name,s,p)=>{const a=G.textPin(s);c(name+" git_blob",a.git_blob===p.git_blob);c(name+" sha256",a.sha256===p.sha256);c(name+" bytes",a.bytes===p.bytes);};
 for(const [name,old,current,inv] of [["publisher",x.oldPublisher,x.publisher,x.inverse.publisher],["workflow",x.oldWorkflow,x.workflow,x.inverse.workflow]]){
  pin(name+" baseline",old,inv.before);pin(name+" current",current,inv.after);
  let z=old,total=0;
  for(const [i,g] of inv.groups.entries()){
   pin(name+" stage before "+i,z,g.stage_before);
   c(name+" exact replacement multiplicity "+i,z.split(g.before).length-1===g.count);
   z=z.split(g.before).join(g.after);total+=g.count;
   pin(name+" stage after "+i,z,g.stage_after);
  }
  c(name+" complete forward",z===current);
  for(const [i,g] of [...inv.groups].reverse().entries()){
   c(name+" reverse multiplicity "+i,z.split(g.after).length-1===g.count);
   z=z.split(g.after).join(g.before);
  }
  c(name+" complete inverse",z===old);
  c(name+" exact group count",inv.groups.length===(name==="publisher"?12:5));
  c(name+" fourteen changed regions",total===14);
 }
 const declarations=[...x.publisher.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>m[1]);
 c("complete top-level declaration inventory",eq(declarations,x.API.declarations.map(d=>d.name)));
 c("nine top-level declarations",declarations.length===9);
 const spans=[...x.API.declarations,...x.API.nested_functions,{name:"archive_loop",...x.API.archive_loop},{name:"entrypoint",...x.API.entrypoint}];
 for(const a of spans){
  for(const side of ["baseline","current"]){
   const s=side==="baseline"?x.oldPublisher:x.publisher,b=a[side];
   c(a.name+" "+side+" full source span",s.slice(b.start_utf16,b.end_utf16)===b.text);
   pin(a.name+" "+side+" span",b.text,b.pin);
  }
  c(a.name+" unchanged flag exact",a.unchanged===(a.baseline.text===a.current.text));
  if(a.name!=="main")c(a.name+" exact inherited body",a.baseline.text===a.current.text);
 }
 c("only main top-level body changes",eq(x.API.declarations.filter(d=>!d.unchanged).map(d=>d.name),["main"]));
 c("nested publishers unchanged",x.API.nested_functions.length===2&&x.API.nested_functions.every(a=>a.unchanged));
 const p=x.packet,producer=p.producer;
 c("fixed original head",producer.head==="4f9ec94187808208c8df71f95fa939350e5d35a4");
 c("fixed original run and job",producer.run===52180825476&&producer.job===161357617102);
 c("exact failed producer",producer.attempt===1&&producer.status==="completed"&&producer.conclusion==="failure");
 c("fresh producer metadata",x.producer.id===producer.run&&x.producer.head_sha===producer.head&&x.producer.head_branch===producer.branch&&x.producer.path===producer.workflow&&x.producer.run_attempt===1&&x.producer.status==="completed"&&x.producer.conclusion==="failure");
 c("two artifacts only",p.selected_originals.length===2&&x.artifacts.length===2);
 c("numeric order is receipt then data",p.selected_originals[0].id===18004409644&&p.selected_originals[1].id===18005811063&&p.selected_originals[0].id<p.selected_originals[1].id);
 for(const a of p.selected_originals){
  const b=x.artifacts.find(v=>v.id===a.id);
  c("original metadata "+a.id,!!b&&b.size_in_bytes===a.bytes&&b.digest==="sha256:"+a.sha256&&!b.expired&&b.workflow_run.id===producer.run&&b.workflow_run.head_sha===producer.head);
  c("original name "+a.id,b.name===a.name);
  c("root-reserved state "+a.id,a.state==="UNREQUESTED_ROOT_RESERVED");
  c("exact executable original literal "+a.id,x.publisher.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));
 }
 const exact=[
  ['run conclusion','assert original["status"] == "completed" and original["conclusion"] == "failure"'],
  ['job conclusion','assert jobs["jobs"][0]["conclusion"] == "failure"'],
  ['sole producer job','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB'],
  ['immutable POST restriction','assert path in ("/git/blobs", "/git/trees")'],
  ['first attempt','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
  ['one run only','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
  ['optimization rejected','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
  ['fixed repository','assert os.environ["GITHUB_REPOSITORY"] == REPO'],
  ['fixed branch','assert os.environ["GITHUB_REF_NAME"] == BRANCH'],
  ['fresh output','assert not out.exists()'],
  ['token detached from environment','TOKEN = os.environ.pop("GH_TOKEN")'],
  ['one CPU','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
  ['memory unchanged','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
  ['CPU unchanged','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
  ['internal wall unchanged','signal.setitimer(signal.ITIMER_REAL, 1200)'],
  ['byte archive first','STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"'],
  ['no recompression','"recompression": False'],
  ['all archives ordered','for aid in sorted(EXPECTED):'],
  ['guarded regular members','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
  ['no automatic retry','status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'],
  ['token cleared','finally:\n        TOKEN = None']
 ];
 for(const [name,s] of exact)c(name,x.publisher.includes(s));
 c("raw bytes flushed before opening ZIP",x.publisher.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<x.publisher.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 c("no native or subprocess invocation",!/\b(?:subprocess|exec|eval|compile)\s*[\.(]/.test(x.publisher));
 c("source prefix exact",x.publisher.includes('PREFIX = "'+p.output_prefix+'"'));
 c("collector branch exact",x.publisher.includes('BRANCH = "'+p.proposed_branch+'"'));
 c("collector workflow exact",x.publisher.includes('WORKFLOW = "'+p.workflow_path+'"'));
 const wf=[
  'branches: ['+p.proposed_branch+']',
  'timeout-minutes: 30',
  'persist-credentials: false',
  'cancel-in-progress: false',
  'sparse-checkout-cone-mode: false',
  "p.stat().st_size == "+p.current_publisher.bytes,
  "hashlib.sha256(p.read_bytes()).hexdigest() == '"+p.current_publisher.sha256+"'",
  'timeout --signal=TERM --kill-after=30s 1260s python3 ',
  "assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0",
  "assert r['output_tree']==r['current_tree']",
  'if: always()'
 ];
 for(const s of wf)c("workflow guard "+s,x.workflow.includes(s));
 const scope=p.exact_original_cohort;
 c("exact cohort three targets",scope.source_count===3&&scope.endpoint_count===5&&eq(scope.endpoint_counts,[1,2,2]));
 c("exact accepted map",scope.accepted_pairs===623&&scope.required_accepted_records===101&&scope.original_required===100&&scope.Crop_required===1);
 c("no accepted rebuild",scope.accepted_Crop_selected_for_compilation===false&&scope.all_other_accepted_proofs_recompiled===false&&scope.all_other_accepted_proofs_replayed===false);
 c("no semantic admission",scope.new_mathematical_acceptance===false&&x.custody.semantic_admission===null&&x.custody.output_tree===null);
 c("all original source declarations retained",x.prepared.collector_changes_to_mathematics===0);
 c("closed full author payloads",x.readbacks.length===39&&x.readbacks.reduce((s,a)=>s+a.bytes,0)===6545541);
 for(const a of x.readbacks)c("full ordinary readback "+a.path,/^[a-f0-9]{40}$/.test(a.git_blob)&&/^[a-f0-9]{64}$/.test(a.sha256)&&a.bytes>0);
 c("fresh complete whole",x.whole.failures.length===0&&x.whole.candidate==="7cf07012e2336d49ea9e520004782e58bae4ea41"&&x.whole.tree==="86ad8d4746d63111aa8d8ddc8133d23dfa13fa94"&&x.whole.parent==="3097a0f6ebec3bbe40757d7925af75cf35fb0d34"&&x.whole.additions.length===34&&x.whole.complete_nodes.length===10);
 c("unique runtime checkout",p.runtime_checkout_paths.length===1&&p.runtime_checkout_paths[0]===p.control_dir+"/publish_original_artifacts.py");
 return {schema:"p196.e8.corrected-three-native02.first-collector.independent-controls-checks.v1",status:"PASS",checks,check_count:checks.length,failed:checks.filter(a=>!a.pass),qualification:"Mechanical source/control/custody checks only, no mathematical or native proof acceptance.",actions:{compiler:0,proof:0,publisher:0,original:0,opaque_body:0,ref:0}};
}
