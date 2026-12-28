function verify(input,bodies,G){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error("FAIL "+id);}
 function get(p){const s=bodies[p.git_blob];check("body "+p.git_blob,typeof s==="string");check("complete pin "+p.git_blob,same(G.textPin(s),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}));return s;}
 const old=get(input.baseline.publisher),src=get(input.current.publisher),oldwf=get(input.baseline.workflow),wf=get(input.current.workflow);
 const inv=JSON.parse(get(input.inverse)),api=JSON.parse(get(input.api)),contract=JSON.parse(get(input.contract)),cfg=input.config;
 function inverse(label,before,after,groups){let f=before;for(const [gi,g]of groups.entries()){check(label+" before "+gi,same(G.textPin(f),g.before_pin));let end=-1;for(const [ri,r]of g.regions.entries()){check(label+" ordered "+gi+"/"+ri,r.start_utf16>=end);end=r.end_utf16;check(label+" exact old "+gi+"/"+ri,f.slice(r.start_utf16,r.end_utf16)===r.before);check(label+" old literal pin "+gi+"/"+ri,same(G.textPin(r.before),r.before_pin));check(label+" new literal pin "+gi+"/"+ri,same(G.textPin(r.after),r.after_pin));}for(const r of [...g.regions].reverse())f=f.slice(0,r.start_utf16)+r.after+f.slice(r.end_utf16);check(label+" after "+gi,same(G.textPin(f),g.after_pin));}check(label+" complete forward",f===after);let r=after;for(const [gi,g]of [...groups].reverse().entries()){check(label+" inverse current "+gi,same(G.textPin(r),g.after_pin));let offset=0;const rs=g.regions.map(x=>{const start=x.start_utf16+offset;offset+=x.after.length-x.before.length;return{...x,start,end:start+x.after.length};});for(const x of rs.reverse()){check(label+" inverse slice "+gi+"/"+x.start,r.slice(x.start,x.end)===x.after);r=r.slice(0,x.start)+x.before+r.slice(x.end);}check(label+" inverse prior "+gi,same(G.textPin(r),g.before_pin));}check(label+" complete inverse",r===before);}
 inverse("publisher",old,src,inv.source.groups);inverse("workflow",oldwf,wf,inv.workflow.groups);
 check("nine source groups",inv.source.groups.length===9);check("five workflow groups",inv.workflow.groups.length===5);
 for(const d of [...api.classes,...api.declarations,...api.nested_declarations]){
  for(const side of ["before","after"]){const p=d[side],text=side==="before"?old:src;check("whole span "+d.name+side,text.slice(p.start_utf16,p.end_utf16)===p.text);check("whole span pin "+d.name+side,same(G.textPin(p.text),p.pin));check("header contained "+d.name+side,p.start_utf16<=p.header_start_utf16&&p.header_start_utf16<p.header_end_utf16&&p.header_end_utf16<=p.end_utf16);check("header slice "+d.name+side,text.slice(p.header_start_utf16,p.header_end_utf16)===p.header);check("header pin "+d.name+side,same(G.textPin(p.header),p.header_pin));}
  check("same signature "+d.name,d.before.header===d.after.header);if(d.name!=="main")check("same complete generic "+d.name,d.before.text===d.after.text);
 }
 check("eight generic declarations",api.classes.length+api.declarations.filter(d=>d.name!=="main").length===8);check("two nested declarations",api.nested_declarations.length===2);
 const loop=api.archive_loop;check("baseline whole loop span",old.slice(loop.before.start_utf16,loop.before.end_utf16)===loop.before.text);check("current whole loop span",src.slice(loop.after.start_utf16,loop.after.end_utf16)===loop.after.text);check("whole archive body unchanged",loop.before.text===loop.after.text);check("archive body pin",same(G.textPin(loop.after.text),loop.after.pin));
 const constants={REPO:"taco-jpg/p196-algorithm",BRANCH:cfg.branch,WORKFLOW:cfg.workflow_path,ORIGINAL_RUN:cfg.run,ORIGINAL_JOB:cfg.job,ORIGINAL_HEAD:cfg.head,PREFIX:cfg.output_prefix};
 for(const [name,value]of Object.entries(constants))check("fixed "+name,src.split(name+" = "+JSON.stringify(value)+"\n").length===2);
 const rows=[...src.matchAll(/^    (\d+): \((\d+), "([a-f0-9]{64})", "(original_output|original_upload_receipt)"\),$/gm)].map(m=>({id:Number(m[1]),bytes:Number(m[2]),sha256:m[3],label:m[4]}));
 check("two selected artifacts",rows.length===2);for(const [role,label]of [["receipt","original_upload_receipt"],["data","original_output"]])check("fixed "+role+" tuple",same(rows.find(x=>x.label===label),{...cfg[role],label}));
 check("fixed receipt-first selector",src.includes("        for aid in ("+cfg.receipt.id+", "+cfg.data.id+"):"));check("no sorted selector",!src.includes("for aid in sorted(EXPECTED)"));check("distinct exhaustive pair",cfg.receipt.id!==cfg.data.id&&rows.every(x=>[cfg.receipt.id,cfg.data.id].includes(x.id)));
 const guards=[
 'assert os.environ["GITHUB_REPOSITORY"] == REPO','assert os.environ["GITHUB_REF_NAME"] == BRANCH','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"',
 'assert current["head_sha"] == STATE["publisher_commit"]','assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW','assert current["run_attempt"] == 1','assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1','assert original["status"] == "completed" and original["conclusion"] == "success"',
 'assert original["head_branch"] == "research/'+cfg.producer_slug+'"','assert original["path"] == ".github/workflows/research-'+cfg.producer_slug+'.yml"',
 'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB','assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert path in ("/git/blobs", "/git/trees")','assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) == size and sha(data) == digest','assert not out.exists()',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'if pending_bytes >= 1000000 or len(pending) >= 150: flush()','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'];
 guards.forEach((s,i)=>check("unchanged publisher guard "+i,src.includes(s)));
 check("raw archive precedes members",src.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<src.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 const wg=["branches: ["+cfg.branch+"]","group: "+cfg.slug+"-exclusive","cancel-in-progress: false","github.ref == 'refs/heads/"+cfg.branch+"'","timeout-minutes: 30","timeout-minutes: 22","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","assert p.stat().st_size == "+G.textPin(src).bytes,"assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+G.textPin(src).sha256+"'","timeout --signal=TERM --kill-after=30s 1260s python3 "+cfg.control_root+"/publish_original_artifacts.py","if: always()","if-no-files-found: error","retention-days: 90",'test "$PUBLISH_OUTCOME" = success','test "$RECEIPT_OUTCOME" = success',"assert r['status']=='IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF'","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 wg.forEach((s,i)=>check("unchanged workflow gate "+i,wf.includes(s)));
 check("exact sole runtime checkout",wf.split("sparse-checkout: |\n")[1].split("sparse-checkout-cone-mode")[0].trim()==="/"+cfg.control_root+"/publish_original_artifacts.py");
 const term=JSON.parse(get(input.terminal)),run=term.run,job=term.jobs.jobs;
 for(const [key,value]of Object.entries({id:cfg.run,head_sha:cfg.head,head_branch:"research/"+cfg.producer_slug,path:".github/workflows/research-"+cfg.producer_slug+".yml",run_attempt:1,status:"completed",conclusion:"success"}))check("saved terminal "+key,run[key]===value);
 check("one saved producer job",job.length===1&&job[0].id===cfg.job&&job[0].run_id===cfg.run&&job[0].conclusion==="success");
 check("only exact selected original pair",term.artifacts.artifacts.length===2);
 for(const role of ["receipt","data"]){const p=cfg[role],a=term.artifacts.artifacts.find(x=>x.id===p.id);check("saved artifact "+role,!!a&&a.size_in_bytes===p.bytes&&a.digest==="sha256:"+p.sha256&&!a.expired&&a.workflow_run.id===cfg.run&&a.workflow_run.head_sha===cfg.head);const name=cfg.producer_slug+(role==="receipt"?"-receipt":"")+"-"+cfg.run+"-1";check("saved artifact name "+role,a.name===name);}
 const pwf=get(input.producer_workflow);check("deployed producer workflow subject",pwf.includes("branches: [research/"+cfg.producer_slug+"]"));check("producer receipt literal status",pwf.includes("status='"+input.expected_producer_status+"'")&&pwf.includes("['status']=='"+input.expected_producer_status+"'"));
 ["original_accepted_proofs_retried=False","proof_actions=0","runtime_downloads=0","original_intake_main_calls=0","new_targets_uncompiled=True","new_acceptance_claimed=False"].forEach(s=>check("producer emitted source-only "+s,pwf.includes(s)));
 const binding=JSON.parse(get(input.executed_bindings));
 for(const [role,p]of Object.entries(binding.paths)){for(const n of p.nodes)check("canonical binding "+role+"/"+n.path,G.treeHash(n.entries)===n.sha);}
 check("parent commit/tree",binding.commits.parent.sha===contract.fixed_parent.commit&&binding.commits.parent.tree.sha===contract.fixed_parent.tree);
 check("deployed baseline commit/tree",binding.commits.baseline.sha===contract.executed_baseline.head&&binding.commits.baseline.tree.sha===contract.executed_baseline.tree);
 const prod=binding.commits[cfg.key];check("deployed producer commit/tree",prod.sha===cfg.head&&prod.tree.sha===cfg.tree);
 const bl=Object.values(binding.paths.baseline.resolved);check("deployed baseline source",bl.some(x=>x.sha===input.baseline.publisher.git_blob)&&bl.some(x=>x.sha===input.baseline.workflow.git_blob));
 check("deployed producer source",Object.values(binding.paths[cfg.key].resolved).some(x=>x.sha===input.producer_workflow.git_blob));
 check("new control/output paths absent",Object.values(binding.paths.parent.resolved).every(x=>x===null));
 const desc=JSON.parse(get(input.descriptor)),required=JSON.parse(get(input.required_records));
 check("exact LEFT required-record schema",required.schema==="p196.e8.left-actual624-required101.v1");
 const names=Object.keys(required.records);check("exact required count",names.length===contract.expected_scope.required_accepted_dependencies&&new Set(required.topological_order).size===names.length);
 check("same complete required names",same([...required.topological_order].sort(),names.sort()));
 for(const name of required.topological_order){const r=required.records[name];check("full retained accepted record "+name,typeof r.source==="string"&&/^[a-f0-9]{64}$/.test(r.source_sha256)&&typeof r.object==="string"&&/^[a-f0-9]{64}$/.test(r.object_sha256)&&Array.isArray(r.imports)&&typeof r.provenance==="object");}
 const orderIndex=Object.fromEntries(required.topological_order.map((n,i)=>[n,i]));
 for(const name of required.topological_order)for(const dep of required.records[name].imports)if(Object.hasOwn(required.records,dep))check("dependency before consumer "+dep+" -> "+name,orderIndex[dep]<orderIndex[name]);
 check("exact target order",same(desc.targets.map(t=>t.module),contract.expected_scope.target_order));
 check("exact endpoint count vector",same(desc.targets.map(t=>t.endpoints.length),contract.expected_scope.endpoint_counts));
 check("same-cohort edge preserved",same(desc.scope.same_cohort_imports,contract.expected_scope.pending_same_cohort_imports));
 check("target count",desc.targets.length===contract.expected_scope.new_target_count);
 check("endpoint count",desc.targets.reduce((n,t)=>n+t.endpoints.length,0)===contract.expected_scope.new_endpoint_count);
 for(const t of desc.targets){const source=get(input.sources.find(p=>p.git_blob===t.git_blob));check("target source exact",G.textPin(source).sha256===t.sha256&&G.textPin(source).bytes===t.bytes);for(const e of t.intended_types){check("full unchanged expected public type "+e.endpoint,source.includes(e.source_header)&&same(G.textPin(e.source_header),e.statement_pin));}}
 check("permanent consumed producer log",contract.producer_log.status==="CONSUMED_FOREVER");
 check("no actual source inference",Object.values(contract.actual_source).every(x=>x===null)&&contract.actual_native_result===null);
 check("root-only activation and originals",contract.root_exclusive_activation&&contract.original_acquisitions_by_author===0);
 check("no kernel admission by collector",contract.source_semantic_admission_by_collector===false&&contract.new_accepted_endpoints===0);
 return{schema:"p196.seam-heads-exact-source-collector.static-checks.v3",status:"PASS_SOURCE_CONTROL_AND_BINDING_ONLY",checks,pass_count:checks.length,fail_count:0,source_proof_review_reused:true,compiler_calls:0,original_acquisitions:0,candidate_whole:"SEPARATE_REQUIRED"};
}
