function verifyCompatible627Collector(i){
 const load=k=>k==="RootRecoveryUtilitiesSource"?i.utilities:k==="RootGitObjectIntegrityUtilitiesSource"?i.git_utilities:undefined;
 const H=eval(i.utilities),G=eval(i.git_utilities),checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const pin=(body,p,label)=>{const q=G.textPin(body);check(label+" Git identity",q.git_blob===(p.git_blob||p.git_blob_sha));check(label+" SHA256",q.sha256===p.sha256);check(label+" UTF8 bytes",q.bytes===p.bytes);};
 const c=i.config,p=i.publisher,w=i.workflow,bp=i.baseline_publisher,bw=i.baseline_workflow;
 pin(bp,c.baseline.publisher,"baseline publisher");pin(bw,c.baseline.workflow,"baseline workflow");
 pin(p,c.publisher,"current publisher");pin(w,c.workflow_source,"current workflow");
 pin(i.guard_text,c.ownlog_guard,"original custody guard");pin(i.terminal_text,c.terminal_metadata,"terminal metadata");
 function derive(source,changes,label){let body=source;for(const [n,x]of changes.entries()){const count=body.split(x.old).length-1;check(label+" exact replacement count "+n,count===x.count);body=body.split(x.old).join(x.new);}return body;}
 function inverse(source,changes){let body=source;for(const x of [...changes].reverse())body=body.split(x.new).join(x.old);return body;}
 check("complete forward publisher derivation",derive(bp,i.inverse.publisher.changes,"publisher")===p);
 check("complete reverse publisher identity",inverse(p,i.inverse.publisher.changes)===bp);
 check("complete forward workflow derivation",derive(bw,i.inverse.workflow.changes,"workflow")===w);
 check("complete reverse workflow identity",inverse(w,i.inverse.workflow.changes)===bw);
 check("only twelve publisher literal groups",i.inverse.publisher.changes.length===12);
 check("only five workflow literal groups",i.inverse.workflow.changes.length===5);
 check("logic guards and resource limits unchanged",i.inverse.changed_logic===0&&i.inverse.changed_guards===0&&i.inverse.changed_limits===0);
 const ds=i.api.declarations;
 check("complete declaration inventory",ds.length===12);
 for(const d of ds){check("unchanged full header "+d.name,d.header===d.baseline_header&&d.header_unchanged);pin(d.current_body,d.current_pin,"current declaration "+d.name);pin(d.baseline_body,d.baseline_pin,"baseline declaration "+d.name);check("complete declaration contained "+d.name,p.includes(d.current_body.trimEnd())&&bp.includes(d.baseline_body.trimEnd()));if(d.name!=="main")check("unchanged complete body "+d.name,d.current_body===d.baseline_body&&d.whole_body_unchanged);}
 check("only main has literal-specialized body",ds.filter(d=>!d.whole_body_unchanged).length===1&&ds.find(d=>!d.whole_body_unchanged).name==="main");
 check("full workflow interface",i.api.complete_workflow.current===w&&i.api.complete_workflow.baseline===bw);
 const expectedBlock="EXPECTED = {\n"+c.originals.map(a=>"    "+a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),").join("\n")+"\n}";
 check("exact two original artifact tuples",p.includes(expectedBlock));
 check("exact receipt then data request order",p.includes("for aid in ("+c.request_order.join(", ")+"):"));
 check("request order binds only current originals",eq(c.request_order,c.originals.map(a=>a.id)));
 check("incomplete artifact never selected",!p.includes(String(c.never_request.id))&&!w.includes(String(c.never_request.id))&&!c.request_order.includes(c.never_request.id));
 check("original run head job constants",p.includes("ORIGINAL_RUN = "+c.producer.run)&&p.includes("ORIGINAL_JOB = "+c.producer.job)&&p.includes("ORIGINAL_HEAD = "+JSON.stringify(c.producer.head)));
 check("collector branch workflow prefix constants",p.includes("BRANCH = "+JSON.stringify(c.branch))&&p.includes("WORKFLOW = "+JSON.stringify(c.workflow))&&p.includes("PREFIX = "+JSON.stringify(c.prefix)));
 check("original branch path guards",p.includes('assert original["head_branch"] == '+JSON.stringify(c.producer.branch))&&p.includes('assert original["path"] == '+JSON.stringify(c.producer.workflow)));
 for(const s of [
 'assert current["head_sha"] == STATE["publisher_commit"]',
 'assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW',
 'assert current["run_attempt"] == 1',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
 'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
 'assert original["status"] == "completed" and original["conclusion"] == "failure"',
 'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
 'assert jobs["jobs"][0]["conclusion"] == "failure"',
 'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
 'assert a["digest"] == "sha256:" + digest',
 'assert a["workflow_run"]["id"] == ORIGINAL_RUN',
 'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
 'assert path in ("/git/blobs", "/git/trees")',
 'assert method == "GET" and body is None',
 'TOKEN = os.environ.pop("GH_TOKEN")',
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
 'assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert os.environ["GITHUB_JOB"] == "preserve"',
 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
 'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
 'signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert 0 < len(infos) <= 10000',
 'assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
 'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
 'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
 'assert len(data) == size and sha(data) == digest',
 '"recompression": False',
 'STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"',
 'STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF", output_tree=tree,'
 ])check("retained exact guard "+s,p.includes(s)&&bp.includes(s));
 check("archive caps unchanged",p.includes("PART = 4 * 1024**2")&&p.includes("MAX_EXPANDED = 512 * 1024**2")&&p.includes("MAX_MEMBER = 64 * 1024**2")&&eq(c.limits,i.baseline_config.limits));
 check("original bytes and directory precede member reads",p.indexOf('record["status"] = "DOWNLOADED_ORIGINAL_BYTES"')<p.indexOf('raw = z.read(info)')&&p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf('assert sum(i.file_size for i in infos) <= MAX_EXPANDED')&&p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf('assert sum(i.file_size for i in infos) <= MAX_EXPANDED'));
 check("no proof subprocess shell or intake invocation",!/subprocess|os\.system|os\.popen|exec\(|eval\(/.test(p)&&i.api.call_surface.proof_or_intake_helpers.length===0);
 check("zero execution and publication authority counters retained",p.includes('"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0,')&&p.includes('"commit_writes": 0, "ref_writes": 0,'));
 check("fixed publisher hash and bytes in workflow",w.includes("assert p.stat().st_size == "+c.publisher.bytes)&&w.includes("'"+c.publisher.sha256+"'"));
 check("sole workflow branch guard",w.includes("branches: ["+c.branch+"]")&&w.includes("github.ref == 'refs/heads/"+c.branch+"'"));
 check("fixed workflow paths",w.includes("      - "+c.workflow)&&w.includes("      - "+c.control_path.slice(0,c.control_path.lastIndexOf("/"))+"/**"));
 check("only fixed publisher process invoked",w.includes("1260s python3 "+c.control_path)&&!/\blean\b|\blake\b|\.sh\b|workflow_dispatch/.test(w));
 for(const s of ["contents: write","actions: read","cancel-in-progress: false","timeout-minutes: 30","timeout-minutes: 22","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","if-no-files-found: error","retention-days: 90","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])check("retained workflow guard "+s,w.includes(s)&&bw.includes(s));
 const g=JSON.parse(i.guard_text),t=JSON.parse(i.terminal_text);
 check("current producer and terminal run exact",t.run.id===c.producer.run&&t.run.head_sha===c.producer.head&&t.run.status==="completed"&&t.run.conclusion==="failure"&&t.run.run_attempt===1);
 check("current terminal job exact",t.job.id===c.producer.job&&t.job.head_sha===c.producer.head&&t.job.status==="completed"&&t.job.conclusion==="failure"&&t.job.run_attempt===1);
 for(const a of c.originals){const x=t.artifacts.find(x=>x.id===a.id);check("original terminal artifact binding "+a.id,!!x&&x.size_in_bytes===a.bytes&&x.digest==="sha256:"+a.sha256&&x.name===a.name&&x.expired===false&&x.workflow_run.id===c.producer.run&&x.workflow_run.head_sha===c.producer.head);}
 check("current ownlog permanently consumed",g.ownlog.status==="CONSUMED_FOREVER"&&g.job===c.producer.job&&g.run===c.producer.run);
 check("original pair still Root exclusive",g.original_receipt.id===c.request_order[0]&&g.original_data.id===c.request_order[1]&&g.original_receipt.status==="UNREQUESTED_ROOT_EXCLUSIVE"&&g.original_data.status==="UNREQUESTED_ROOT_EXCLUSIVE");
 check("incomplete excluded by current authority",g.incomplete.id===c.never_request.id&&g.incomplete.status==="NEVER_REQUEST");
 check("same fixed Root188 author parent",c.parent==="cdff1a81a00b9943e93e02aaa8a01282e8e871b8"&&c.parent_tree==="a9c7080b38aa5316c97940e6da69294e39459ed9"&&g.first_collector.parent===c.parent);
 const x=i.root188_state.current_runtime.Q14.first_collector;
 check("executed baseline exact success",x.candidate===c.baseline.executed_candidate&&x.run===c.baseline.run&&x.job===c.baseline.job&&x.status==="SUCCESS");
 check("namespace has exact parent and five absent targets",i.namespace.observations.length===6&&i.namespace.observations[0].sha===c.parent&&i.namespace.observations[0].tree===c.parent_tree&&i.namespace.observations.slice(1).every(x=>x.status==="ABSENT_404"));
 const whole={};
 for(const kind of ["plain","raw"]){const z=i.logs[kind];check(kind+" exact three actual parts",z.index.parts.length===3&&z.parts.length===3&&z.index.whole_remote_object_not_created===true);for(let n=0;n<z.parts.length;n++)pin(z.parts[n].text,z.index.parts[n].pin,kind+" part "+n);whole[kind]=z.parts.map(x=>x.text).join("");pin(whole[kind],z.index.whole,kind+" computed whole");}
 check("raw ordinary parts reproduce exact original decoded log",JSON.parse(whole.raw).structuredContent.content===whole.plain);
 check("observed timeout mechanism only",whole.plain.includes('TimeoutError: Metadata phase wall limit')&&whole.plain.includes('"fixed-upper-seventh-common625-compose"')&&c.observed_failure.includes("3600s"));
 check("actual successor and proof credit remain null or zero",c.actual627===null&&c.source_execution===0&&c.proof_credit===0&&t.actual_compatible627===null);
 return{schema:"p196.compatible627.first-collector.static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"Source/metadata checks only; the accepted baseline proof evidence is reused and no Python, Lean, original artifact, log endpoint, ref, or runtime action is executed."};
}
