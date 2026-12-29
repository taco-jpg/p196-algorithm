function verifyLateThreeCollector(i){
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
 check("no incomplete artifact in current selection",c.incomplete_artifact===null&&c.originals.length===2&&c.request_order.length===2);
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
 const job=t.jobs.jobs[0];check("current terminal job exact",t.jobs.jobs.length===1&&job.id===c.producer.job&&job.head_sha===c.producer.head&&job.status==="completed"&&job.conclusion==="failure"&&job.run_attempt===1);
 for(const a of c.originals){const x=t.artifacts.artifacts.find(x=>x.id===a.id);check("original terminal artifact binding "+a.id,!!x&&x.size_in_bytes===a.bytes&&x.digest==="sha256:"+a.sha256&&x.name===a.name&&x.expired===false&&x.workflow_run.id===c.producer.run&&x.workflow_run.head_sha===c.producer.head);}
 check("current ownlog permanently consumed",g.ownlog.state==="CONSUMED_FOREVER"&&g.ownlog.retry==="NEVER"&&g.job_id===c.producer.job&&g.run_id===c.producer.run&&g.producer===c.producer.head);
 check("original pair still Root exclusive",g.original_receipt.id===c.request_order[0]&&g.original_data.id===c.request_order[1]&&g.original_receipt.state==="UNREQUESTED_ROOT_EXCLUSIVE"&&g.original_data.state==="UNREQUESTED_ROOT_EXCLUSIVE");
 check("only two original artifacts in terminal metadata",t.artifacts.artifacts.length===2&&t.original_request_state==="UNREQUESTED_ROOT_EXCLUSIVE"&&c.incomplete_artifact===null);
 check("same fixed Root189 author parent",c.parent==="acd18cc91edc9e09fc7e7cd4e05042ffa2de23c8"&&c.parent_tree==="ac260850ad4cfbeffcf613733ebd9d86e5639c40");
 const x=i.root188_state.current_runtime.Q14.first_collector;
 check("executed baseline exact success",x.candidate===c.baseline.executed_candidate&&x.run===c.baseline.run&&x.job===c.baseline.job&&x.status==="SUCCESS");
 check("namespace has exact parent and five absent targets",i.namespace.observations.length===6&&i.namespace.observations[0].sha===c.parent&&i.namespace.observations[0].tree===c.parent_tree&&i.namespace.observations.slice(1).every(x=>x.status==="ABSENT_404"));
 const whole={};
 for(const kind of ["plain","raw"]){const z=i.logs[kind],idx=g.ownlog[kind];check(kind+" exact actual single part",idx.parts.length===1&&idx.whole_remote_object_not_created===false&&idx.whole_is_exact_single_part===true);pin(z.text,z.pin,kind+" remote saved original");pin(z.text,idx.parts[0].pin,kind+" authority saved part");pin(z.text,idx.whole,kind+" authority exact whole");whole[kind]=z.text;}
 check("raw ordinary saved body reproduces exact original decoded log",JSON.parse(whole.raw).structuredContent.content===whole.plain);
 pin(i.failure_observations_text,i.failure_observations_pin,"saved failure observations");
 const d=JSON.parse(i.failure_observations_text),s=d.strict_build;
 check("observed strict target exact",s.module==="P196.NeutralNineCap.EightBulkLateTerminalBoundary"&&s.stage==="strict-build-0"&&s.stage_status==="failed"&&s.exit_code===1);
 check("failure completed within unchanged strict bound",s.wall_timeout===false&&s.wall_limit_seconds===1210&&s.cpu_limit_seconds===1200&&s.seconds===3.587291667000045);
 check("complete digest-checked original strict log observed",s.actual_log_digest_checked===true&&s.display==="EXACT_COMPLETE_ORIGINAL_LOG_BYTES"&&s.displayed_bytes===8416&&s.observed_log_bytes===8416&&s.recorded_log_sha256==="3b8c486c14222540fc365eef33fd40f36d3219cb3bbb52fa7201406dddeaf59e");
 check("failed exact Boundary source digest",s.source_sha256==="e83dcc9869cdcbb757652f48f34e55a390596f4c53db2c347d9ed11ef7ca43df");
 check("saved ownlog contains strict observation exactly",whole.plain.includes(JSON.stringify(s))||whole.plain.split("\n").some(line=>{try{return eq(JSON.parse(line.replace(/^\S+Z /,"")),s);}catch{return false;}}));
 check("observed arithmetic and parser failures",whole.plain.includes("EightBulkLateTerminalBoundary.lean:78:2: error: omega")&&whole.plain.includes("EightBulkLateTerminalBoundary.lean:110:2: error: omega")&&whole.plain.includes("EightBulkLateTerminalBoundary.lean:333:19: error: unexpected identifier"));
 check("all six exact diagnostic error lines retained",d.error_lines.length===6&&d.error_lines.every(line=>whole.plain.includes(line)));
 check("failed elaboration is not accepted",whole.plain.includes("sorryAx")&&g.accepted_endpoints===0&&g.replay==="NOT_REACHED"&&c.failed_elaboration_is_accepted===false&&c.replay==="NOT_REACHED"&&d.replay==="NOT_REACHED");
 check("LOCAL frozen source and plan retained only as metadata",c.local_source_freeze.kind==="LOCAL_METADATA_ONLY_NEVER_FETCH_COMMIT_TREE"&&c.local_source_freeze.commit===d.diagnostic.source_commit&&c.local_source_freeze.plan_sha256===d.diagnostic.source_plan_sha256&&d.diagnostic.source_commit==="0cb4d632ebf9d52ca814d61a4e54f12697a80f9b"&&d.diagnostic.source_plan_sha256==="6559d684cdaae484664749550d4fd837d39cc01af08bd1f2c509dc0a8d7412ba");
 check("original diagnosis claims no acceptance",d.diagnostic.diagnostic==="ORIGINAL_FAILURE_LOG_DISPLAY_ONLY_NO_ACCEPTANCE"&&d.diagnostic.master_status==="failed"&&d.accepted_new_endpoints===0&&d.original_requests===0&&d.ownlog_requests===0&&d.opaque_reads===0);
 check("new endpoint and proof credit remain zero",c.accepted_new_endpoints===0&&c.source_execution===0&&c.proof_credit===0&&t.accepted_endpoints===0);
 return{schema:"p196.late-three-native01.first-collector.static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"Source/metadata checks only; the accepted baseline proof evidence is reused and no Python, Lean, original artifact, log endpoint, ref, or runtime action is executed."};
}