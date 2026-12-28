function verifyPostLateCollector(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ok(n,t,d){if(!t)throw Error(n);checks.push({check:n,result:"PASS",detail:d});}
 const {handoff:h,packet:P,manifest:M,custody:U,API:A,derivation:D,config:C,contract:K,terminal:T,bodies:B}=X;
 const pin=r=>({git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}),p=B[P.publisher.git_blob],w=B[P.workflow_pin.git_blob],bp=B[D.publisher.baseline.git_blob],bw=B[D.workflow.baseline.git_blob];
 for(const r of M.payloads)ok("complete ordinary author payload "+r.path,typeof B[r.git_blob]==="string"&&eq(G.textPin(B[r.git_blob]),pin(r)),pin(r));
 ok("23 complete primary payloads",M.payload_count===23&&M.payloads.length===23&&M.payload_bytes===835306&&M.payloads.reduce((s,r)=>s+r.bytes,0)===835306,{count:23,bytes:835306});
 ok("exact handoff controls",eq(P.publisher,h.publisher)&&eq(P.workflow_pin,h.workflow_pin)&&eq(P.config,h.config)&&eq(P.derivation,h.derivation)&&eq(P.API,h.API),{publisher:P.publisher,workflow:P.workflow_pin});
 for(const[role,s,t,n]of [["publisher",bp,p,10],["workflow",bw,w,5]]){
  const d=D[role];ok(role+" exact old and new full pins",eq(G.textPin(s),d.baseline)&&eq(G.textPin(t),d.current),{baseline:d.baseline,current:d.current});
  ok(role+" exact derivative group count",d.groups.length===n,{groups:n});
  let z=s;
  for(const[i,g]of d.groups.entries()){
   ok(role+" derivative input "+i,eq(G.textPin(z),g.input),g.input);
   ok(role+" replacement multiplicity "+i,g.before!==""&&z.split(g.before).length-1===g.occurrences,{label:g.label,occurrences:g.occurrences});
   z=z.split(g.before).join(g.after);ok(role+" derivative output "+i,eq(G.textPin(z),g.output),g.output);
  }
  ok(role+" complete forward exact",z===t,{bytes:G.textPin(z).bytes});
  for(const[i,g]of d.groups.slice().reverse().entries()){
   ok(role+" reverse multiplicity "+i,g.after!==""&&z.split(g.after).length-1===g.occurrences,{label:g.label});
   z=z.split(g.after).join(g.before);
  }
  ok(role+" complete reverse exact",z===s,{bytes:G.textPin(z).bytes});
 }
 function scan(s){
  const lines=s.split("\n"),out=[];
  for(let i=0;i<lines.length;i++){
   const m=/^( *)def ([A-Za-z_]\w*)\(.*\):$/.exec(lines[i]);if(!m)continue;
   const indent=m[1].length;let j=i+1;
   while(j<lines.length){if(lines[j].trim()&&/^ */.exec(lines[j])[0].length<=indent)break;j++;}
   const body=lines.slice(i,j).join("\n")+"\n";
   out.push({name:m[2],indent,start_line:i+1,end_line:j,header:lines[i],body,pin:G.textPin(body)});
  }
  return out;
 }
 const old=scan(bp),cur=scan(p),names=["redirect_request","sha","git_blob","save","stop","request","upload_blob","download","main","flush","add"],declarations=[];
 ok("exact eleven callable names",eq(old.map(x=>x.name),names)&&eq(cur.map(x=>x.name),names),{names});
 for(let i=0;i<names.length;i++){
  const a=A.declarations[i],b=old[i],c=cur[i],same=b.body===c.body;
  ok("complete API old declaration "+names[i],eq(a.before,b),{header:b.header,pin:b.pin,start_line:b.start_line,end_line:b.end_line});
  ok("complete API current declaration "+names[i],eq(a.after,c),{header:c.header,pin:c.pin,start_line:c.start_line,end_line:c.end_line});
  ok("exact unchanged callable header "+names[i],b.header===c.header,{header:c.header});
  ok("whole body status "+names[i],same===(names[i]!=="main")&&a.complete_body_unchanged===same,{unchanged:same});
  declarations.push({name:names[i],before:b,after:c,complete_body_unchanged:same});
 }
 ok("API complete summary exact",A.signature_count===11&&A.unchanged_bodies===10&&A.nested_flush_and_add_unchanged===true,{headers:11,unchanged_bodies:10});
 let normalized=old.find(x=>x.name==="main").body;const mainGroups=[];
 for(const g of D.publisher.groups){const n=normalized.split(g.before).length-1;if(n){mainGroups.push({label:g.label,occurrences:n});normalized=normalized.split(g.before).join(g.after);}}
 ok("main differs only by fixed identity and failure predicates",normalized===cur.find(x=>x.name==="main").body&&eq(mainGroups.map(x=>x.label),["collector identity","producer workflow identity","exact observed producer failure","exact observed job failure"]),mainGroups);
 const start="        for aid in sorted(EXPECTED):",end="\n        flush()\n        STATE.update(status=";
 function span(s){const i=s.indexOf(start),j=s.indexOf(end,i);if(i<0||j<i)throw Error("archive span");return s.slice(i,j);}
 ok("complete archive loop byte-exact",span(bp)===span(p),G.textPin(span(p)));
 const dict=/EXPECTED = \{([\s\S]*?)\n\}/.exec(p)[1],actual=[...dict.matchAll(/^\s+(\d+): \((\d+), "([a-f0-9]{64})", "([^"]+)"\),$/gm)].map(x=>({id:Number(x[1]),bytes:Number(x[2]),sha256:x[3],label:x[4]}));
 const expected=[{...C.receipt,label:"original_upload_receipt"},{...C.data,label:"original_output"}];
 ok("exact two original artifact allowlist",eq(actual,expected)&&eq(K.originals,expected)&&eq(h.originals,expected.map(({label,...r})=>r))&&eq(P.originals,h.originals),{originals:expected});
 const order=actual.map(x=>x.id).sort((a,b)=>a-b);
 ok("receipt first by unchanged sorted order",eq(order,[18023597685,18024470949])&&eq(K.download_order,order)&&p.split(start).length-1===1,{order});
 ok("producer tuple exact across current records",C.run===52227803616&&C.job===161508380143&&C.head==="4e60d45ef106be431875f70061acceff8db9ffb6"&&C.conclusion==="failure"&&eq(K.producer,{head:C.head,run:C.run,job:C.job,attempt:1,conclusion:"failure"})&&eq(P.producer,h.producer),K.producer);
 for(const[n,v]of [["ORIGINAL_RUN",String(C.run)],["ORIGINAL_JOB",String(C.job)],["ORIGINAL_HEAD",JSON.stringify(C.head)],["PREFIX",JSON.stringify(C.output_prefix)],["BRANCH",JSON.stringify(h.branch)],["WORKFLOW",JSON.stringify(h.workflow)]]){
  ok("literal binding "+n,p.includes(n+" = "+v),{value:v});
 }
 ok("full saved producer run failure",T.run.id===C.run&&T.run.head_sha===C.head&&T.run.run_attempt===1&&T.run.status==="completed"&&T.run.conclusion==="failure"&&T.run.head_branch==="research/"+C.producer_slug&&T.run.path===".github/workflows/research-"+C.producer_slug+".yml",{run:C.run,head:C.head,status:T.run.status,conclusion:T.run.conclusion});
 ok("full saved sole producer job failure",T.jobs.jobs.length===1&&T.jobs.jobs[0].id===C.job&&T.jobs.jobs[0].run_id===C.run&&T.jobs.jobs[0].status==="completed"&&T.jobs.jobs[0].conclusion==="failure",{job:C.job});
 for(const e of expected){const a=T.artifacts.artifacts.find(a=>a.id===e.id);ok("saved exact artifact metadata "+e.id,!!a&&a.size_in_bytes===e.bytes&&a.digest==="sha256:"+e.sha256&&!a.expired&&a.workflow_run.id===C.run&&a.workflow_run.head_sha===C.head&&a.workflow_run.head_branch===T.run.head_branch,{id:e.id,name:a?.name,bytes:e.bytes,sha256:e.sha256});}
 ok("exact observed failure run assertion retained",p.includes('assert original["status"] == "completed" and original["conclusion"] == "failure"'),{scope:"exact run"});
 ok("exact observed failure sole-job assertion retained",p.includes('assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB')&&p.includes('assert jobs["jobs"][0]["conclusion"] == "failure"'),{scope:"exact sole job"});
 ok("successful executed baseline metadata",X.baseline_jobs.jobs.length===1&&X.baseline_jobs.jobs[0].id===161352021990&&X.baseline_jobs.jobs[0].run_id===52179098554&&X.baseline_jobs.jobs[0].status==="completed"&&X.baseline_jobs.jobs[0].conclusion==="success"&&X.baseline_commit.sha===h.baseline.commit&&X.baseline_commit.tree.sha===h.baseline.tree,h.baseline);
 const limits={cpu_affinity:1,address_space_bytes:1073741824,cpu_seconds:600,internal_wall_seconds:1200,external_wall_seconds:1260,external_kill_after_seconds:30,job_minutes:30,part_bytes:4194304,expanded_bytes:536870912,regular_member_bytes:67108864,member_count:10000,metadata_response_bytes:8388608,network_timeout_seconds:45};
 ok("all exact resource caps unchanged",eq(P.limits,limits)&&eq(K.limits,limits),limits);
 const guards=[
  'if not __debug__: raise RuntimeError("Python optimization is forbidden")',
  'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
  'assert os.environ["GITHUB_EVENT_NAME"] == "push"',
  'assert not out.exists()',
  'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',
  'resource.setrlimit(resource.RLIMIT_CORE, (0, 0))',
  'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
  'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
  'signal.setitimer(signal.ITIMER_REAL, 1200)',
  'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
  'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
  'assert a["digest"] == "sha256:" + digest',
  'assert len(data) == size and sha(data) == digest',
  'assert len(data) <= size',
  'assert path in ("/git/blobs", "/git/trees")',
  'assert p.scheme == "https" and p.hostname and not p.username and not p.password',
  'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
  'assert 0 < len(infos) <= 10000',
  'assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
  'assert name not in names and "\\\\" not in name and "\\0" not in name',
  'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
  'assert rel.parts and rel.as_posix() == name.rstrip("/")',
  'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
  'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
  'assert len(raw) == info.file_size',
  'status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'
 ];
 for(const s of guards)ok("unchanged safety or preservation guard "+s,p.includes(s)&&bp.includes(s),{literal:s});
 ok("raw full archive committed before zip parsing",p.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"),{first:"exact raw part upload and flush",then:"zip directory and member processing"});
 ok("original directory committed before unchanged member guards",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf('assert 0 < len(infos) <= 10000'),{directory_payloads_not_read_yet:true});
 ok("no original job log access or proof execution",!/(\/logs\b|\bsubprocess\b|\bos\.system\b|\bPopen\b|\blake build\b|\blean --)/.test(p),{job_log_access:false,compiler:false,intake:false});
 const path=P.control_prefix+"/publish_original_artifacts.py";
 const sparse=w.slice(w.indexOf("sparse-checkout: |")+"sparse-checkout: |".length,w.indexOf("sparse-checkout-cone-mode: false")).trim().split("\n").map(s=>s.trim().replace(/^\//,""));
 ok("one exact runtime checkout",eq(sparse,[path])&&eq(P.runtime_checkout_paths,[path]),{paths:sparse});
 ok("workflow exact publisher integrity before execution",w.includes("assert p.stat().st_size == "+P.publisher.bytes)&&w.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+P.publisher.sha256+"'")&&w.indexOf("ast.parse(")<w.indexOf("timeout --signal=TERM"),P.publisher);
 for(const s of ["persist-credentials: false","fetch-depth: 1","cancel-in-progress: false","PYTHONOPTIMIZE: '0'","timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s python3","if: always()","if-no-files-found: error","retention-days: 90",`assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0`,`assert r['output_tree']==r['current_tree']`])ok("unchanged workflow requirement "+s,w.includes(s)&&bw.includes(s),{literal:s});
 ok("same immutable checkout and upload actions",w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),{actions_pinned:true});
 ok("receipt upload and terminal outcome jointly required",w.includes('test "$PUBLISH_OUTCOME" = success')&&w.includes('test "$RECEIPT_OUTCOME" = success')&&w.includes("IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"),{collector_success_not_kernel_acceptance:true});
 ok("complete ownlog custody stays consumed",K.ownlog.status==="CONSUMED_FOREVER"&&K.ownlog.never_request_again===true&&h.ownlog_status==="CONSUMED_FOREVER"&&X.ownlog_guard.job_id===C.job&&X.ownlog_guard.run_id===C.run&&X.ownlog_guard.head===C.head,{historical_terminal_ownlog_status:T.ownlog,current_contract_status:K.ownlog.status});
 ok("full failed Late source log is saved ordinary evidence",B[P.source_failure.git_blob].includes("EightBulkFifteenPrefixExclusion.lean:230:8: error:")&&B[P.source_failure.git_blob].includes("EightBulkFifteenPrefixExclusion.lean:259:4: error:")&&B[P.source_failure.git_blob].includes("sorryAx"),{native_acceptance:false});
 ok("collector does not infer prefix acceptance",K.successful_prefix_requires_actual_receipt_review===true&&K.failed_LateFifteen_excluded===true&&U.actual_result_admission===null&&P.P196_status==="UNDECIDED"&&K.P196_status==="UNDECIDED",{actual_result_admission:null});
 ok("first acquisition remains root reserved",K.root_is_only_activation_owner===true&&h.originals_status==="UNREQUESTED_ROOT_EXCLUSIVE"&&U.originals_status==="UNREQUESTED_ROOT_EXCLUSIVE"&&P.original_authority==="UNREQUESTED_ROOT_EXCLUSIVE",{reviewer_original_calls:0});
 return{schema:"p196.postlate-native01-collector-independent-control-checks.v1",status:"PASS",check_count:checks.length,checks,complete_declarations:declarations,whole_archive_loop:{body:span(p),pin:G.textPin(span(p))},main_changed_groups:mainGroups,original_requests:0,runtime_actions:0,ref_actions:0};
}
