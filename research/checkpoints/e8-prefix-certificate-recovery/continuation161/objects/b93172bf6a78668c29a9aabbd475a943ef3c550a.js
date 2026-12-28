function verifyPostSevenDiagnosticCollector(b,G,H){
 const R=b.records, J=k=>JSON.parse(R[k].text), eq=(a,c)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(c));
 const C=J("config"),P=J("packet"),A=J("api"),I=J("inverse"),T=J("producer_terminal"),K=J("contract"),M=J("manifest"),U=J("custody"),F=JSON.parse(b.handoff.text),p=R.publisher.text,w=R.workflow.text,oldp=R.baseline_publisher.text,oldw=R.baseline_workflow.text;
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 for(const [role,r]of Object.entries(R)){const q=G.textPin(r.text);ck("complete UTF8 Git identity "+role,q.git_blob===r.pin.git_blob);ck("complete UTF8 SHA256 identity "+role,q.sha256===r.pin.sha256);ck("complete UTF8 byte count "+role,q.bytes===r.pin.bytes);}
 ck("full handoff identity",eq(G.textPin(b.handoff.text),b.handoff.pin));
 for(const role of ["publisher","workflow","config","generator","inverse","api","verifier","checks","contract","reproducer","reproduction"]){
  const key=role==="api"?"API":role; if(P[key])ck("packet complete selected pin "+role,eq(P[key],R[role].pin));
 }
 ck("selected handoff candidate",F.candidate.commit===b.commit.sha&&F.candidate.tree===b.commit.tree.sha);
 ck("single fixed parent",b.commit.parents.length===1&&b.commit.parents[0].sha===C.base_commit&&b.parent.sha===C.base_commit&&b.parent.tree.sha===C.base_tree);
 ck("runtime checkout exactly publisher",P.runtime_checkout.length===1&&P.runtime_checkout[0].path===P.publisher_path&&eq(P.runtime_checkout[0].pin,R.publisher.pin));
 const workflowLiteral=/^WORKFLOW = "([^"]+)"$/m.exec(p)?.[1],branchLiteral=/^BRANCH = "([^"]+)"$/m.exec(p)?.[1];
 ck("physical workflow path equals publisher WORKFLOW",P.workflow_path===workflowLiteral,{selected:P.workflow_path,required:workflowLiteral});
 ck("workflow file manifest selects declared path",P.files.find(x=>x.role==="workflow")?.path===P.workflow_path);
 ck("handoff workflow path agrees",F.workflow===P.workflow_path);
 ck("push path requires selected workflow",w.includes("      - "+P.workflow_path+"\n"),{selected:P.workflow_path});
 ck("collector branch coherent",branchLiteral===C.branch&&P.branch===C.branch&&F.branch===C.branch&&w.includes("branches: ["+C.branch+"]")&&w.includes("'refs/heads/"+C.branch+"'"));
 ck("publisher runtime file coherent",P.publisher_path===C.control_dir+"/publish_original_artifacts.py"&&w.includes("/"+P.publisher_path+"\n")&&w.includes("pathlib.Path('"+P.publisher_path+"')"));
 ck("ordinary executable script pin before execution",w.includes("p.stat().st_size == "+R.publisher.pin.bytes)&&w.includes("== '"+R.publisher.pin.sha256+"'"));
 ck("publisher parse and regular-file guard before command",w.indexOf("ast.parse(")>w.indexOf("assert p.is_file() and not p.is_symlink()")&&w.indexOf("ast.parse(")<w.indexOf("timeout --signal=TERM"));
 ck("single checkout leaf and no dependencies hidden",w.split("sparse-checkout: |").length===2&&/sparse-checkout: \|\n\s+\/[^\n]+\n\s+sparse-checkout-cone-mode: false/.test(w));
 for(const [kind,oldText,newText,n] of [["publisher",oldp,p,11],["workflow",oldw,w,5]]){
  ck("exact declared substitution count "+kind,I[kind].length===n);let forward=oldText;
  for(const [j,g]of I[kind].entries()){ck("forward unique literal group "+kind+"/"+j,forward.split(g.old).length-1===g.count&&g.old!==g.new);forward=forward.split(g.old).join(g.new);}
  ck("complete forward text "+kind,forward===newText);let reverse=newText;
  for(const [j,g]of I[kind].slice().reverse().entries()){ck("reverse exact literal group "+kind+"/"+j,reverse.split(g.new).length-1===g.count);reverse=reverse.split(g.new).join(g.old);}
  ck("complete inverse text "+kind,reverse===oldText);
 }
 function defs(s){const ls=s.split("\n"),out=[];for(let i=0;i<ls.length;i++){const m=/^(\s*)def ([A-Za-z_][A-Za-z_0-9]*)\([^]*\):$/.exec(ls[i]);if(!m)continue;let end=ls.length;for(let j=i+1;j<ls.length;j++){if(!ls[j].trim()||ls[j].trimStart().startsWith("#"))continue;const n=/^\s*/.exec(ls[j])[0].length;if(n<=m[1].length){end=j;break;}}out.push({name:m[2],indent:m[1].length,start_line:i+1,header:ls[i],body:ls.slice(i,end).join("\n").trimEnd()});}return out;}
 const ds=defs(p),bs=defs(oldp),names=["redirect_request","sha","git_blob","save","stop","request","upload_blob","download","main","flush","add"];
 ck("all complete eleven declarations",eq(ds.map(x=>x.name),names)&&eq(bs.map(x=>x.name),names)&&A.functions.length===11&&A.function_count===11);
 for(const f of A.functions){const d=ds.find(x=>x.name===f.name),o=bs.find(x=>x.name===f.name),ls=p.split("\n"),at=p.indexOf(f.body),ob=oldp.indexOf(f.baseline_body);
  ck("declaration start and indent "+f.name,!!d&&d.start_line===f.start_line&&d.indent===f.indent);
  ck("literal exact header "+f.name,!!d&&d.header===f.header&&f.header===f.baseline_header&&o?.header===f.baseline_header);
  ck("inclusive line range equals complete body "+f.name,Number.isInteger(f.start_line)&&Number.isInteger(f.end_line)&&f.end_line>=f.start_line&&ls.slice(f.start_line-1,f.end_line).join("\n")===f.body);
  ck("complete current lexical definition "+f.name,!!d&&d.body===f.body.trimEnd()&&at>=0&&p.indexOf(f.body,at+1)===-1);
  ck("complete baseline lexical definition "+f.name,!!o&&o.body===f.baseline_body.trimEnd()&&ob>=0&&oldp.indexOf(f.baseline_body,ob+1)===-1);
  ck("current body hash "+f.name,eq(G.textPin(f.body),f.pin));ck("baseline body hash "+f.name,eq(G.textPin(f.baseline_body),f.baseline_pin));
  ck("unchanged header qualification "+f.name,f.header_unchanged===true&&f.header===f.baseline_header);
  ck("exact full body change qualification "+f.name,f.body_unchanged===(f.body===f.baseline_body)&&f.body_unchanged===(f.name!=="main"));
 }
 ck("only main body changed",eq(A.changed_complete_bodies,["main"]));ck("both nested functions remain in main",A.functions.filter(x=>x.indent===8).every(x=>A.functions.find(y=>y.name==="main").body.includes(x.body)));
 const expectedIDs=[18032356008,18032365083],expectedSizes=[454,164614],expectedHashes=["1d0cc1788a7e69f13f35243f0399123211a5cf8f9dcdb379cac1357e745a4163","4d50d06e1b37676f30f64bba56fe22d8bd99b9c6dd35ec9af454f77412ec5758"],labels=["original_upload_receipt","original_output"];
 ck("exact receipt-first selected IDs",eq(C.selected_originals.map(x=>x.id),expectedIDs));
 ck("packet and contract same selection/order",eq(P.selected_originals,C.selected_originals)&&eq(K.selected_originals,C.selected_originals)&&eq(P.download_order,expectedIDs)&&eq(K.download_order,expectedIDs));
 ck("publisher exact EXPECTED block","EXPECTED = {\n"+C.selected_originals.map(x=>"    "+x.id+": ("+x.bytes+", "+JSON.stringify(x.sha256)+", "+JSON.stringify(x.label)+"),").join("\n")+"\n}"===/^EXPECTED = \{[\s\S]+?^\}/m.exec(p)?.[0]);
 ck("single explicit acquisition loop",p.includes("for aid in (18032356008, 18032365083):")&&p.match(/for aid in /g)?.length===1);
 for(let i=0;i<2;i++){const x=C.selected_originals[i],a=T.artifacts.artifacts.find(y=>y.id===x.id);
  ck("selected archive exact size/hash/role "+x.id,x.bytes===expectedSizes[i]&&x.sha256===expectedHashes[i]&&x.label===labels[i]);
  ck("selected archive authoritative metadata "+x.id,!!a&&a.size_in_bytes===x.bytes&&a.digest==="sha256:"+x.sha256&&!a.expired);
  ck("selected archive exact producer binding "+x.id,a?.workflow_run.id===C.producer.run&&a?.workflow_run.head_sha===C.producer.head&&a?.workflow_run.head_branch===C.producer.branch);
  const suffix=i===0?"-receipt":"";
  ck("selected archive exact literal name "+x.id,a?.name==="e8-postseven-after-foundation624-intake01"+suffix+"-52244910626-1");
  ck("selected archive remains unrequested author scope "+x.id,x.status==="UNREQUESTED");
 }
 const excluded=T.artifacts.artifacts.find(x=>x.id===18030829754);
 ck("exact large excluded carrier",C.unrequested_carrier.id===18030829754&&C.unrequested_carrier.bytes===5652923501&&C.unrequested_carrier.status==="UNREQUESTED_UNNECESSARY"&&excluded?.size_in_bytes===C.unrequested_carrier.bytes&&excluded?.digest==="sha256:"+C.unrequested_carrier.sha256);
 ck("excluded carrier never executable selected",!p.includes("18030829754")&&!w.includes("18030829754")&&!C.selected_originals.some(x=>x.id===18030829754));
 ck("failed producer head/run/job/attempt",T.head===C.producer.head&&T.run===C.producer.run&&T.job===C.producer.job&&T.attempt===1);
 ck("single completed failed producer job",T.jobs.jobs.length===1&&T.jobs.jobs[0].id===C.producer.job&&T.jobs.jobs[0].run_id===C.producer.run&&T.jobs.jobs[0].status==="completed"&&T.jobs.jobs[0].conclusion==="failure");
 ck("producer full tuple repeated exactly",eq(P.producer,C.producer)&&eq(K.producer,C.producer)&&eq(C.producer.terminal,R.producer_terminal.pin));
 ck("source recovery succeeded but validation failed",T.jobs.jobs[0].steps.find(x=>x.name==="Restore the exact accepted Foundation624 forest and source bundle")?.conclusion==="success"&&T.jobs.jobs[0].steps.find(x=>x.name==="Validate the accepted PostSeven prefix from the failed original batch")?.conclusion==="failure"&&T.jobs.jobs[0].steps.find(x=>x.name==="Preserve actual successor through fixed after622 delta transport")?.conclusion==="skipped");
 ck("no resulting accepted625 assertion",T.actual625===null&&P.actual625===null&&F.actual625===null&&P.new_kernel_theorems===0);
 const bg=JSON.parse(b.baseline_publication.text),ba=JSON.parse(b.baseline_admission.text),BP=J("baseline_packet");
 ck("executed baseline head tree actual",b.baseline_commit.sha===C.baseline.candidate&&b.baseline_commit.tree.sha===b.baseline_paths.root);
 ck("actual baseline successful receipt",bg.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&bg.publisher_commit===C.baseline.candidate&&bg.publisher_run===C.baseline.run&&bg.publisher_source_sha256===R.baseline_publisher.pin.sha256);
 ck("actual baseline job confirmed by source admission",ba.original_collection.collector===C.baseline.candidate&&ba.original_collection.collector_run===C.baseline.run&&ba.original_collection.collector_job===C.baseline.job&&eq(ba.original_collection.actual_receipt,b.baseline_publication.pin));
 ck("executed baseline publisher physical leaf",b.baseline_paths.leaves[BP.publisher_path]?.sha===R.baseline_publisher.pin.git_blob);
 ck("executed baseline workflow physical leaf",b.baseline_paths.leaves[BP.workflow]?.sha===R.baseline_workflow.pin.git_blob);
 ck("baseline full pins coherent",eq(C.baseline.publisher,R.baseline_publisher.pin)&&eq(C.baseline.workflow,R.baseline_workflow.pin)&&eq(C.baseline.packet,R.baseline_packet.pin));
 const guard=J("producer_ownlog_guard"),api=H.unwrap(J("producer_ownlog_response"));
 ck("saved producer ownlog now consumed",C.producer_ownlog.status==="CONSUMED_FOREVER"&&eq(C.producer_ownlog.raw,R.producer_ownlog.pin)&&eq(C.producer_ownlog.api,R.producer_ownlog_response.pin)&&eq(C.producer_ownlog.guard,R.producer_ownlog_guard.pin));
 ck("historical pre-request guard exact producer",guard.head===C.producer.head&&guard.run===C.producer.run&&guard.job===C.producer.job&&guard.attempt===1&&eq(guard.terminal,R.producer_terminal.pin));
 ck("collector never reacquires logs",!p.includes("/logs")&&!w.includes("/logs"));
 const currentRequest=p.indexOf('current = request('),producerRequest=p.indexOf('original = request('),loop=p.indexOf('for aid in ('),zip=p.indexOf("with zipfile.ZipFile");
 ck("current/producer identity guards precede original loop",currentRequest>0&&producerRequest>currentRequest&&loop>producerRequest);
 const guards=[
 ["first attempt",'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],["push only",'assert os.environ["GITHUB_EVENT_NAME"] == "push"'],["exact job",'assert os.environ["GITHUB_JOB"] == "preserve"'],
 ["no optimization",'if not __debug__: raise RuntimeError("Python optimization is forbidden")'],["current head",'assert current["head_sha"] == STATE["publisher_commit"]'],["current attempt",'assert current["run_attempt"] == 1'],
 ["only current original event",'assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],["exact current event",'assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]'],
 ["original completed failure",'assert original["status"] == "completed" and original["conclusion"] == "failure"'],["original attempt",'original["run_attempt"] == 1'],["original failed job",'assert jobs["jobs"][0]["conclusion"] == "failure"'],
 ["no original reroute",'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB'],["fresh output",'assert not out.exists()'],["private output",'out.mkdir(mode=0o700)']
 ];
 for(const [label,s]of guards)ck("mandatory pre-acquisition guard "+label,p.includes(s)&&p.indexOf(s)<loop);
 for(const [label,s]of [["archive exactsize",'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]'],["archive metadata digest",'assert a["digest"] == "sha256:" + digest'],["archive run",'assert a["workflow_run"]["id"] == ORIGINAL_RUN'],["archive head",'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD'],["bounded stream",'assert len(data) <= size'],["entire archive bytes",'assert len(data) == size and sha(data) == digest']])ck("download guard "+label,p.includes(s));
 ck("only immutable object write endpoints",A.functions.find(x=>x.name==="request").body.includes('assert path in ("/git/blobs", "/git/trees")')&&!p.includes('"/git/refs')&&!p.includes('"/git/commits", "POST"'));
 ck("no executable compiler helper invocation",!/\b(?:subprocess|Popen|os\.system|os\.exec|importlib|eval|exec)\b/.test(p));
 ck("token removed from environment",p.includes('TOKEN = os.environ.pop("GH_TOKEN")')&&p.includes("finally:\n        TOKEN = None"));
 ck("artifact redirect no token or credentials",p.includes('assert p.scheme == "https" and p.hostname and not p.username and not p.password')&&p.includes('urllib.request.Request(url, headers={"User-Agent": "e8-exact-artifact-reader"})'));
 ck("raw archive published before member parsing",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<zip&&p.slice(loop,zip).includes("flush()"));
 ck("whole raw ZIP slices without recompression",p.includes("piece = data[offset:offset + PART]")&&p.includes('"recompression": False')&&!/ZipFile\([^]*,[ \t]*["']w/.test(p));
 ck("directory snapshot before unchanged size guards",p.indexOf('STATE.setdefault("archive_directories", []).append(directory)')<p.indexOf("assert 0 < len(infos) <= 10000"));
 const memberGuards=['assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert name not in names and "\\\\" not in name and "\\0" not in name','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','assert rel.parts and rel.as_posix() == name.rstrip("/")','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','assert len(raw) == info.file_size'];
 for(const s of memberGuards)ck("whole regular member guard "+s,p.includes(s));
 ck("archive and members remain full exact bytes",p.includes("raw = z.read(info)")&&p.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'));
 ck("failure receipt no retry",p.includes('status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"')&&!p.includes("sleep("));
 ck("one CPU and preserved resource limits",p.includes("os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})")&&p.includes("resource.setrlimit(resource.RLIMIT_CORE, (0, 0))")&&p.includes("resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))")&&p.includes("resource.setrlimit(resource.RLIMIT_CPU, (600, 600))")&&p.includes("signal.setitimer(signal.ITIMER_REAL, 1200)"));
 ck("raw ZIP and expanded limits unchanged",p.includes("PART = 4 * 1024**2")&&p.includes("MAX_EXPANDED = 512 * 1024**2")&&p.includes("MAX_MEMBER = 64 * 1024**2")&&K.limits.archive_piece_bytes===4194304&&K.limits.regular_member_bytes===67108864&&K.limits.expanded_bytes===536870912&&K.limits.member_count===10000);
 ck("workflow timeout envelope unchanged",w.includes("timeout-minutes: 30")&&w.includes("timeout-minutes: 22")&&w.includes("timeout --signal=TERM --kill-after=30s 1260s python3")&&K.limits.job_minutes===30&&K.limits.outer_wall_seconds===1260);
 ck("workflow immutable action versions",w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("workflow concurrency and credentials",w.includes("cancel-in-progress: false")&&w.includes("persist-credentials: false")&&w.includes("fetch-depth: 1")&&w.includes("contents: write\n  actions: read"));
 ck("receipt preservation even on failure",w.includes("id: receipt\n        if: always()")&&w.includes("if-no-files-found: error")&&w.includes("retention-days: 90"));
 ck("final status proof helper zero gate",w.includes("assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0")&&w.includes("assert r['output_tree']==r['current_tree']"));
 ck("exact immutable publication output prefix",p.includes("PREFIX = "+JSON.stringify(C.prefix))&&P.output_prefix===C.prefix);
 ck("manifest complete payload count and bytes",M.payloads.length===M.payload_count&&M.payloads.reduce((n,x)=>n+x.pin.bytes,0)===M.payload_bytes);
 const bySha=new Map(Object.values(R).map(x=>[x.pin.git_blob,x]));
 for(const m of M.payloads)ck("full author manifest payload "+m.role,bySha.has(m.pin.git_blob)&&eq(bySha.get(m.pin.git_blob).pin,m.pin)&&G.textPin(bySha.get(m.pin.git_blob).text).git_blob===m.pin.git_blob);
 ck("author custody agrees with manifest",eq(U.manifest,R.manifest.pin)&&U.payload_count===M.payload_count&&U.payload_bytes===M.payload_bytes&&eq(U.packet,R.packet.pin)&&eq(U.author,R.author.pin)&&eq(U.whole,R.whole.pin));
 ck("packet full file inventory subset",P.files.every(x=>M.payloads.some(y=>x.path===y.path&&eq(x.pin,y.pin)))&&P.files.length+1===F.files.length);
 ck("no accepted-proof rerun or result promotion",K.prohibited_actions.includes("accepted-object replay")&&K.prohibited_actions.includes("canonical625 assertion")&&F.actual625===null&&F.new_kernel_credit===0);
 return {schema:"p196.postseven-diagnostic-collector-independent-static-review.v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",subject_candidate:b.commit.sha,checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),author_checks_credit:0,original_requests:0,runtime_actions:0,ref_actions:0};
}
