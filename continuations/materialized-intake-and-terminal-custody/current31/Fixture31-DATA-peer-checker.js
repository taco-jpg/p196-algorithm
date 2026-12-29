
return function verifyCurrent31Runtime(H,input){
 const checks=[],decodedGit={},ids=[];
 function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
 const canon=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))]))):v),same=(a,b)=>canon(a)===canon(b);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 function base64(s){
  check("strict base64 shape",typeof s==="string"&&s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s));
  const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
  for(let i=0;i<s.length;i+=4){const a=chars.indexOf(s[i]),b=chars.indexOf(s[i+1]),c=s[i+2]==="="?0:chars.indexOf(s[i+2]),d=s[i+3]==="="?0:chars.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);}
  return Uint8Array.from(out);
 }
 const utf8=b=>decodeURIComponent(Array.from(b,x=>"%"+x.toString(16).padStart(2,"0")).join(""));
 const pyjson=v=>v&&typeof v==="object"?(Array.isArray(v)?"["+v.map(pyjson).join(", ")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+": "+pyjson(v[k])).join(", ")+"}"):JSON.stringify(v);
 const p=input.intake.doc;
 check("whole original intake",pinEq(H.pin(input.intake.raw),input.intake.pin)&&same(JSON.parse(input.intake.raw),p));
 check("exact18complete records",p.records.length===18&&new Set(p.records.map(x=>x.path)).size===18);
 const records=Object.fromEntries(p.records.map(x=>[x.path,x])),parse=path=>JSON.parse(records[path].complete_utf8);
 for(const r of p.records)check("complete original body "+r.path,pinEq(H.pin(r.complete_utf8),r.identity));
 const actual=input.actual_evidence.doc.input,review=input.actual_review.doc,adopt=input.Root_actual_adoption.doc;
 check("accepted actual evidence identity",pinEq(H.pin(input.actual_evidence.raw),input.actual_evidence.pin)&&same(JSON.parse(input.actual_evidence.raw),input.actual_evidence.doc)&&pinEq(review.evidence,input.actual_evidence.pin));
 check("accepted actual peer and Root adoption",pinEq(H.pin(input.actual_review.raw),input.actual_review.pin)&&pinEq(H.pin(input.Root_actual_adoption.raw),input.Root_actual_adoption.pin)&&pinEq(p.producer_ACTUAL_review,input.actual_review.pin));
 check("intake Root actual adoption exact",records["Root-ACTUAL-adoption.json"].complete_utf8===input.Root_actual_adoption.raw);
 const commit="c5ec8bd05b4a6e7d971ded0dab23b318497a03be",tree="74967c290148aaa9e398a4796d97e729f3a891e2",parent="1f1939907a2da3fd91bcda1b6eea56559753484d",branch="maintenance/subject-migration-final11-fixtures301",run=52491299009,job=162389854149;
 check("exact controller/run/attempt/job",p.controller===commit&&p.run_id===run&&p.attempt===1&&p.job_id===job&&review.controller.commit===commit&&review.controller.tree===tree&&same(review.controller.parents,[parent]));
 check("exact accepted SOURCE",pinEq(p.source,review.exact_SOURCE)&&p.source.git_blob==="96dc3d03b869a48aead9da7b5334cec3060163da");
 const manifestRaw=actual.leaves["control/manifest.json"].raw,m=JSON.parse(manifestRaw),bundle=JSON.parse(actual.leaves["control/subjects.json"].raw);
 check("whole current canonical manifest",pinEq(H.pin(manifestRaw),actual.leaves["control/manifest.json"].pin)&&manifestRaw===canon(m)+"\n");
 check("whole current subject bundle",pinEq(H.pin(actual.leaves["control/subjects.json"].raw),m.subjects));
 const expectedController=Object.fromEntries(Object.entries(actual.leaves).map(([path,row])=>[path,H.pin(row.raw)]));
 const expectedSubjects=Object.fromEntries(bundle.files.map(x=>[x.path,H.pin(x.complete_utf8)]));
 check("eight controller eleven subject inventory",Object.keys(expectedController).length===8&&Object.keys(expectedSubjects).length===11&&same(expectedSubjects,Object.fromEntries(m.subject_files.map(x=>[x.path,x.identity]))));
 const auth=parse("outputs/authorization.json"),summary=parse("outputs/run-summary.json"),after=parse("outputs/source-after.json"),custody=parse("outputs/immutable-blob-custody.json"),source=parse("outputs/Root-SOURCE.json"),inputs=parse("outputs/Root-INPUT.json"),grant=parse("outputs/Root-AUTHORITY.json");
 for(const name of ["SOURCE","INPUT","AUTHORITY"]){const path="outputs/Root-"+name+".json";check("exact original current control "+name,records[path].complete_utf8===actual.leaves["control/Root-"+name+".json"].raw&&pinEq(records[path].identity,auth.controls[name])&&pinEq(records[path].identity,custody.control_pins[name]));}
 check("current controls remain genuine fixed selection",source.issuer==="Root"&&inputs.issuer==="Root"&&grant.issuer==="Root"&&same(grant.ownership,{assembly:29,transport:31,organization:35})&&same(grant.uses,m.uses));
 check("current authorization passed",auth.schema==="p196.final11-source-fixtures.authorization-result.v1"&&auth.status==="passed"&&auth.run_id===run&&auth.attempt===1&&same(auth.controller,{commit,tree,parents:[parent]})&&auth.real_map_materialized===false);
 check("current authorization whole manifest/source closure",pinEq(auth.manifest,H.pin(manifestRaw))&&same(auth.controller_files,expectedController)&&same(auth.subject_files,expectedSubjects));
 check("current auth fixed ownership scope",same(auth.ownership.ownership,grant.ownership)&&same(auth.ownership.ownership_evidence,grant.ownership_evidence)&&auth.ownership.issued_at===grant.issued_at&&auth.ownership.expires_at===grant.expires_at);
 function checkStream(name,stream,raw,cap){
  const pin=typeof raw==="string"?H.pin(raw):H.identity(raw);
  check("complete stream identity "+name,pinEq(pin,stream.identity)&&stream.observed_bytes===pin.bytes&&stream.retained_bytes===pin.bytes&&pin.bytes<=cap);
  check("complete stream termination "+name,stream.complete===true&&stream.eof===true&&stream.overflow===false);
 }
 function process(name,r,limit){
  check("real successful process "+name,r.returncode===0&&r.capture_passed===true&&r.error===null&&r.interruption_signal===null);
  check("complete process cleanup "+name,r.process_reaped===true&&r.group_absent===true&&r.leftover_descendants===false&&r.timed_out===false&&r.termination_requested===false&&r.SIGKILL_requested===false);
  check("exact finite process limits "+name,same(r.limits,limit));
  check("elapsed/cpu bound "+name,Number.isFinite(r.elapsed_seconds)&&r.elapsed_seconds>=0&&r.elapsed_seconds<=limit.wall&&Number.isFinite(r.cpu_seconds)&&r.cpu_seconds>=0&&r.cpu_seconds<=limit.cpu_hard);
  check("timestamp order "+name,Date.parse(r.finished_at)>=Date.parse(r.started_at));
 }
 check("exact three saved Git metadata commands",auth.git_commands.length===3);
 const gitArgs=[["rev-parse","--verify","HEAD"],["cat-file","-p","HEAD"],["ls-tree","-r","-z","--full-tree","HEAD"]];
 for(let j=0;j<auth.git_commands.length;j++){
  const x=auth.git_commands[j],r=x.receipt;
  process("git:"+r.phase,r,{AS:1073741824,FSIZE:1048576,cpu_hard:11,cpu_soft:10,each_stream:8192,reap:2,stack:67108864,term:1,wall:15});
  check("exact scoped Git argv "+j,r.argv[0]==="/usr/bin/git"&&r.argv[1]==="-C"&&same(r.argv.slice(3),gitArgs[j])&&r.argv[2].endsWith("/controller"));
  const out=base64(x.stdout_base64),err=base64(x.stderr_base64);checkStream("git:"+r.phase+":stdout",r.streams.stdout,out,8192);checkStream("git:"+r.phase+":stderr",r.streams.stderr,err,8192);check("empty Git error stream "+j,err.length===0);decodedGit[r.phase]=utf8(out);
 }
 check("actual raw Git HEAD",decodedGit["controller-head"]===commit+"\n");
 const commitRaw=decodedGit["controller-commit"];
 check("complete runtime raw commit hash",H.sha1(H.utf8("commit "+H.utf8(commitRaw).length+"\0"+commitRaw))===commit);
 const header=commitRaw.split("\n\n",1)[0].split("\n");
 check("raw commit tree and sole parent",same(header.filter(x=>x.startsWith("tree ")),["tree "+tree])&&same(header.filter(x=>x.startsWith("parent ")),["parent "+parent]));
 const lsRows=decodedGit["controller-leaves"].split("\0").filter(Boolean).map(row=>{const [a,path]=row.split("\t");const [mode,type,sha]=a.split(" ");return{path,mode,type,sha};});
 check("runtime exact eight typed paths",lsRows.length===8&&same(lsRows.map(x=>x.path).sort(),Object.keys(expectedController).sort()));
 for(const x of lsRows)check("runtime raw typed leaf "+x.path,x.mode==="100644"&&x.type==="blob"&&x.sha===expectedController[x.path].git_blob);
 check("run preflight exact passed",summary.status==="passed"&&summary.run_id===run&&summary.attempt===1&&summary.preflight.status==="passed"&&same(summary.preflight.subjects,expectedSubjects));
 check("source-after complete",after.status==="passed"&&same(after.subjects,expectedSubjects)&&same(after.controller,expectedController)&&pinEq(summary.source_after,records["outputs/source-after.json"].identity));
 check("actual phase names",same(Object.keys(summary.phases).sort(),["final11-fresh","final11-progress"]));
 const phaseSummaries=[];
 for(const spec of m.phases){
  const name=spec.name,receipt=parse("outputs/"+name+".receipt.json"),out=records["outputs/"+name+".stdout"].complete_utf8,err=records["outputs/"+name+".stderr"].complete_utf8;
  check("complete standalone phase equals summary "+name,same(receipt,summary.phases[name])&&receipt.phase===name&&receipt.status==="passed");
  process(name,receipt,{AS:1073741824,FSIZE:1048576,cpu_hard:46,cpu_soft:45,each_stream:1048576,reap:3,stack:67108864,term:2,wall:45});
  check("exact independent child argv "+name,same(receipt.argv,["/usr/bin/python3",...spec.argv])&&receipt.cwd==="/home/runner/work/_temp/p196-final11-source-fixtures-"+run+"-1/subjects");
  check("both complete source snapshots "+name,same(receipt.source_before,expectedSubjects)&&same(receipt.source_after,expectedSubjects));
  check("whole exact fixture source "+name,pinEq(receipt.fixture_source,spec.source_identity)&&pinEq(receipt.fixture_source,expectedSubjects[spec.source]));
  for(const [key,raw] of [["stdout",out],["stderr",err]]){checkStream(name+":"+key,receipt.streams[key],raw,1048576);check("selected exact stream path "+name+":"+key,receipt.streams[key].path===name+"."+key);}
  const matched=Array.from(err.matchAll(/^(test_[A-Za-z0-9_]+) \(([^)\r\n]+)\) \.\.\. ([^\r\n]+)$/gm));
  check("exact named method sequence "+name,same(matched.map(x=>x[1]),spec.methods)&&same(receipt.exact_named_fixtures,spec.methods)&&receipt.exact_named_fixture_count===spec.methods.length);
  for(const x of matched)check("actual qualified success "+name+":"+x[1],x[2]==="__main__."+spec.class+"."+x[1]&&x[3]==="ok");
  check("exact full unittest footer "+name,new RegExp("\\nRan "+spec.methods.length+" tests in [0-9.]+s\\n\\nOK\\n$").test(err));
  const q=spec.methods.map(x=>spec.source+"::"+spec.class+"."+x);
  check("exact qualified IDs "+name,same(receipt.qualified_fixture_ids,q));ids.push(...q);
  if(name==="final11-fresh")check("fresh complete empty stdout",out==="");
  else {
   const original=JSON.parse(out),keys=["schema","synthetic_only","expected_count","actual_count","selected_tests","failures","errors","skips","expected_failures","unexpected_successes","network_calls","native_invocations","production_approval","native_acceptance","status"];
   check("complete original progress receipt keys",same(Object.keys(original).sort(),keys.sort())&&out===pyjson(original)+"\n");
   check("whole original progress stdout receipt",same(original,receipt.original_fixture_receipt)&&pinEq(H.pin(out),receipt.original_fixture_receipt_identity));
   check("progress17 true success",original.schema==="p196.final11-progress-admission.synthetic-tests.v1"&&original.actual_count===17&&original.expected_count===17&&original.synthetic_only===true&&original.status==="passed"&&same(original.selected_tests,spec.methods.map(x=>"__main__."+spec.class+"."+x)));
   for(const key of ["failures","errors","skips","expected_failures","unexpected_successes"])check("progress no "+key,Array.isArray(original[key])&&original[key].length===0);
   check("progress preserves no native/production/network claim",original.native_acceptance===false&&original.production_approval===false&&original.native_invocations===0&&original.network_calls===0);
  }
  phaseSummaries.push({name,methods:spec.methods.length,stdout:H.pin(out),stderr:H.pin(err),real_exit:receipt.returncode,wall_seconds:receipt.elapsed_seconds,cpu_seconds:receipt.cpu_seconds,all_sources_literal:true,cleanup_complete:true});
 }
 check("31exactunique IDs",ids.length===31&&new Set(ids).size===31&&same(ids,summary.qualified_fixture_ids)&&summary.actual_fixture_methods===31);
 for(const key of ["map_edits","native_invocations","repository_ref_writes","worker_invocations"])check("zero runtime "+key,summary[key]===0);
 check("no map and no interruption",summary.real_map_materialized===false&&summary.interruption_signal===null);
 const start=Date.parse(grant.issued_at),end=Date.parse(grant.expires_at);
 for(const [name,t] of [["authorization-start",auth.started_at],["authorization-end",auth.finished_at],["run-start",summary.started_at],["run-end",summary.finished_at],["source-after",after.finished_at],["custody",custody.finished_at]])check("within genuine finite authority "+name,Date.parse(t)>=start&&Date.parse(t)<end);
 for(const [key,row] of Object.entries(actual.leases)){const lease=JSON.parse(row.raw).task;check("retained live lease covers runtime "+key,lease.fence===grant.ownership[key]&&lease.status==="active"&&lease.agentNumber===301&&lease.updatedAt<=Date.parse(auth.started_at)&&lease.expiresAt>Date.parse(custody.finished_at));}
 check("exact custody identity and scope",custody.repository==="taco-jpg/p196-algorithm"&&custody.branch===branch&&custody.controller===commit&&custody.run_id===run&&custody.attempt===1&&pinEq(custody.manifest,H.pin(manifestRaw))&&custody.original_endpoint_requests===0&&custody.ref_or_commit_writes===0&&custody.native_or_worker_invocations===0);
 check("complete twelve outputs and all successes",custody.outputs.length===12&&custody.output_posts.length===12&&same(custody.outputs.map(x=>x.path),m.outputs)&&custody.all_phases_passed===true&&custody.delivery_complete===true&&custody.overall_status==="passed"&&custody.unexpected_names.length===0);
 let total=0;
 for(const [j,x] of custody.outputs.entries()){const original=records["outputs/"+x.path];check("custody selected whole output "+x.path,!!original&&pinEq(original.identity,x.identity)&&x.status==="created"&&x.publication===j+1);total+=x.identity.bytes;}
 check("exact output-byte sum within envelope",total===76261&&custody.decoded_output_bytes===total&&total<=m.caps.publisher_aggregate_decoded);
 const delivery=p.delivery_transcript,allPosts=[...custody.output_posts,delivery.receipt_post];
 check("exact13POST final delivery",delivery.HTTP_calls===13&&delivery.receipt_created===true&&delivery.status==="passed"&&allPosts.length===13&&pinEq(delivery.custody_receipt,records["outputs/immutable-blob-custody.json"].identity));
 for(const [j,x] of allPosts.entries()){
  const wanted=j<12?custody.outputs[j].identity:records["outputs/immutable-blob-custody.json"].identity;
  check("bounded immutable publication "+(j+1),x.sequence===j+1&&x.attempts===1&&x.method==="POST"&&x.host==="api.github.com"&&x.path==="/repos/taco-jpg/p196-algorithm/git/blobs"&&x.redirect_followed===false&&x.request_initiated===true&&x.http_status===201&&x.status==="created"&&x.created_sha===wanted.git_blob&&pinEq(x.body,wanted));
  const raw=base64(x.response_prefix_base64),body=JSON.parse(utf8(raw));
  check("complete actual create response "+(j+1),x.response_complete===true&&x.headers_complete===true&&raw.length===Number(x.headers["Content-Length"])&&raw.length<=8192&&body.sha===wanted.git_blob&&body.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+wanted.git_blob);
  check("bounded publication time/size "+(j+1),x.wall_seconds===8&&x.elapsed_seconds>=0&&x.elapsed_seconds<=8&&x.request_bytes<=2097152);
 }
 check("all13 fresh whole saved-Git outputs",Object.keys(input.fresh_outputs).length===13);
 for(const [path,x] of Object.entries(input.fresh_outputs))check("independent whole delivery readback "+path,x.raw===records[path].complete_utf8&&pinEq(H.pin(x.raw),records[path].identity)&&pinEq(x.pin,records[path].identity));
 const log=records["original-job-LOG.txt"].complete_utf8,lines=log.split("\n"),delivered=lines.filter(x=>x.includes('"custody_receipt"'));
 check("single complete terminal custody locator line",delivered.length===1);
 const transcript=JSON.parse(delivered[0].slice(delivered[0].indexOf("{")));
 check("original terminal delivery equals captured transcript",same(transcript,delivery));
 const authLines=lines.filter(x=>x.includes('"phase": "authorization"'));
 check("original authorization tail join",authLines.length===1);
 const logAuth=JSON.parse(authLines[0].slice(authLines[0].indexOf("{")));
 check("original authorization tail exactreceipt",logAuth.phase==="authorization"&&logAuth.status==="passed"&&pinEq(logAuth.receipt,records["outputs/authorization.json"].identity));
 const summaryLines=lines.filter(x=>x.includes('"phases":')&&x.includes('"receipt":')&&!x.includes('"custody_receipt"'));
 check("single original execution tail",summaryLines.length===1);
 const logRun=JSON.parse(summaryLines[0].slice(summaryLines[0].indexOf("{")));
 check("original run tail exactreceipt",logRun.status==="passed"&&pinEq(logRun.receipt,records["outputs/run-summary.json"].identity)&&same(logRun.phases,{"final11-fresh":"passed","final11-progress":"passed"}));
 const meta=parse("provider-run.json"),jobs=parse("provider-jobs.json").jobs;
 check("terminal exact provider run",meta.id===run&&meta.run_attempt===1&&meta.head_sha===commit&&meta.head_branch===branch&&meta.event==="push"&&meta.status==="completed"&&meta.conclusion==="success"&&meta.repository.full_name==="taco-jpg/p196-algorithm");
 check("provider exact sole job",jobs.length===1&&jobs[0].id===job&&jobs[0].run_id===run&&jobs[0].status==="completed"&&jobs[0].conclusion==="success");
 check("all seven actual steps passed",jobs[0].steps.length===7&&jobs[0].steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
 check("actual expected operative steps",same(jobs[0].steps.slice(1,5).map(x=>x.name),["Checkout exact minimal controller","Authenticate exact controls and immutable source subjects","Run both exact Final11 source fixture suites","Publish complete finite evidence as immutable Git blobs"]));
 const intent=parse("original-intake-intent.json");
 check("exact closed original intake budget",intent.controller===commit&&intent.run_id===run&&intent.attempt===1&&intent.job_id===job&&intent.original_job_LOG_requests_maximum===1&&intent.original_artifact_ZIP_requests_maximum===0&&intent.automatic_retries===0&&same(p.original_budget,{job_LOG_requests:1,artifact_ZIP_requests:0,closed:true,automatic_retries:0}));
 check("no canonical/native/final acceptance transferred",p.actual.canonical_tests_executed===0&&p.actual.native_invocations===0&&p.native_acceptance===false&&p.final_acceptance===false&&p.main_updated===false);
 return{schema:"p196.final11-current31.independent-DATA-checks.v1",passed:checks.length,failed:0,checks,actual:{controller:commit,tree,run_id:run,attempt:1,job_id:job,fixture_methods:31,phases:phaseSummaries,complete_original_records:18,complete_published_bodies:13,producer_immutable_POSTs:13},qualified_fixture_ids:ids,decoded_runtime_git:decodedGit,output_bytes:total,custody_identity:records["outputs/immutable-blob-custody.json"].identity,original_budget:{Root_LOG:1,Root_ZIP:0,closed:true,reviewer_original_endpoint_calls:0},canonical_tests_executed:0,native_acceptance:false,final_acceptance:false};
};