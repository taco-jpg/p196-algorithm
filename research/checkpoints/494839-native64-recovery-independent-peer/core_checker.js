
function reviewRecovery64(ctx,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass)=>checks.push({id,pass:!!pass});
 const same=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const I=ctx.inverse,S=ctx.script,W=ctx.workflow,T=ctx.template;
 const count=(s,x)=>x?s.split(x).length-1:0;
 for(const [kind,current,prior]of [["script",S,ctx.old_script],["workflow",W,ctx.old_workflow]]){
  const inv=I[kind];
  check(kind+":before_raw",inv.before_text===prior&&same(H.textPin(prior),inv.before));
  check(kind+":after_raw",inv.after_text===current&&same(H.textPin(current),inv.after));
  let forward=prior;
  for(let i=0;i<inv.ordered_edits.length;i++){
   const e=inv.ordered_edits[i];
   check(kind+":forward_count:"+i,count(forward,e.old)===e.count);
   forward=forward.split(e.old).join(e.new);
  }
  check(kind+":whole_forward",forward===current);
  let reverse=current;
  for(let i=inv.ordered_edits.length-1;i>=0;i--){
   const e=inv.ordered_edits[i];
   check(kind+":reverse_count:"+i,count(reverse,e.new)===e.count);
   reverse=reverse.split(e.new).join(e.old);
  }
  check(kind+":whole_reverse",reverse===prior);
 }
 check("template:after",I.template.after_text===JSON.stringify(T,null,2)+"\n"&&same(H.textPin(I.template.after_text),I.template.after));
 check("template:before",same(H.textPin(I.template.before_text),I.template.before)&&I.template.reverse==="RESTORE_EXACT_BEFORE_TEXT");
 const expected={REPO:"taco-jpg/p196-algorithm",RUN:52899638109,JOB:163771010839,HEAD:"de643e2ee28598ec1c566d301696a7cda7c55a25",ARTIFACT:18302819255,SIZE:31382091,DIGEST:"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e",MAX_JOB_LOG_BYTES:67108864,CONTROL:"research/checkpoints/494839-native64-recovery/ACTIVATE.json",WORKFLOW:".github/workflows/research-494839-native64-evidence-recovery.yml",OUT:"research/checkpoints/494839-native64-original"};
 const constants={};
 for(const m of S.matchAll(/^([A-Z_]+)=(.+)$/gm)){try{constants[m[1]]=JSON.parse(m[2]);}catch{}}
 for(const [k,v]of Object.entries(expected))check("constant:"+k,constants[k]===v);
 const fields={original_run:expected.RUN,original_job:expected.JOB,original_head:expected.HEAD,original_run_attempt:1,artifact_id:expected.ARTIFACT,artifact_bytes:expected.SIZE,artifact_sha256:expected.DIGEST};
 for(const[k,v]of Object.entries(fields))check("template:"+k,T[k]===v);
 check("template:disabled",T.status==="DISABLED_PREPARATION_TEMPLATE"&&T.expected_parent===null&&T.independent_peer===null);
 check("template:script",same(T.script,H.textPin(S)));
 check("template:workflow",same(T.workflow,H.textPin(W)));
 for(const k of ["source_invocations","provider_invocations","ref_updates_by_recovery"])check("template:"+k,T[k]===0);
 check("template:unknown_original",T.original_source_invocations===null);
 check("template:log",eq(T.job_log_capture,{api_requests:1,maximum_bytes:67108864,automatic_retry:false,optional:true,token_removed_on_redirect:true}));
 function spans(s){
  const starts=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)/gm)].map(x=>({name:x[1],at:x.index}));
  const stop=s.indexOf('if __name__=="__main__":');
  return starts.map((x,i)=>({...x,body:s.slice(x.at,i+1<starts.length?starts[i+1].at:stop)}));
 }
 const oldDefs=spans(ctx.old_script),newDefs=spans(S),newMap=new Map(newDefs.map(x=>[x.name,x.body]));
 for(const d of oldDefs)if(d.name!=="main")check("preserved_definition:"+d.name,newMap.get(d.name)===d.body);
 check("definition_addition",eq(newDefs.filter(x=>!oldDefs.some(y=>y.name===x.name)).map(x=>x.name),["download_job_log"]));
 const tail=s=>s.slice(s.indexOf('if __name__=="__main__":'));
 check("failure_tail",tail(S)===tail(ctx.old_script));
 const guards=[
 ["repository",'need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")'],
 ["no_recovery_rerun",'need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Recovery rerun disabled")'],
 ["script_exact",'need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script pin differs")'],
 ["authorization",'need(control["status"]=="ROOT_AUTHORIZED_NATIVE64_EVIDENCE_RECOVERY","Recovery not authorized")'],
 ["one_parent",'need([p["sha"] for p in head["parents"]]==[parent],"Activation parent differs")'],
 ["activation_only",'need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob,"Activation must change only control")'],
 ["run_exact",'need(run["head_sha"]==HEAD and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="failure","Original run differs")'],
 ["job_exact",'selected=[j for j in jobs["jobs"] if j["id"]==JOB]'],
 ["job_terminal",'need(len(selected)==1 and selected[0]["status"]=="completed","Original job differs")'],
 ["archive_metadata",'need(artifact["size_in_bytes"]==SIZE and not artifact["expired"] and artifact["digest"]=="sha256:"+DIGEST,"Artifact metadata differs")'],
 ["archive_owner",'need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD,"Artifact owner differs")'],
 ["archive_bytes",'need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")'],
 ["archive_bound",'need(0<len(members)<=20000 and sum(x.file_size for x in members)<=536870912,"Archive bound exceeded")'],
 ["member_size",'need(len(raw)==item.file_size,"Member size differs")'],
 ["member_duplicate",'need(str(path)==name and name not in names,"Duplicate or noncanonical member path")'],
 ["member_symlink",'need(not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16),"Encrypted or symlink member")'],
 ["publish_identity",'need(value["sha"]==p["git_blob"],"Published blob differs")'],
 ["member_full",'p=preserve("members/"+item.filename,raw)'],
 ["archive_full",'archive_pin=preserve("archive/NATIVE64_ORIGINAL.zip",data)'],
 ["batch_optional",'original_results=batch.get("results") if isinstance(batch,dict) else None'],
 ["no_adoption",'"original_run_rerun":False,"canonical_adoption":False'],
 ["detached_commit",'commit=api("/git/commits",{"message":"research: preserve original Native64 evidence without proof replay",']
 ];
 for(const[id,txt]of guards)check("guard:"+id,S.includes(txt));
 check("log_call_once",count(S,"job_log_raw,job_log_capture=download_job_log()")===1);
 check("log_after_all_members",S.indexOf("job_log_raw,job_log_capture=download_job_log()")>S.indexOf('if basename=="SOURCE_CONSUMED.json": consumed.append(item.filename)'));
 const log=newMap.get("download_job_log");
 for(const[id,txt]of [
 ["bound_plus_one","response.read(MAX_JOB_LOG_BYTES+1)"],
 ["too_large",'capture["status"]="UNAVAILABLE_SIZE_BOUND_EXCEEDED"'],
 ["length_exact",'need(declared.isdigit() and int(declared)==len(data),"Original log response was incomplete")'],
 ["empty",'capture["status"]="UNAVAILABLE_EMPTY_RESPONSE"'],
 ["single_no_redirect","urllib.request.build_opener(NoRedirect).open(req,timeout=120)"],
 ["redirect_https",'need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid original log redirect")'],
 ["redirect_no_token","urllib.request.urlopen(urllib.request.Request(parsed.geturl()),timeout=180)"],
 ["request_failure",'capture["status"]="UNAVAILABLE_REQUEST_FAILED"'],
 ["no_error_secret",'capture["error_type"]=type(exc).__name__'],
 ["bounded_result","return None,capture"]])check("log:"+id,log.includes(txt));
 check("log:single_api_request",count(log,".open(req,timeout=120)")===1);
 check("log:single_signed_request",count(log,"urllib.request.urlopen(")===1);
 check("log:optional_request_errors",log.includes("except Exception as exc:")&&log.endsWith("        return None,capture\n\n"));
 check("log:preserve_flag_after_blob",S.indexOf('job_log_capture["full_log_preserved"]=True')>S.indexOf('job_log_capture["blob"]=preserve("logs/ORIGINAL_JOB.log",job_log_raw)'));
 check("log:capture_always_published",S.includes('metadata["ORIGINAL_JOB_LOG_CAPTURE.json"]=preserve("metadata/ORIGINAL_JOB_LOG_CAPTURE.json",serial(job_log_capture))'));
 check("no_execution_imports",!/^import .*\b(?:subprocess|multiprocessing|importlib)\b/m.test(S)&&!S.includes("os.system")&&!S.includes("Popen(")&&!S.includes("exec(")&&!S.includes("eval("));
 check("no_source_load",!S.includes(".olean")&&!S.includes("install_runtime(")&&!S.includes("restore(")&&!S.includes("invoke("));
 check("no_ref_mutation",!S.includes('"/git/refs"')&&!S.includes('"PATCH"')&&!S.includes('"PUT"')&&!S.includes('"DELETE"'));
 check("workflow:activation_path",W.includes("      - "+expected.CONTROL));
 check("workflow:single_attempt",W.includes("if: github.run_attempt == 1"));
 check("workflow:no_checkout",!W.includes("actions/checkout")&&!W.includes("uses:"));
 check("workflow:bounds",W.includes("timeout-minutes: 25")&&W.includes("cancel-in-progress: false"));
 check("workflow:script_git",count(W,H.textPin(S).git_blob)===2);
 check("workflow:script_size",W.includes("assert len(data) == "+H.textPin(S).bytes));
 check("workflow:script_sha256",W.includes('assert hashlib.sha256(data).hexdigest() == "'+H.textPin(S).sha256+'"'));
 check("workflow:exclusive_write",W.includes("with open('recover_original.py', 'xb')"));
 check("workflow:only_python_entry",W.includes("run: python3 recover_original.py "+H.textPin(S).git_blob)&&!W.includes("lake ")&&!W.includes("lean "));
 return{schema:"P196_NATIVE64_RECOVERY_INDEPENDENT_STATIC_CHECKS_V1",counts:{checks:checks.length,failures:checks.filter(x=>!x.pass).length},checks,failures:checks.filter(x=>!x.pass),execution:{reviewed_script:0,network_endpoints:0,source:0,provider:0,workflow:0,refs:0}};
}
