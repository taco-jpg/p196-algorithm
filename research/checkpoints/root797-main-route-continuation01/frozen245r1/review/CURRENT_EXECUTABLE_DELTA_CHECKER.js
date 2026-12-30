function readPythonJsonConstant(text,name) {
  const line=text.split("\n").find(x=>x.startsWith(name+" = "));
  if(!line)throw Error("missing constant "+name);
  const raw=line.slice(name.length+3);let out="",quote=false,escaped=false;
  for(let i=0;i<raw.length;){
    const ch=raw[i];
    if(quote){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')quote=false;continue;}
    if(ch==='"'){quote=true;out+=ch;i++;continue;}
    if(/[A-Za-z_]/.test(ch)){const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));const t=m[0];const translated={None:"null",True:"true",False:"false"};if(!Object.hasOwn(translated,t))throw Error("non-Python-JSON bare token "+t);out+=translated[t];i+=t.length;continue;}
    out+=ch;i++;
  }
  if(quote||escaped)throw Error("unterminated constant");
  return JSON.parse(out);
}

function review245r1Executable(I, fingerprint, readConstant) {
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const D=JSON.parse(I.delta),oldTarget=readConstant(I.oldRunner,"TARGETS"),newTarget=readConstant(I.runner,"TARGETS");
 const expect={runner:"c4ce9d4d173620b1d3b979b45bb57da742e7f6d9",workflow:"e93eeaaaa8ea310b995e749a5740eb2af36868ef",source:"e592ff8e8c1bb77b556475259fd916a3a1a8105d",audit:"ccd5fc02686c89c3fb932f26fc770223aec13439",peer:"8ee3bc5f0b0194175927dedfaa77585b3c3cfcbb"};
 for(const [k,s] of [["runner",I.runner],["workflow",I.workflow],["source",I.source],["audit",I.audit],["peer",I.peer]])add(k+"_whole_pin",fingerprint(s).git_blob_sha1===expect[k],fingerprint(s));
 add("preimage_runner",fingerprint(I.oldRunner).git_blob_sha1===D.preimage.runner.git_blob_sha1,D.preimage.runner);
 add("preimage_workflow",fingerprint(I.oldWorkflow).git_blob_sha1===D.preimage.workflow.git_blob_sha1,D.preimage.workflow);
 for(const [label,old,cur,groups]of [["runner",I.oldRunner,I.runner,D.runner_groups],["workflow",I.oldWorkflow,I.workflow,D.workflow_groups]]){
   let f=old;for(const [i,g]of groups.entries()){add(label+"_before_unique_"+i,f.split(g.before).length===2,g.label);f=f.replace(g.before,g.after);}
   add(label+"_complete_forward",f===cur,"Exact whole-byte forward.");
   let r=cur;for(const [i,g]of [...groups].reverse().entries()){add(label+"_after_unique_"+i,r.split(g.after).length===2,g.label);r=r.replace(g.after,g.before);}
   add(label+"_complete_inverse",r===old,"Exact whole-byte inverse; unchanged engine paths inherit retained current coverage.");
 }
 add("exact_runner_one_group",D.runner_groups.length===1&&D.runner_group_count===1,D.runner_group_count);
 add("exact_workflow_two_groups",D.workflow_groups.length===2&&D.workflow_group_count===2,D.workflow_group_count);
 add("runner_edit_only_TARGETS",D.runner_groups.every(g=>g.before.startsWith("TARGETS = ")&&g.after.startsWith("TARGETS = ")&&g.before.endsWith("]\n")&&g.after.endsWith("]\n")),"No executable function, constant outside TARGETS, provider, parser, retry or finalization edit.");
 const oldHash=fingerprint(I.oldRunner).sha256,newHash=fingerprint(I.runner).sha256;
 add("workflow_only_exact_runner_hash_substitution",I.oldWorkflow.split(oldHash).join(newHash)===I.workflow&&I.oldWorkflow.split(oldHash).length===3,"Exactly bootstrap and approved-runner hash occurrences.");
 add("one_target",oldTarget.length===1&&newTarget.length===1,newTarget.length);
 const O=oldTarget[0],N=newTarget[0],allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
 const changed=Object.keys({...O,...N}).filter(k=>!eq(O[k],N[k]));
 add("exact_ten_changed_target_fields",eq(changed,allowed),changed);
 for(const k of Object.keys(O).filter(k=>!allowed.includes(k)))add("target_unchanged_"+k,eq(O[k],N[k]),k);
 const sf=fingerprint(I.source),af=fingerprint(I.audit),pf=fingerprint(I.peer),P=JSON.parse(I.peer);
 add("current_source_byte_sha_target_join",eq(N.source_pin,[sf.bytes,sf.sha256])&&N.source_git_sha1===sf.git_blob_sha1,sf);
 add("current_audit_byte_sha_target_join",eq(N.audit_pin,[af.bytes,af.sha256])&&N.audit_git_sha1===af.git_blob_sha1,af);
 add("source_peer_target_join",N.source_review_blob===pf.git_blob_sha1&&N.source_review_origin.blob_sha===pf.git_blob_sha1&&N.source_review_origin.bytes===pf.bytes&&N.source_review_origin.sha256===pf.sha256,pf);
 add("genuine_peer_correct_source",P.source.git_blob_sha1===sf.git_blob_sha1&&P.full_unchanged_audit.git_blob_sha1===af.git_blob_sha1,"Published Cap current99/9; no source review repeated.");
 add("genuine_peer_composed_prior_authority",P.prior_genuine_source_authority.git_blob_sha1==="6c3e7adea1f241dfe73c2813bc9d9a69d3823791"&&P.prior_genuine_source_authority.rerun===false&&P.independent_comparisons.total===99&&P.independent_assessments.total===9,"Retained172/22 plus current99/9.");
 add("actual_published_peer_path",N.source_review_publication==="0527f805c990a4628861c3204bb58362700e56c5"&&N.source_review_path===I.actualPeerPath&&I.actualPeerText===I.peer,I.actualPeerPath);
 add("correct_current_source_origin",N.source_origin_publication===N.source_review_publication&&N.source_origin_root==="research/checkpoints/four-small-base-future-filter-source245-prefreeze-repair01",N.source_origin_root);
 add("never_entered245_preserved",D.preimage.status==="NEVER_ENTERED_NO_NATIVE_RESULT"&&D.no_original245_failure_gate===true&&N.source_review_scope.includes("Old245 never entered native"),"No fabricated245 native failure or failure-cost gate.");
 const A=D.actual_executed_engine_baseline;
 add("actual_baseline_original_failed242",A.actual_head==="a3f8f5f48b821b93f422e0b7fb6698e18e2248e7"&&A.runner.git_blob_sha1==="cd5dc8ce3aff089082f9a3e672a65baa7c1183ce"&&A.baseline_source_was_failed_not_admitted===true,"Repaired242 is a separate admitted provider, not this engine baseline.");
 add("delta_current_bindings",D.current.runner.git_blob_sha1===expect.runner&&D.current.workflow.git_blob_sha1===expect.workflow&&D.current.source.git_blob_sha1===expect.source&&D.current.audit.git_blob_sha1===expect.audit&&D.current.genuine_source_peer.git_blob_sha1===expect.peer,"All five current immutable bindings.");
 add("no_runtime_actions_in_review",D.native===0&&D.provider===0&&D.ref===0,"Only source text and metadata reviewed.");
 return {schema:"p196-native245r1-current-executable-delta-review-v1",status:rows.every(x=>x.pass)?"PASS_EXECUTABLE_DELTA_FINAL_PACKET_PENDING":"FAIL",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,retained_unchanged_current_comparisons:513,retained_suites_rerun:false,current_source_suite_rerun:false,final_approval:false};
}
