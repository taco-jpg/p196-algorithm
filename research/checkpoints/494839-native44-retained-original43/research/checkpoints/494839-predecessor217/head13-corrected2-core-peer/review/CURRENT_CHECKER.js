function reviewHead13CorrectedCore(x,H) {
  const checks=[];
  const canon=v=>JSON.stringify(v,(_k,w)=>w&&typeof w==="object"&&!Array.isArray(w)?Object.fromEntries(Object.keys(w).sort().map(k=>[k,w[k]])):w);
  const eq=(a,b)=>canon(a)===canon(b);
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const occurrence=(s,t)=>t?s.split(t).length-1:0;
  const pyMap=(s,name)=>{
    const mark=name+" = ",start=s.indexOf(mark);
    if(start<0)throw Error("missing literal "+name);
    let i=start+mark.length,depth=0,inString=false,escape=false,end=-1;
    for(let j=i;j<s.length;j++){
      const c=s[j];
      if(inString){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')inString=false;continue;}
      if(c==='"'){inString=true;continue;}
      if(c==="{"||c==="[")depth++; if(c==="}"||c==="]"){depth--;if(depth===0){end=j+1;break;}}
    }
    if(end<0)throw Error("unclosed literal "+name);
    return JSON.parse(s.slice(i,end).replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));
  };
  for(const [key,v] of Object.entries(x.files)) {
    check("file-pin:"+key,eq(H.pin(v.text),pin3(v.pin)),v.pin.git_blob);
  }
  const old=x.files.baseline_controller.text,cur=x.files.controller.text;
  const ci=x.files.controller_inverse.value,a=x.files.api.value;
  check("controller-inverse-operation-count",ci.operations.length===9);
  let fwd=old;
  for(const [i,o] of ci.operations.entries()){
    check("controller-forward-unique:"+i,occurrence(fwd,o.before)===1,o.label);
    fwd=fwd.replace(o.before,o.after);
  }
  check("controller-forward-whole",fwd===cur);
  let rev=cur;
  for(const [i,o] of [...ci.operations].reverse().entries()){
    check("controller-reverse-unique:"+i,occurrence(rev,o.after)===1,o.label);
    rev=rev.replace(o.after,o.before);
  }
  check("controller-reverse-whole",rev===old);
  check("controller-old-pin",eq(pin3(ci.baseline),x.files.baseline_controller.pin));
  check("controller-new-pin",eq(pin3(ci.current),x.files.controller.pin));
  check("api-old-whole",a.constant_prefix.before+a.functions.filter(f=>f.before).map(f=>f.before.text).join("")===old);
  check("api-new-whole",a.constant_prefix.after+a.functions.map(f=>f.after.text).join("")===cur);
  const oldHeads=[...old.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)].map(m=>m[1]);
  const newHeads=[...cur.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)].map(m=>m[1]);
  check("api-old-order",eq(oldHeads,a.functions.filter(f=>f.before).map(f=>f.name)));
  check("api-new-order",eq(newHeads,a.functions.map(f=>f.name)));
  for(const f of a.functions) {
    for(const side of ["before","after"])if(f[side]){
      const b=f[side],whole=side==="before"?old:cur;
      check("api-pin:"+f.name+":"+side,eq(H.pin(b.text),pin3(b.pin)));
      check("api-span:"+f.name+":"+side,occurrence(whole,b.text)===1);
      check("api-line:"+f.name+":"+side,b.text.split("\n")[0]===b.declaration_line);
    }
    check("api-status:"+f.name,f.status==="ADDED"?!f.before:
      f.status==="UNCHANGED"?f.before.text===f.after.text:
      f.status==="CHANGED"&&f.before.text!==f.after.text);
  }
  check("api-counts",eq(a.counts,{before:41,after:42,unchanged:38,changed:3,added:1}));
  check("api-changed-functions",eq(a.functions.filter(f=>f.status==="CHANGED").map(f=>f.name),["validate_scope","authenticate_subject_history","main"]));
  check("api-added-function",eq(a.functions.filter(f=>f.status==="ADDED").map(f=>f.name),["authenticate_prior_head13_attempt"]));
  const beforeR=x.files.baseline_restoration.value,r=x.files.restoration.value,ri=x.files.restoration_inverse.value;
  check("restoration-op-count",ri.operations.length===11);
  let rforward=JSON.parse(JSON.stringify(beforeR));
  for(const [i,o] of ri.operations.entries()){
    check("restoration-before:"+o.key,Object.prototype.hasOwnProperty.call(rforward,o.key)===o.had_before&&(!o.had_before||eq(rforward[o.key],o.before)));
    rforward[o.key]=o.after;
  }
  check("restoration-forward-value",eq(rforward,r));
  check("restoration-forward-raw",JSON.stringify(rforward,null,2)+"\n"===x.files.restoration.text);
  let rback=JSON.parse(JSON.stringify(r));
  for(const o of [...ri.operations].reverse()){
    check("restoration-after:"+o.key,eq(rback[o.key],o.after));
    if(o.had_before)rback[o.key]=o.before;else delete rback[o.key];
  }
  check("restoration-reverse-value",eq(rback,beforeR));
  check("restoration-reverse-raw",JSON.stringify(rback,null,2)+"\n"===x.files.baseline_restoration.text);
  const changed=Object.keys({...beforeR,...r}).filter(k=>!eq(beforeR[k],r[k]));
  check("restoration-exact-field-set",eq(changed.slice().sort(),ri.operations.map(o=>o.key).sort()));
  const c=x.files.contract.value,p=x.files.projection.value,h=x.files.history.value;
  for(const k of c.invariant_fields)check("unchanged-field:"+k,eq(r[k],beforeR[k]));
  for(const k of ["schema","status","ready","required_synthetic_cases","source_checkpoint","source_checkpoint_role","official_success_authentication_basis"])
    check("unchanged-root-field:"+k,eq(r[k],beforeR[k]));
  check("current-inert",r.ready===false&&c.ready===false);
  check("contract-scope",eq(r.scope,c.scope)&&eq(p.scope,c.scope));
  check("scope-fixed",eq(r.scope,{subjects:2,original_dependencies:57,accepted191_dependencies:50,other_original_dependencies:7,total_modules:59,new_source_axiom_commands:6,planned_current_source_first_invocations:1,planned_observed_failure_repair_invocations:1,planned_qualification_gap_reverifications:0,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false}));
  check("fixtures37",r.required_synthetic_cases===37&&c.required_synthetic_cases===37);
  check("limits-contract",eq(r.limits,c.limits)&&eq(r.limits,beforeR.limits));
  check("subjects-contract",eq(r.subjects,c.subjects)&&eq(r.subjects,p.subjects));
  check("history-contract",eq(r.subject_history,h)&&eq(c.subject_history,x.files.history.pin)&&eq(p.subject_history,x.files.history.pin));
  check("prior-verification-contract",eq(r.prior_head13_verification,c.prior_head13_verification));
  const orig=[...r.foundation_bundle.selected,...r.original_objects],oldorig=[...beforeR.foundation_bundle.selected,...beforeR.original_objects];
  check("original-counts",r.foundation_bundle.selected.length===50&&r.original_objects.length===7&&new Set(orig.map(v=>v.module)).size===57);
  for(const row of orig)check("unchanged-original:"+row.module,eq(row,oldorig.find(v=>v.module===row.module)));
  check("projection-originals",eq(p.original_objects,r.original_objects)&&eq(p.foundation_selected,r.foundation_bundle.selected));
  check("projection-imports",eq(p.imports,r.imports)&&eq(p.external,r.external));
  check("projection-orders",eq(p.dependency_order,r.dependency_order)&&eq(p.original_order,r.original_order));
  const subjects=r.subjects.map(v=>v.module),originals=new Set(orig.map(v=>v.module)),external=new Set(r.external),reached=new Set();
  function visit(m){if(external.has(m)||reached.has(m))return;reached.add(m);for(const dep of r.imports[m]||[])visit(dep);}
  subjects.forEach(visit);
  check("graph59",reached.size===59&&Object.keys(r.imports).length===59&&[...reached].every(m=>subjects.includes(m)||originals.has(m)));
  check("subject-original-disjoint",subjects.every(m=>!originals.has(m)));
  const pos=new Map(r.dependency_order.map((m,i)=>[m,i]));
  check("order59",pos.size===59&&r.dependency_order.length===59&&[...reached].every(m=>pos.has(m)));
  for(const m of r.dependency_order)check("import-order:"+m,r.imports[m].every(d=>external.has(d)||pos.has(d)&&pos.get(d)<pos.get(m)));
  check("original-order",eq(r.original_order,r.dependency_order.filter(m=>originals.has(m))));
  const sourceFiles=[x.files.data,x.files.cover],prefix=a.constant_prefix.after;
  const previous=pyMap(prefix,"PREVIOUS_SOURCE_PINS"),priorStatus=pyMap(prefix,"SUBJECT_PRIOR_STATUS"),kinds=pyMap(prefix,"SUBJECT_VERIFICATION_KIND"),prep=pyMap(prefix,"SUBJECT_PREPARATION_KIND");
  const metadataPins=pyMap(prefix,"PRIOR_HEAD13_METADATA_PINS");
  check("header-history-pin",eq(pyMap(prefix,"SUBJECT_HISTORY_PIN"),x.files.history.pin));
  check("header-five-pins",eq(metadataPins,c.required_original_metadata)&&eq(metadataPins,a.prior_attempt_files));
  check("header-subjects",eq([...prefix.matchAll(/^    \("(P196[^"]+)", "([0-9a-f]{40})"\),$/gm)].slice(0,2).map(m=>[m[1],m[2]]),r.subjects.map(s=>[s.module,s.source.git_blob])));
  check("route-branch",prefix.includes('BRANCH = "'+c.runtime_routes.branch+'"'));
  check("route-gate",prefix.includes('GATE = "'+c.runtime_routes.owned_prefix+'"'));
  check("route-workflow",prefix.includes('WORKFLOW = "'+c.runtime_routes.workflow+'"'));
  for(let i=0;i<2;i++){
    const s=r.subjects[i],file=sourceFiles[i],history=h.subjects[i],original=x.files.prior_result.value.subjects[i];
    check("subject-source:"+i,eq(s.source,file.pin));
    check("subject-imports:"+i,eq([...file.text.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),r.imports[s.module]));
    const sourceNamespace=[...file.text.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]);
    check("subject-prints:"+i,sourceNamespace.length===1&&eq([...file.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:sourceNamespace[0]+"."+m[1]),s.axiom_commands));
    check("subject-history-source:"+i,eq(history.current_source,s.source)&&eq(history.previous_source,s.previous_source));
    check("subject-category:"+i,history.prior_status===s.prior_status&&s.prior_status===priorStatus[s.module]&&s.prior_status===original.status&&history.verification_kind===s.verification_kind&&s.verification_kind===kinds[s.module]&&history.preparation_kind===s.preparation_kind&&s.preparation_kind===prep[s.module]);
    check("subject-old-source:"+i,s.previous_source.git_blob===previous[s.module]&&previous[s.module]===original.source_git_blob);
    check("subject-changed-exact:"+i,(i===0)===(s.source.git_blob!==s.previous_source.git_blob)&&history.source_changed===(i===0)&&history.original_subject_invocation_observed===(i===0)&&history.original_failure_claimed===(i===0)&&history.new_source_invoked===false&&history.successful_original_recompile===false);
    check("subject-peer:"+i,r.source_reviews.some(v=>eq(v,history.source_peer)));
  }
  const oldResult=x.files.prior_result.value,auth=x.files.prior_auth.value,diag=x.files.prior_diagnostics.value,cust=x.files.prior_custody.value,pub=x.files.prior_publication.value,prior=r.prior_head13_verification;
  const docs={"PRIOR_HEAD13_RESULT.json":x.files.prior_result,"PRIOR_HEAD13_AUTHENTICATION.json":x.files.prior_auth,"PRIOR_HEAD13_DIAGNOSTICS.json":x.files.prior_diagnostics,"PRIOR_HEAD13_CUSTODY_HANDOFF.json":x.files.prior_custody,"PRIOR_HEAD13_PUBLICATION.json":x.files.prior_publication};
  for(const [filename,file] of Object.entries(docs)){
    check("prior-file-pin:"+filename,eq(metadataPins[filename],file.pin));
    check("prior-basename:"+filename,/^[A-Z][A-Z0-9_]*\.json$/.test(filename));
  }
  check("prior-five-metadata",Object.keys(metadataPins).length===5&&eq(metadataPins,prior.metadata_bindings)&&eq(metadataPins,h.prior_head13_metadata_bindings));
  check("prior-schema",prior.schema==="p196-head25-thirteen-cover-prior-attempt-v1"&&prior.status==="FULL_ORIGINAL_FAILURE_AND_BLOCKED_DEPENDENT_PRESERVED");
  const run={run_id:52141826805,job_id:161232338751,attempt:1,head:"849d49d9d2318b3e6a87a8c95c293b0678b71486"};
  check("prior-run",eq(prior.original_run,run)&&eq(h.original_head13_run,run));
  check("prior-result-schema",oldResult.schema==="p196-head25-thirteen-cover-two-source-verification-result-v1"&&oldResult.status==="SUBJECT_FAILURES_PRESERVED");
  check("prior-result-activation",oldResult.activation.commit===run.head&&oldResult.activation.run_id===String(run.run_id)&&oldResult.activation.run_attempt===run.attempt);
  check("prior-complete-process",oldResult.official_subjects===2&&oldResult.restored_original_count===57&&oldResult.native_invocations===1&&oldResult.completed_process_records===1&&oldResult.native_invocations_count_is_lower_bound===false&&eq(oldResult.started_without_final_process_record,[])&&eq(oldResult.successful_subjects,[])&&oldResult.subjects.length===2);
  check("prior-no-adoption",oldResult.canonical_acceptance===false&&oldResult.ledger_changed===false&&["old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","accepted_original_recompiles","native195_raw_objects_adopted"].every(k=>oldResult[k]===0));
  check("prior-complete-history",eq(oldResult.subject_history_authentication.prior_histories,prior.original_subject_history.subjects)&&eq(prior.original_subject_history,beforeR.subject_history)&&eq(oldResult.subjects,prior.original_subject_records)&&eq(oldResult.subjects,h.original_head13_subject_records));
  check("prior-history-schema",prior.original_subject_history.schema==="p196-head25-thirteen-cover-two-subject-history-v1"&&prior.original_subject_history.status==="EXPLICIT_TWO_FIRST_INVOCATIONS_NO_OBSERVED_FAILURE_CLAIM");
  check("prior-history-counts",eq(prior.original_subject_history.counts,{current_source_first_invocations:2,observed_failure_repair_invocations:0,qualification_gap_reverifications:0,accepted_original_recompiles:0}));
  check("prior-auth-schema",auth.schema==="p196-head13-original-authentication-v1"&&auth.passed===228&&eq(auth.failed,[])&&eq(auth.inputs.original_result,x.files.prior_result.pin));
  check("prior-auth-counts",eq(auth.counts,{subjects:2,original_imports:57,foundations:50,other_originals:7,source_invocations:1,successful:0,failed:1,blocked:1,accepted_print_reports:0,retained_text_groups:2,new_object_envelopes:0}));
  check("prior-auth-full-subjects",eq(auth.failed_subjects,oldResult.subjects.slice(0,1))&&eq(auth.blocked_subjects,oldResult.subjects.slice(1))&&eq(auth.successful_subjects,[])&&eq(auth.new_original_objects,[])&&auth.canonical_acceptance===false&&auth.ledger_adoption===false);
  const [data,cover]=oldResult.subjects;
  check("prior-subject-order",eq(oldResult.subjects.map(v=>v.module),subjects));
  check("prior-data-execution",data.status==="OFFICIAL_COMPILE_FAILED"&&data.execution.returncode===1&&data.execution.termination===null&&data.execution.wall_limit_seconds===1200&&data.execution.address_space_limit_bytes===6442450944&&!["object","axiom_audit","compressed_object","partial_object"].some(k=>k in data));
  check("prior-cover-uninvoked",cover.status==="BLOCKED_BY_FAILED_SUBJECT"&&eq(cover.unmet_dependencies,[data.module])&&!["execution","object","axiom_audit","compressed_object"].some(k=>k in cover));
  check("prior-diagnostic-schema",diag.schema==="p196-head13-original-diagnostics-v1"&&Object.entries(run).every(([k,v])=>diag[k]===v));
  check("prior-diagnostic-full-bindings",eq(diag.original_result,x.files.prior_result.pin)&&diag.source_module===data.module&&eq(diag.source,data.source)&&eq(diag.execution,data.execution)&&eq(diag.stdout,data.execution.stdout)&&eq(diag.stderr,data.execution.stderr)&&eq(diag.blocked,[cover])&&diag.accepted_new_sources===0&&diag.accepted_new_objects===0);
  check("prior-stdout-whole",eq(H.pin(diag.diagnostic),pin3(diag.stdout)));
  check("prior-custody-schema",cust.schema==="p196-head13-original-custody-handoff-v1"&&cust.candidate==="ca275f98f3a2e688628a49b8e35f8afe81ca5726"&&cust.sole_parent===run.head);
  check("prior-custody-pins",eq(cust.original_result,x.files.prior_result.pin)&&eq(cust.authentication,x.files.prior_auth.pin)&&eq(cust.diagnostics,x.files.prior_diagnostics.pin));
  check("prior-publication-schema",pub.schema==="p196-head13-original-custody-publication-v1"&&pub.status==="EXACT_EVIDENCE_REF_PUBLISHED_AND_READ_BACK");
  check("prior-publication-bindings",pub.commit===cust.candidate&&pub.tree===cust.tree&&pub.sole_parent===run.head&&eq(pub.handoff,x.files.prior_custody.pin)&&eq(pub.result,cust.original_result)&&eq(pub.authentication,cust.authentication));
  check("prior-publication-ref",pub.actual_ref.ref===pub.ref&&pub.ref==="refs/heads/research/494839-head25-thirteen-cover-evidence-52141826805"&&pub.actual_ref.object.sha===cust.candidate&&pub.canonical_acceptance===false&&pub.ledger_adoption===false);
  check("current-history-categories",h.schema==="p196-head25-thirteen-cover-two-subject-history-v2"&&h.status==="EXPLICIT_ONE_OBSERVED_FAILURE_REPAIR_AND_ONE_BLOCKED_FIRST_INVOCATION"&&eq(h.counts,{current_source_first_invocations:1,observed_failure_repair_invocations:1,qualification_gap_reverifications:0,accepted_original_recompiles:0}));
  check("current-history-no-promotion",h.canonical_acceptance===false&&h.ledger_adoption===false&&h.native195_raw_objects_adopted===0&&h.prior_subjects_must_be_disjoint===true);
  check("native33-result-binding",eq(h.original_native33_result,r.prior_recent_verifications.native33.original_result));
  const block=name=>a.functions.find(f=>f.name===name).after.text,main=block("main"),newAuth=block("authenticate_prior_head13_attempt");
  check("new-auth-pure",!/\b(?:open|git_blob|api_json|decode_object|copy_original|run_process|atomic_json|print)\s*\(/.test(newAuth)&&!/\b(?:Path|subprocess|urllib|requests|socket)\b/.test(newAuth));
  check("new-auth-no-source-acceptance",newAuth.includes('auth["new_original_objects"] == []')&&newAuth.includes('cover["status"] == "BLOCKED_BY_FAILED_SUBJECT"'));
  const orderTokens=['result["activation"] = validate_activation','manifest = strict_json(raw)','restored_modules = validate_scope(manifest)','verify_bytes(history_raw, SUBJECT_HISTORY_PIN','verify_bytes(metadata_raw, expected, "prior Head13 original metadata "','result["subject_history_authentication"] = authenticate_subject_history','result["authenticated_recent_originals"] = authenticate_head13_native33_originals','result["authenticated_forward_official_originals"] = authenticate_forward_official_originals','result["foundation"] = restore_foundation','original = decode_object','copy_original(original','selected official Forward raw identity mandatory before any subject invocation','both selected Native33 raw original identities verified','process = run_process'];
  let last=-1;
  for(const [i,t] of orderTokens.entries()){const at=main.indexOf(t);check("main-gate-order:"+i,at>last&&at>=0,t);last=at;}
  check("main-prior-config-pin",main.includes('cfg["prior_head13_metadata_bindings"] == PRIOR_HEAD13_METADATA_PINS'));
  check("main-finally-first-count",main.includes('"execution" in r and SUBJECT_VERIFICATION_KIND[r["module"]] == "CURRENT_SOURCE_FIRST_INVOCATION"'));
  check("main-finally-repair-count",main.includes('"CURRENT_SOURCE_REPAIR_AFTER_OBSERVED_FAILURE" for r in result["subjects"]'));
  check("main-lower-bound",main.includes('result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])'));
  check("main-explicit-prior-raw-gates",main.includes('"EXACT_BEFORE_INSTALL"')&&main.includes('require(all(r["raw_verification_completed"]'));
  const correction=x.files.regex_correction.value,initial=x.files.initial_controller.text;
  check("regex-history-pins",eq(correction.initial_controller,x.files.initial_controller.pin)&&eq(correction.current_controller,x.files.controller.pin));
  const start=initial.indexOf('for filename, expected in PRIOR_HEAD13_METADATA_PINS.items():');
  const posRegex=initial.indexOf(correction.operation.before,start);
  check("regex-corrected-region",start>=0&&posRegex>start&&initial.slice(0,posRegex)+initial.slice(posRegex).replace(correction.operation.before,correction.operation.after)===cur);
  const start2=cur.indexOf('for filename, expected in PRIOR_HEAD13_METADATA_PINS.items():');
  const pos2=cur.indexOf(correction.operation.after,start2);
  check("regex-inverse-region",pos2>start2&&cur.slice(0,pos2)+cur.slice(pos2).replace(correction.operation.after,correction.operation.before)===initial);
  check("regex-unchanged-functions",a.functions.filter(f=>f.name!=="main").every(f=>initial.includes(f.after.text)));
  check("baseline-original-qualification",r.original_objects.every(v=>eq(v.qualification,beforeR.original_objects.find(w=>w.module===v.module).qualification)));
  return {schema:"p196-head13-corrected2-core-independent-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,old_blocks:41,current_blocks:42,unchanged_blocks:38,changed_blocks:3,new_blocks:1,controller_inverse_regions:9,restoration_inverse_fields:11,original_rows:57,graph_modules:59,subjects:2,prints:6,required_fixtures:37},failed:checks.filter(c=>!c.pass),checks,execution:{subject_controller_calls:0,python_ast_calls:0,fixture_calls:0,native_calls:0,original_endpoint_calls:0,raw_object_operations:0,activation:0}};
}