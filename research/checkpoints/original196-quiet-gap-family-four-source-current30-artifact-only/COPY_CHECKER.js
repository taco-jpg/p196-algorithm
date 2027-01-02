function checkFamilyCopyRecords(B, H, hashBytes) {
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const rows=[], yes=(label,ok)=>{rows.push({label,pass:!!ok});},eq=(label,x,y)=>yes(label,canon(x)===canon(y));
  const J=k=>JSON.parse(B[k].text),I=k=>B[k].identity,pl=J("family_copy_policy"),p=J("family_provider_row");
  const old=J("current33_providers"), all=old.accepted_pairs.concat(old.compiled_proof_providers);
  const omitted=new Set(pl.current_context.omitted_from_installation);
  const current=all.filter(x=>!omitted.has(x.module)).concat([p]);
  const d=Object.fromEntries(Object.entries(pl.original_evidence).map(([k,pin])=>{
    const key={receipt:"family_receipt",adoption:"family_adoption",original_manifest:"family_original_manifest",
      original_source_catalog:"family_original_catalog",original_provider_catalog:"family_original_providers",original_binding:"family_original_binding"}[k];
    eq("original pinned full text "+k,H(B[key].text),pin); return[k,J(key)];
  }));
  const r=d.receipt,a=d.adoption,om=d.original_manifest,oc=d.original_source_catalog,op=d.original_provider_catalog,b=d.original_binding;
  const o=pl.original,baseM=J("current33_manifest"),safe=all.find(x=>x.module.endsWith(".HistoryTenBadSafeAncestry"));
  eq("current copied count",current.length,30);eq("prior copied count",current.slice(0,-1).length,29);
  eq("family direct accepted parent",p.imports,[safe.module]);yes("family source distinct",!current.slice(0,-1).some(x=>x.module===p.module));
  eq("original frozen status",om.status,"ROOT_FROZEN_FOR_ONE_EXECUTION");
  eq("original repository",om.repository,baseM.repository);eq("original branch",om.branch,baseM.branch);
  eq("original controller",om.controller_identity,o.controller);eq("original catalogue pin",om.source_catalog,pl.original_evidence.original_source_catalog);
  eq("original provider catalogue pin",om.provider_catalog,pl.original_evidence.original_provider_catalog);
  eq("original owner",om.owner_anchor,o.owner_anchor);eq("original runtime",om.runtime,baseM.runtime);eq("original checker",om.checker,baseM.checker);
  eq("original limits",om.limits,baseM.limits);eq("original axiom policy",om.allowed_axioms,baseM.allowed_axioms);
  eq("original standard catalogue",om.standard_object_catalog,baseM.standard_object_catalog);
  eq("original provider counts",[op.count,op.required_union,op.unused_providers,op.accepted_pairs.length,op.compiled_proof_providers.length],[16,16,0,10,6]);
  const projection=op.accepted_pairs.concat(op.compiled_proof_providers).map(x=>Object.fromEntries(["module","source","object","imports","transport"].map(k=>[k,x[k]])));
  eq("literal original16 tuple projection",projection,pl.original_provider_projection);
  for(const q of projection){
    const found=current.slice(0,-1).find(x=>x.module===q.module);
    eq("current exact historical tuple "+q.module,found&&Object.fromEntries(Object.keys(q).map(k=>[k,found[k]])),q);
  }
  eq("one original source",[oc.source_count,oc.sources.length],[1,1]);const target=oc.sources[0];
  for(const [k,v] of Object.entries({module:p.module,source_identity:p.source,imports:p.imports,entry_kind:"FRESH_ORIGINAL",native_entries_at_preparation:0,
    full_source_utf8:r.exact_source_utf8,expected_audit_count:5,expected_imported_audit_count:5,exact_ordered_audit_names:p.ordered_audits,
    exact_ordered_imported_audit_names:p.imported_full_type_names,imported_audit_source_identity:p.imported_full_type_driver,imported_audit_source_utf8:r.imported_audit_source_utf8}))
    eq("original selected row "+k,target[k],v);
  eq("original source full identity",H(r.exact_source_utf8),p.source);
  eq("original driver full identity",H(r.imported_audit_source_utf8),p.imported_full_type_driver);
  eq("original source imports",[...r.exact_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),p.imports);
  const PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
  for(const[k,v]of Object.entries({schema:"FFBA_ROOT361_ORIGINAL_TARGET_V1",status:PASS,verification_status:PASS,invocations:1,module:p.module,
    source:p.source,source_after:p.source,object:p.object,imports:p.imports,source_catalog:pl.original_evidence.original_source_catalog,source_catalog_index:0,
    input_manifest:pl.original_evidence.original_manifest,source_commit:o.head,accepted_provider_compiles:0,accepted_provider_replays:0,
    provider_source_objects_unchanged:true,compile_preserved_before_checker:true,transport_status:"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"}))
    eq("original receipt "+k,r[k],v);
  yes("original invocation integer",Number.isInteger(r.invocations));
  const rt=r.runtime_integrity_before;eq("before/after runtime",rt,r.runtime_integrity_after);
  eq("standard count",[rt.status,rt.standard_object_count],["EXACT",1471]);
  eq("standard bytes pin",rt.standard_catalog,baseM.standard_object_catalog);
  eq("compiler binary",rt.lean_sha256,baseM.runtime.lean_binary_sha256);
  const copyRuntime=old.runtime;eq("checker binary",rt.checker_identity.sha256,copyRuntime.checker_sha256);
  const context=o.runtime_root+"/context", rel=p.module.replaceAll(".","/");
  const commands={
    compile:[o.runtime_root+"/lean-4.19.0-linux/bin/lean","-j1","-o",context+"/"+rel+".olean",rel+".lean"],
    official_checker:[o.runtime_root+"/lean4checker/.lake/build/bin/lean4checker","-v",p.module],
    imported_axiom_audit:[o.runtime_root+"/lean-4.19.0-linux/bin/lean","-j1",o.runtime_root+"/Audit1.lean"]};
  eq("exact three stages",Object.keys(r.stages).sort(),Object.keys(commands).sort());
  for(const [k,argv] of Object.entries(commands)){
    const s=r.stages[k];eq(k+" argv",s.argv,argv);eq(k+" cwd",s.cwd,context);
    eq(k+" original process",[s.exit_code,s.wall_timeout,s.process_created,s.status],[0,false,true,"COLLECTED"]);
    yes(k+" bounded elapsed",s.elapsed_seconds>=0&&s.elapsed_seconds<=baseM.limits.per_process_seconds);
    eq(k+" complete stdout",H(s.stdout),s.stdout_identity);eq(k+" complete stderr",H(s.stderr),s.stderr_identity);
  }
  eq("exact same original object",r.object_versions,[{stage:"compile",identity:p.object,path:o.runtime_root+"/quarantine/"+p.source.git_blob+"/compile.olean"}]);
  function audit(stage,names){
    const re=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs,reports=[];
    for(const m of (stage.stdout+"\n"+stage.stderr).matchAll(re))reports.push({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
    return {passed:stage.exit_code===0&&!stage.wall_timeout&&canon(reports.map(x=>x.name))===canon(names)&&reports.every(x=>x.axioms.every(y=>baseM.allowed_axioms.includes(y))),reports,expected:names};
  }
  eq("original report counts",[r.expected_public_theorem_audits,r.expected_imported_axiom_reports],[5,5]);
  eq("actual inline output parse",r.inline_axiom_audit,audit(r.stages.compile,p.ordered_audits));
  eq("actual imported output parse",r.imported_axiom_audit,audit(r.stages.imported_axiom_audit,p.imported_full_type_names));
  yes("both original reports passed",r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true);
  eq("full types Root adoption",r.imported_api_type_checks,a.full_types);
  eq("complete types driver",[r.imported_api_type_checks.passed,r.imported_api_type_checks.names,r.imported_api_type_checks.source],[true,p.imported_full_type_names,p.imported_full_type_driver]);
  const expectedBinding={
    schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:baseM.repository,branch:baseM.branch,
    run_id:String(o.run),run_attempt:1,head:o.head,workflow_id:o.workflow_id,workflow_path:om.workflow_path,job_id:o.job,job_name:om.workflow_job_name,
    owner_anchor:om.owner_anchor,claim_marker:om.claim_marker,manifest:pl.original_evidence.original_manifest,controller:om.controller_identity,
    source_catalog:pl.original_evidence.original_source_catalog,provider_catalog:pl.original_evidence.original_provider_catalog,
    module:p.module,source:p.source,ordered_audits:p.ordered_audits,verification_scope:target.verification_scope,proof_claim:target.proof_claim,max_original_compiler_entries:1,
    probe_artifact:o.probe_artifact,initial_context_artifact:o.initial_context_artifact,
    direct_project_dependency_plan:[{kind:"COPIED_EXACT_PROVIDER",module:safe.module,source:safe.source,object:safe.object}],
    fresh_dependency_policy:om.fresh_dependency_policy,excluded_prior_sources:om.excluded_prior_source_ids,
    prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,
    global_entry_path:om.global_source_entry_prefix+"/"+p.source.git_blob+".json"};
  eq("exact complete31 binding",b,expectedBinding);eq("original binding cardinality",[Object.keys(b).length,Object.keys(expectedBinding).length],[31,31]);
  const entry=r.original_entry;
  for(const[k,v]of Object.entries({binding:b,binding_identity:pl.original_evidence.original_binding,binding_path:b.global_entry_path,commit:o.binding_commit,
    created_by_this_controller:false,repository_write_by_runner:false,readback_complete:true,source_invocations:0,local_status:"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",
    once_only_claim_remains_held_on_any_failure:true}))eq("original first-entry "+k,entry[k],v);
  const expectedCreate={source_git_blob:p.source.git_blob,tool:"mcp__codex_apps__github_create_file",
    request:{repository_full_name:baseM.repository,branch:baseM.branch,path:b.global_entry_path,content_identity:pl.original_evidence.original_binding,sha_argument_supplied:false},
    response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:o.binding_commit}};
  eq("supported original create projection",entry.creation_authority.original_connector_record,expectedCreate);
  for(const[k,v]of Object.entries({commit:o.binding_commit,single_added_file_commit_verified:true,creation_method_authority:"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",HTTP_status_not_exposed_by_connector:true}))
    eq("supported create authority "+k,entry.creation_authority[k],v);
  for(const[k,v]of Object.entries({source_entry_claim_created:true,root_original_binding_exists:true,source_entry_claim_created_by_runner:false,
    root_original_binding_validated:true,local_exclusive_intent_created:true,source_entry_claim_creation_authority:"ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"}))
    eq("original entered receipt flag "+k,r[k],v);
  eq("original resolved Safe parent",entry.resolved_project_providers_before_entry,[{...expectedBinding.direct_project_dependency_plan[0],resolution:"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"}]);
  for(const[k,role]of [["compile_carrier","compile_carrier"],["final_carrier","result_carrier"]]){
    const x=r[k];eq(k+" complete adoption join",x,a[role]);eq(k+" original run/head",[x.run,x.head],[String(o.run),o.head]);
    yes(k+" actual artifact",Number.isInteger(x.artifact_id)&&x.artifact_id>0);eq(k+" successful immutable transport",[x.immutable_overwrite,x.transport.exit_code,x.transport.wall_timeout],[false,0,false]);eq(k+" package",x.transport.package,x.package);
  }
  for(const[k,v]of Object.entries({schema:"P196_QUIET_GAP_FAMILY_ORIGINAL_ADOPTION_V1",status:"ACCEPTED_ORIGINAL_COMPILE_KERNEL_AND_TYPED_IMPORTED_AUDITS",run:o.run,job:o.job,head:o.head,
    module:p.module,source:p.source,object:p.object,original_receipt:pl.original_evidence.receipt,source_invocations:1,accepted_source_replays:0,public_theorems:5,
    inline_audit:r.inline_axiom_audit,imported_audit:r.imported_axiom_audit,P196:"OPEN"}))eq("Root adoption "+k,a[k],v);
  eq("copied receipt and adoption",[p.qualified_receipt,p.root_adoption],[pl.original_evidence.receipt,pl.original_evidence.adoption]);
  const originalCount=rows.length;
  const names={transport_receipt:"family_transport_receipt",transport_manifest:"family_transport_manifest",reconstruction:"family_reconstruction",physical_response:"family_physical",qualification:"family_qualification"};
  const pd=Object.fromEntries(Object.entries(pl.physical_evidence).map(([k,pin])=>{
    eq("physical full-text pin "+k,H(B[names[k]].text),pin);return[k,J(names[k])];
  }));
  const t=pd.transport_receipt,tm=pd.transport_manifest,rc=pd.reconstruction,ph=pd.physical_response,q=pd.qualification,plan=pl.transport,carrier=r.compile_carrier,pins=pl.physical_evidence;
  for(const[k,v]of Object.entries({schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_MANIFEST_V1",status:"ROOT_FROZEN_FOR_ONE_TRANSPORT",repository:baseM.repository,prefix:plan.prefix,
    workflow_path:plan.workflow_path,controller:plan.controller,limits:plan.limits,distinct_root_review:plan.root_review,source:p.source,object:p.object,
    original_receipt:pl.original_evidence.receipt,root_adoption:pl.original_evidence.adoption,no_proof_execution:true,allowed_members:plan.allowed_members}))eq("transport frozen "+k,tm[k],v);
  for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"]){eq("frozen original carrier "+k,tm[k],carrier[k]);eq("transport original carrier "+k,t[k],carrier[k]);}
  eq("transport original origin",[tm.original_run,t.original_run,tm.original_head,t.original_head],[o.run,o.run,o.head,o.head]);
  eq("sole object member",[tm.object_member,t.extracted_member],["object/"+rel+".olean","object/"+rel+".olean"]);
  for(const[k,v]of Object.entries({schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",repository:baseM.repository,source:p.source,object:p.object,
    current_run:String(plan.run),current_attempt:1,current_head:plan.head,manifest:pins.transport_manifest,controller:plan.controller,
    original_full_PASS_receipt:pl.original_evidence.receipt,Root_adoption:pl.original_evidence.adoption,limits:plan.limits}))eq("transport receipt "+k,t[k],v);
  yes("transport finite wall",t.elapsed_seconds>=0&&t.elapsed_seconds<plan.limits.wall_seconds);
  eq("four actual request records",t.requests.map(x=>[x.label,x.method,x.status,x.authorization_attached]),
    [["activation_commit","GET",200,true],["artifact_metadata","GET",200,true],["artifact_zip","GET",302,true],["signed_artifact_zip","GET",200,false]]);
  eq("signed ZIP length",t.requests.at(-1).bytes,carrier.outer_archive.bytes);eq("no auth forwarded",t.signed_redirect_authorization_forwarded,false);
  for(const k of ["compiler_invocations","checker_invocations","source_entries","original_job_log_endpoint_reads","repository_mutations","provider_rebuilds","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"])
    yes("transport zero "+k,Number.isInteger(t[k])&&t[k]===0);
  const meta=t.artifact_metadata;
  eq("actual original artifact",[meta.id,meta.name,meta.size_in_bytes,meta.digest,meta.expired,meta.workflow_run.id,meta.workflow_run.head_sha,meta.workflow_run.head_branch],
    [carrier.artifact_id,carrier.artifact_name,carrier.outer_archive.bytes,"sha256:"+carrier.outer_archive.sha256,false,o.run,o.head,baseM.branch]);
  eq("allowed exact member set",t.tar_members.map(x=>x.name).sort(),plan.allowed_members);
  yes("bounded member/tar sizes",t.tar_members.length<=plan.limits.members&&t.tar_bytes<=plan.limits.tar_bytes);
  eq("sole object size",t.tar_members.filter(x=>x.name===tm.object_member),[{bytes:p.object.bytes,name:tm.object_member}]);
  eq("36 bounded RAW chunks",[t.chunk_bytes,t.chunk_count],[plan.chunk_bytes,plan.chunks]);yes("RAW chunks under cap",t.chunk_count<=plan.limits.maximum_chunks);
  for(const[k,v]of Object.entries({schema:"P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1",mode:"RAW_GIT",run:plan.run,job:plan.job,head:plan.head,object:p.object,
    receipt:pins.transport_receipt,manifest:pins.transport_manifest,original_receipt:pl.original_evidence.receipt,root_adoption:pl.original_evidence.adoption,frames:plan.frames,
    all_byte_hashes_exact:true,physical_readback_pending:true,no_new_mathematical_credit:true}))eq("historical reconstruction "+k,rc[k],v);
  eq("complete reconstruction chunk count",rc.chunks.length,plan.chunks);
  eq("supported physical request",ph.request,{repository_full_name:baseM.repository,path:plan.path,ref:plan.commit,encoding:"base64"});
  eq("supported response no error",ph.response.isError,false);
  const content=ph.response.structuredContent;
  eq("physical response metadata",[content.encoding,content.sha,content.display_url],["base64",p.object.git_blob,"https://github.com/"+baseM.repository+"/blob/"+plan.commit+"/"+plan.path]);
  yes("physical content string",typeof content.content==="string");
  const raw=decodeFamilyBase64(content.content);
  eq("complete physical RAW identity",hashBytes(raw),p.object);
  for(let i=0;i<rc.chunks.length;i++){
    const size=i+1<plan.chunks?plan.chunk_bytes:plan.last_chunk_bytes,bytes=raw.slice(i*plan.chunk_bytes,i*plan.chunk_bytes+size);
    eq("RAW reconstruction chunk "+(i+1),rc.chunks[i],{index:i+1,offset:i*plan.chunk_bytes,bytes:size,sha256:hashBytes(bytes).sha256});
  }
  for(const[k,v]of Object.entries({schema:"P196_EXACT_FAMILY_RAW_PHYSICAL_QUALIFICATION_V1",status:"FULL_SUPPORTED_RAW_GIT_READBACK_VERIFIED",module:p.module,source:p.source,object:p.object,
    mode:"RAW_GIT",repository:baseM.repository,path:plan.path,ref:plan.commit,payload_commit:plan.commit,original_receipt:pl.original_evidence.receipt,root_adoption:pl.original_evidence.adoption,
    complete_supported_response:pins.physical_response,readback_encoding:"base64",complete_decoded_bytes:raw.length,all_three_identities_verified:true,physical_readback_pending:false,
    accepted_source_compiles:0,accepted_source_replays:0,original_proof_log_reads:0,new_transport_endpoint:"CONSUMED_COMPLETE_DO_NOT_REPEAT",P196:"OPEN"}))eq("later physical qualification "+k,q[k],v);
  for(const[k,v]of Object.entries({run:plan.run,job:plan.job,head:plan.head,manifest:pins.transport_manifest,original_receipt:pins.transport_receipt,reconstruction:pins.reconstruction}))
    eq("later physical transport join "+k,q.transport[k],v);
  for(const[k,v]of Object.entries({transport:{kind:"RAW_GIT",payload:p.object},transport_receipt:pins.transport_receipt,physical_readback:pins.physical_response,
    materialization:pins.reconstruction,physical_qualification:pins.qualification,physical_path:plan.path,physical_commit:plan.commit,original_transport_manifest:pins.transport_manifest,
    physical_copy_available:true,compiler_invocations_in_current_context:0,checker_replays_in_current_context:0}))eq("current copied row "+k,p[k],v);
  return {schema:"P196_FAMILY_CURRENT30_ACTUAL_ORIGINAL_PHYSICAL_CHECKS_V1",original_checks:originalCount,physical_checks:rows.length-originalCount,checks:rows.length,failed:rows.filter(x=>!x.pass),rows,python_executed:false,native_executed:false};
}
function decodeFamilyBase64(text) {
  const s=text.replace(/\s+/g,"");
  if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("physical base64 syntax");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
  for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
    out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);}
  return out;
}

