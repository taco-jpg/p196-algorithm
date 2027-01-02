function firstSixPredicateInputs(controller,M,providers,docMap,H) {
  const readback=[];
  const eq=(a,b)=>JSON.stringify(Object.keys(a).sort().map(k=>[k,a[k]]))===JSON.stringify(Object.keys(b).sort().map(k=>[k,b[k]]));
  const text=pin=>{const d=docMap[pin.git_blob];if(!d)throw Error("Missing immutable text "+pin.git_blob);if(!eq(H(d.utf8),pin))throw Error("Immutable identity mismatch "+pin.git_blob);readback.push(pin);return d.utf8;};
  const literal=name=>{const m=controller.match(new RegExp("^"+name+" = (\\{[^\\n]+\\})$","m"));if(!m)throw Error("Missing exact literal binding "+name);return JSON.parse(m[1]);};
  const embedded=name=>{const quoted=controller.match(new RegExp("^"+name+" = json\\.loads\\((\\\"[^\\n]*\\\")\\)$","m"));if(quoted)return JSON.parse(JSON.parse(quoted[1]));const m=controller.match(new RegExp("^"+name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)","m"));if(!m)throw Error("Missing exact embedded binding "+name);return JSON.parse(m[1]);};
  const currentPins=embedded("CURRENT17_PROOF_EVIDENCE_PINS"),genericPins=embedded("STAGE33_GENERIC_EVIDENCE_PINS");
  const current17=Object.fromEntries(Object.entries(currentPins).map(([n,p])=>[n,JSON.parse(text(p))]));
  const generic=Object.fromEntries(Object.entries(genericPins).map(([n,p])=>{
    let s=text(p);
    if(n==="admission"){const begin="<!-- FFBA_ROOT_GENERIC_REPAIR01_FILE_ADMISSIONS_V1 -->",end="<!-- /FFBA_ROOT_GENERIC_REPAIR01_FILE_ADMISSIONS_V1 -->";
      if(!s.startsWith(begin+"\n")||!s.endsWith("\n"+end)||s.split(begin).length!==2||s.split(end).length!==2)throw Error("Original generic admission delimiters differ");
      s=s.slice(begin.length,-end.length);
    }return[n,JSON.parse(s)];
  }));
  const pin17=literal("ORIGINAL17_CATALOG_PIN"),pinGeneric=literal("ORIGINAL_GENERIC_TWO_CATALOG_PIN");
  if(!eq(pin17,providers.authorities.original17_catalog)||!eq(pinGeneric,providers.authorities.generic_two_catalog))throw Error("Assembled authority constants differ from immutable catalog");
  const original_catalog=JSON.parse(text(pin17));text(pinGeneric);
  const compiled=providers.compiled_proof_providers;
  return {B:{M,COPY_RUNTIME:embedded("COPY_RUNTIME"),PINNED_RUNTIME:M.runtime,PINNED_CHECKER:M.checker,PINNED_LIMITS:M.limits,REPO:"taco-jpg/p196-algorithm",PASS:"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
    ORIGINAL17_CATALOG_PIN:pin17,ORIGINAL_GENERIC_TWO_CATALOG_PIN:pinGeneric,GENERIC_PROVIDER_SPECS:embedded("GENERIC_PROVIDER_SPECS"),
    CURRENT17_PROOF_COPY_SPECS:embedded("CURRENT17_PROOF_COPY_SPECS"),CURRENT17_PROOF_EVIDENCE_PINS:currentPins,
    STAGE33_GENERIC_COPY_SPEC:embedded("STAGE33_GENERIC_COPY_SPEC"),STAGE33_GENERIC_EVIDENCE_PINS:genericPins,
    current17,generic,original_catalog,available16:[...providers.accepted_pairs,...compiled.slice(0,4)].map(p=>p.module),available21:[...providers.accepted_pairs,...compiled.slice(0,9)].map(p=>p.module)},readback};
}


function firstSixOriginalPredicates(B,H) {
  const rows=[], eq=(a,b)=> {
    if(a===undefined||b===undefined) throw Error("Undefined comparison operand");
    if(a===null||b===null||typeof a!=="object"||typeof b!=="object") return a===b;
    if(Array.isArray(a)!==Array.isArray(b)) return false;
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));
  };
  const ok=(name,value)=>{if(typeof value!=="boolean")throw Error("Nonboolean predicate "+name);rows.push({name,passed:value});if(!value)throw Error("Predicate rejected: "+name);};
  const same=(name,a,b)=>ok(name,eq(a,b));
  const fields=(name,a,expected)=>{for(const [k,v] of Object.entries(expected))same(name+"."+k,a[k],v);};
  const exactKeys=(name,o,ks)=>same(name,Object.keys(o).sort(),[...ks].sort());
  const integer=(name,x)=>ok(name,Number.isInteger(x));
  const zeros=(name,o,ks)=>ks.forEach(k=>same(name+"."+k,o[k],0));
  const trueFields=(name,o,ks)=>ks.forEach(k=>same(name+"."+k,o[k],true));
  const identity=(name,text,pin)=>same(name,H(text),pin);
  const imports=t=>Array.from(t.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]);
  const select=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]]));
  const {M,COPY_RUNTIME,PINNED_RUNTIME,PINNED_CHECKER,PINNED_LIMITS,REPO,PASS,
    ORIGINAL17_CATALOG_PIN,ORIGINAL_GENERIC_TWO_CATALOG_PIN,GENERIC_PROVIDER_SPECS,
    CURRENT17_PROOF_COPY_SPECS:pset,CURRENT17_PROOF_EVIDENCE_PINS:pins,
    STAGE33_GENERIC_COPY_SPEC:gp,STAGE33_GENERIC_EVIDENCE_PINS:gpin,
    current17:d,generic:g,original_catalog,available16,available21}=B;
  const audit=(stage,expected)=>{
    const reports=Array.from((stage.stdout+"\n"+stage.stderr).matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs),m=>({name:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
    return {passed:stage.exit_code===0&&!stage.wall_timeout&&eq(reports.map(r=>r.name),expected)&&reports.every(r=>r.axioms.every(x=>M.allowed_axioms.includes(x))),reports,expected};
  };
  function requestHistory(prefix,tr) {
    ok(prefix+".bounded",tr.requests.length>=3&&tr.requests.length<=4);
    same(prefix+".labels",tr.requests.slice(0,3).map(x=>x.label),["activation_commit","artifact_metadata","artifact_zip"]);
    ok(prefix+".get_only",tr.requests.every(x=>x.method==="GET"));
    ok(prefix+".auth_original_only",tr.requests.slice(0,3).every(x=>x.authorization_attached===true));
    same(prefix+".commit200",tr.requests[0].status,200);same(prefix+".metadata200",tr.requests[1].status,200);
    if(tr.requests.length===4){ok(prefix+".redirect",[301,302,303,307,308].includes(tr.requests[2].status));fields(prefix+".signed",tr.requests[3],{label:"signed_artifact_zip",status:200,authorization_attached:false});}
    else same(prefix+".zip200",tr.requests[2].status,200);
  }
  function runtime(prefix,r) {
    const rt=r.runtime_integrity_before;
    same(prefix+".unchanged",rt,r.runtime_integrity_after);
    fields(prefix,rt,{status:"EXACT",standard_catalog:M.standard_object_catalog,standard_object_count:1471,lean_sha256:PINNED_RUNTIME.lean_binary_sha256});
    same(prefix+".copy_catalog",rt.standard_catalog,COPY_RUNTIME.standard_object_catalog);
    same(prefix+".checker",rt.checker_identity.sha256,COPY_RUNTIME.checker_sha256);
  }
  // Direct finite translation of validate_stage33_current17_originals.
  same("17.pset_count",pset.length,3);same("17.available_count",available16.length,16);
  ok("17.subjects_absent",pset.every(p=>!available16.includes(p.module)));
  same("17.source_order",pset.map(p=>p.source.git_blob),["48e519de0dbdbcdeb43144a855bc56de75e0bb3e","ebc1388c7ac2776911ea7f8224180d89d18bf9fb","fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"]);
  const a=d.root_adoption,c=d.entry_custody,sm=d.summary,run=d.run,jobs=d.jobs,artifacts=d.artifacts;
  fields("17.adoption",a,{schema:"P196_ROOT361_CURRENT17_TERMINAL_ADOPTION_V1",status:"THREE_FULL_PASS_ADOPTED_ONE_COMPILE_TIMEOUT_RETAINED",
    run_id:53201141309,job_id:164748337072,run_attempt:1,head:"01e404d03941df37e7bced42de7004e15fc095a2",
    manifest:pins.manifest,source_catalog:pins.source_catalog,provider_catalog:ORIGINAL17_CATALOG_PIN,entry_custody:pins.entry_custody,
    summary:pins.summary,frame_index:pins.frame_index,metadata:select(pins,["run","jobs","artifacts"]),
    original_terminal_endpoint_reads:1,accepted_provider_compiles:0,accepted_provider_replays:0,unentered:[],no_full_collision_theorem_admitted:true});
  ["run_id","job_id","run_attempt"].forEach(k=>integer("17.adoption.integer."+k,a[k]));
  same("17.adopted_order",a.adopted.map(x=>x.target),[1,2,3]);same("17.rejected_count",a.rejected.length,1);
  same("17.rejected_source",a.rejected[0].source.git_blob,"bb74ce90df3360b483ac3db167bcdabd4175ba3e");
  fields("17.rejected",a.rejected[0],{status:"COMPILE_OR_INLINE_AUDIT_REJECTED",wall_timeout:true,object_emitted:false});
  fields("17.run",run,{id:a.run_id,head_sha:a.head,run_attempt:1,status:"completed",conclusion:"failure",event:"push"});
  same("17.jobs_count",jobs.total_count,1);same("17.jobs_length",jobs.jobs.length,1);
  fields("17.job",jobs.jobs[0],{id:a.job_id,run_id:a.run_id,head_sha:a.head,run_attempt:1,status:"completed",conclusion:"failure"});
  same("17.artifacts_count",artifacts.total_count,artifacts.artifacts.length);
  fields("17.custody",c,{schema:"P196_CURRENT17_ACTUAL_ENTRY_CUSTODY_V1",run_id:a.run_id,job_id:a.job_id,run_attempt:1,head:a.head,
    manifest:a.manifest,controller:a.controller,owner_anchor:8211901373,owner_claim_and_raw_admission_readback_exact:true,admission:pins.admission});
  integer("17.custody.run_type",c.run_id);integer("17.custody.job_type",c.job_id);
  same("17.custody.entries_length",c.entries.length,4);
  same("17.custody.sources",c.entries.map(x=>x.source),[...pset.map(p=>p.source.git_blob),"bb74ce90df3360b483ac3db167bcdabd4175ba3e"]);
  const admission=d.admission;
  exactKeys("17.admission.eight_fields",admission,["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"]);
  fields("17.admission",admission,{schema:"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1",repository:REPO,run_id:String(a.run_id),run_attempt:1,head:a.head,
    manifest:a.manifest,zero_entry_adoption:original_catalog.accepted_collision_original_evidence.root_adoption.identity});
  same("17.admission.run_type",typeof admission.run_id,"string");same("17.admission.entries_length",admission.entries.length,4);
  fields("17.summary",sm,{run_id:String(a.run_id),head:a.head,accepted_provider_compiles:0,accepted_provider_replays:0,repository_api_mutations:0,p196_impossibility_claims:0});
  same("17.summary.targets_length",sm.targets.length,4);
  same("17.summary.statuses",sm.targets.map(r=>r.status),[PASS,PASS,PASS,"COMPILE_OR_INLINE_AUDIT_REJECTED"]);
  ok("17.summary.invocations",sm.targets.every(r=>Number.isInteger(r.invocations)&&r.invocations===1));
  const frames=d.frame_index;
  fields("17.frames",frames,{schema:"P196_EXACT_TERMINAL_FRAME_INDEX_V1",original_log:a.log,endpoint_reads:1,all_exact:true});
  same("17.frames.length",frames.frames.length,89);same("17.frames.unique_labels",new Set(frames.frames.map(f=>f.label)).size,89);
  const frameMap=Object.fromEntries(frames.frames.map(f=>[f.label,f])), oldByModule=Object.fromEntries([...original_catalog.accepted_pairs,...original_catalog.compiled_proof_providers].map(p=>[p.module,p])),prior={};
  for(let z=0;z<pset.length;z++){
    const i=z+1,p=pset[z],r=d["receipt_"+i],binding=d["binding_"+i],creation=d["create_"+i],cp=c.entries[z],admitted=admission.entries[z],adopted=a.adopted[z],pin=pins["receipt_"+i],bpin=pins["binding_"+i],pre="17.target"+i;
    fields(pre+".provider",p,{qualified_receipt:pin,root_adoption:pins.root_adoption,no_compile:true,no_replay:true,original_run:a.run_id,original_head:a.head,original_job:a.job_id,original_attempt:1,original_invocations:1,source_catalog_index:z});
    integer(pre+".original_run_type",p.original_run);
    fields(pre+".receipt",r,{schema:i===3?"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1":"FFBA_ROOT361_ORIGINAL_TARGET_V1",module:p.module,source:p.source,source_after:p.source,object:p.object,imports:p.imports,
      source_catalog_index:z,invocations:1,status:PASS,verification_status:PASS,source_commit:a.head,input_manifest:a.manifest,source_catalog:a.source_catalog,
      entry_kind:i===3?"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION":"FRESH_ORIGINAL_FIRST_COMPILATION",
      transport_status:"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",source_entry_claim_created_by_runner:false,accepted_provider_compiles:0,accepted_provider_replays:0,
      expected_public_theorem_audits:p.ordered_audits.length,expected_imported_axiom_reports:p.ordered_audits.length,expected_existing_api_type_checks:[],imported_audit_source_utf8:p.imported_audit_source_utf8});
    integer(pre+".invocations_type",r.invocations);
    trueFields(pre+".receipt",r,["source_entry_claim_created","root_original_binding_exists","root_current_binding_exists","root_original_binding_validated","local_exclusive_intent_created","compile_preserved_before_checker","provider_source_objects_unchanged"]);
    same(pre+".object_versions_length",r.object_versions.length,1);fields(pre+".object_version",r.object_versions[0],{stage:"compile",identity:p.object});
    identity(pre+".source_bytes",r.exact_source_utf8,p.source);same(pre+".literal_imports",imports(r.exact_source_utf8),p.imports);
    fields(pre+".source_catalog",d.source_catalog.sources[z],{source_identity:p.source,module:p.module,full_source_utf8:r.exact_source_utf8,exact_ordered_audit_names:p.ordered_audits,imports:p.imports,proof_claim:r.proof_claim,verification_scope:r.verification_scope});
    const auditSrc="import "+p.module+"\n\n"+p.ordered_audits.map(n=>"#print axioms "+n).join("\n\n")+"\n";
    same(pre+".audit_builder",auditSrc,p.imported_audit_source_utf8);
    fields(pre+".type_audit",r.imported_api_type_checks,{names:[],command_template:"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",passed:true});
    identity(pre+".audit_identity",auditSrc,r.imported_api_type_checks.source);
    exactKeys(pre+".three_stages",r.stages,["compile","official_checker","imported_axiom_audit"]);
    for(const [name,stage] of Object.entries(r.stages)){
      fields(pre+".stage."+name,stage,{status:"COLLECTED",process_created:true,exit_code:0,wall_timeout:false});integer(pre+".stage."+name+".exit_type",stage.exit_code);
      const suffix={compile:"compile",official_checker:"official-checker",imported_axiom_audit:"imported-audit"}[name];
      for(const stream of ["stdout","stderr"]){identity(pre+"."+name+"."+stream,stage[stream],stage[stream+"_identity"]);same(pre+".frame."+name+"."+stream,frameMap["target"+String(i).padStart(3,"0")+"-complete/target"+String(i).padStart(3,"0")+"-"+suffix+"."+stream+".txt"].identity,stage[stream+"_identity"]);}
    }
    same(pre+".receipt_frame",frameMap["target"+String(i).padStart(3,"0")+"-complete/receipt.json"].identity,pin);
    same(pre+".official_stdout",r.stages.official_checker.stdout,"replaying "+p.module+"\n");
    for(const [key,stage] of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]){const got=audit(r.stages[stage],p.ordered_audits);same(pre+"."+key+".pass",got.passed,true);same(pre+"."+key+".exact",got,r[key]);}
    runtime(pre+".runtime",r);
    const entry=r.original_entry;
    fields(pre+".entry",entry,{binding,binding_identity:bpin,binding_path:p.original_binding_path,commit:p.original_binding_commit,created_by_this_controller:false,repository_write_by_runner:false,readback_complete:true,local_status:"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",source_invocations:0});
    same(pre+".provider_binding",entry.binding_identity,p.original_binding_identity);integer(pre+".entry.invocation_type",entry.source_invocations);
    fields(pre+".custody_row",cp,{source:p.source.git_blob,binding:bpin,commit:entry.commit,creation_custody:pins["create_"+i]});
    fields(pre+".binding",binding,{run_id:String(a.run_id),run_attempt:1,job_id:a.job_id,head:a.head,module:p.module,source:p.source,manifest:a.manifest,controller:a.controller,source_catalog:a.source_catalog,provider_catalog:ORIGINAL17_CATALOG_PIN,ordered_audits:p.ordered_audits,proof_claim:r.proof_claim,verification_scope:r.verification_scope,max_original_compiler_entries:1,probe_artifact:c.probe_artifact,initial_context_artifact:c.initial_context_artifact,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"});
    same(pre+".binding.run_type",typeof binding.run_id,"string");integer(pre+".binding.attempt_type",binding.run_attempt);integer(pre+".binding.job_type",binding.job_id);
    const rawBinding=creation.arguments.content,response=creation.original_response,fullCommit=creation.full_commit_response,readback=creation.full_file_readback;
    identity(pre+".create_content",rawBinding,bpin);
    same(pre+".create_tool",creation.tool,"mcp__codex_apps__github_create_file");
    exactKeys(pre+".create_argument_keys",creation.arguments,["repository_full_name","branch","path","message","content"]);
    fields(pre+".create_arguments",creation.arguments,{repository_full_name:REPO,branch:"main",path:entry.binding_path});
    fields(pre+".creation",creation,{source_git_blob:p.source.git_blob,binding_identity:bpin,binding});
    same(pre+".creation.commit",creation.full_creation_commit.sha,entry.commit);
    same(pre+".response.no_error",(Object.hasOwn(response,"isError")?response.isError:false),false);same(pre+".response.success",response.structuredContent,{commit_sha:entry.commit});
    same(pre+".commit.no_error",(Object.hasOwn(fullCommit,"isError")?fullCommit.isError:false),false);same(pre+".readback.no_error",(Object.hasOwn(readback,"isError")?readback.isError:false),false);
    fields(pre+".readback",readback.structuredContent,{content:rawBinding,sha:bpin.git_blob});same(pre+".decoded_binding",JSON.parse(rawBinding),binding);
    const commit=JSON.parse(fullCommit.structuredContent.content);
    same(pre+".complete_commit",commit,creation.full_creation_commit);same(pre+".commit.sha",commit.sha,entry.commit);same(pre+".commit.parents",commit.parents.length,1);same(pre+".commit.files",commit.files.length,1);
    fields(pre+".sole_added",commit.files[0],{status:"added",filename:entry.binding_path,sha:bpin.git_blob});
    const expectedAdmission={source_git_blob:p.source.git_blob,tool:"mcp__codex_apps__github_create_file",request:{repository_full_name:REPO,branch:"main",path:entry.binding_path,content_identity:bpin,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:entry.commit}};
    same(pre+".admitted",admitted,expectedAdmission);
    fields(pre+".creation_authority",entry.creation_authority,{original_connector_record:admitted,commit:entry.commit,single_added_file_commit_verified:true,creation_method_authority:"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",HTTP_status_not_exposed_by_connector:true});
    const plans=[],resolved=[];
    for(const module of p.imports){
      let plan,edge;
      if(prior[module]){const [pp,pr]=prior[module];plan={kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:pp.source,target_index:pp.source_catalog_index+1,ordered_audits:pp.ordered_audits,verification_scope:pr.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};edge={...plan,object:pp.object,resolution:"SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",original_binding_commit:pr.original_entry.commit,final_local_receipt:pp.qualified_receipt,compile_carrier:pr.compile_carrier,final_carrier:pr.final_carrier};}
      else{const pp=oldByModule[module];ok(pre+".copied_prerequisite."+module,available16.includes(module));plan={kind:"COPIED_EXACT_PROVIDER",module,source:pp.source,object:pp.object};edge={...plan,resolution:"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"};}
      plans.push(plan);resolved.push(edge);
    }
    same(pre+".dependency_plan",binding.direct_project_dependency_plan,plans);same(pre+".resolved_dependencies",entry.resolved_project_providers_before_entry,resolved);
    if(i===3){const held=entry.original_run_authority;
      fields(pre+".continuation",entry,{schema:"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1",readback_schema:"FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1",recursive_continuation:false,original_run_source_invocations:0,maximum_total_selected_source_native_entries:1});
      fields(pre+".held",held,{schema:"FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",original_run_id:"53192185183",original_job_id:164719864448,original_head:"63bde8be6331babdc23a702813b3567f464e534c",source:p.source,module:p.module,ordered_audits:p.ordered_audits,original_native_entries:0,recursive_continuation:false,current_dependency_plan:plans});
      fields(pre+".held_summary",held.original_summary_row,{status:"UNENTERED_BLOCKED",invocations:0,verification_status:null,original_entry:null});
      fields(pre+".continuation_binding",binding,{maximum_total_selected_source_native_entries:1,recursive_continuation:false});
    }
    fields(pre+".adopted",adopted,{target:i,module:p.module,source:p.source,object:p.object,receipt:pin,audits:p.ordered_audits,status:PASS,imports:p.imports,original_binding_commit:entry.commit,compile_carrier:r.compile_carrier,final_carrier:r.final_carrier});
    fields(pre+".summary_row",sm.targets[z],{original_entry:entry,source:p.source});
    for(const name of ["compile_carrier","final_carrier"]){const carrier=r[name],hits=artifacts.artifacts.filter(x=>x.id===carrier.artifact_id);
      same(pre+"."+name+".unique",hits.length,1);fields(pre+"."+name+".metadata",hits[0],{name:carrier.artifact_name,size_in_bytes:carrier.outer_archive.bytes});
      fields(pre+"."+name+".run_metadata",hits[0].workflow_run,{id:a.run_id,head_sha:a.head});fields(pre+"."+name,carrier,{run:String(a.run_id),head:a.head,immutable_overwrite:false});
    }
    prior[p.module]=[p,r];
  }

  // Direct finite translation of validate_stage33_current17_transports.
  {
    const material=d.materialization;
    fields("transport17.materialization",material,{schema:"P196_CURRENT17_THREE_ACCEPTED_OBJECT_MATERIALIZATION_V1",status:"ALL_THREE_PHYSICAL_CARRIERS_VERIFIED",original_mathematical_adoption:pins.root_adoption.git_blob,payload_commit:"9467d3918ac88b95debd7e5b9c8a1e8907beea09"});
    same("transport17.row_count",material.rows.length,3);zeros("transport17.materialization",material,["accepted_source_recompilations","new_mathematical_theorems","original_proof_endpoint_reads","source_entries"]);
    for(let z=0;z<pset.length;z++){
      const i=z+1,p=pset[z],r=d["receipt_"+i],tr=d["transport_"+i],rb=d["physical_"+i],row=material.rows[z],tp=p.transport,carrier=r.compile_carrier,pre="transport17.target"+i;
      fields(pre+".row",row,{module:p.module,source:p.source,object:p.object,payload:tp.payload,physical_receipt:pins["physical_"+i],transport_receipt:pins["transport_"+i],payload_path:p.raw_object_publication.path});
      fields(pre+".provider",p,{materialization:pins.materialization,full_binary_readback:row.physical_receipt,exact_transport_receipt:row.transport_receipt});same(pre+".publication",p.raw_object_publication.commit,material.payload_commit);
      fields(pre+".receipt",tr,{schema:i===3?"P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1":"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:i===3?"EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION":"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",source:p.source,object:p.object,original_full_PASS_receipt:p.qualified_receipt,Root_adoption:p.root_adoption,
        original_run:53201141309,original_head:p.original_head,artifact_id:carrier.artifact_id,artifact_name:carrier.artifact_name,outer_archive:carrier.outer_archive,package:carrier.package,package_member:carrier.package_member,
        extracted_member:"object/"+p.module.replace(/\./g,"/")+".olean",current_head:row.head,current_attempt:1,signed_redirect_authorization_forwarded:false});
      integer(pre+".original_run_type",tr.original_run);same(pre+".current_run",String(tr.current_run),String(row.run));
      zeros(pre+".receipt",tr,["compiler_invocations","checker_invocations","source_entries","provider_rebuilds","original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"]);
      requestHistory(pre+".requests",tr);
      fields(pre+".physical",rb,{schema:"P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1",status:"EXACT_FULL_BYTES_PASS",module:p.module,source:p.source,accepted_object:p.object,payload:tp.payload,carrier_kind:tp.kind,repository:REPO,commit:material.payload_commit,path:p.raw_object_publication.path,encoding:"base64",
        full_base64_equal:true,full_decoded_payload_identity_checked:true,original_acceptance:p.root_adoption,original_compile_receipt:p.qualified_receipt,transport_receipt:row.transport_receipt,descriptor:row.descriptor,proof_replays:0});
      if(i<3){fields(pre+".raw",tp,{kind:"RAW_GIT",payload:p.object});same(pre+".raw_descriptor",row.descriptor,null);}
      else{const desc=d.descriptor_3;
        fields(pre+".zlib",tp,{kind:"BOUNDED_ZLIB_GIT",maximum_decoded_bytes:p.object.bytes+1,descriptor:pins.descriptor_3});same(pre+".row_descriptor",row.descriptor,tp.descriptor);
        fields(pre+".descriptor",desc,{schema:"p196-exact-zlib-object-carrier-v1",algorithm:"zlib",object:p.object,compressed:tp.payload,Root_adoption:p.root_adoption,original_full_PASS_receipt:p.qualified_receipt});
        fields(pre+".compressed",tr,{compressed_payload:tp.payload,descriptor:tp.descriptor,compressed_roundtrip_verified:true,output_transport:{algorithm:"zlib",kind:"BOUNDED_ZLIB_GIT",level:9,maximum_decoded_bytes:p.object.bytes+1,maximum_payload_bytes:4194304,wbits:15}});
      }
    }
  }
  // Direct finite translation of validate_stage33_generic_original.
  {
    const p=gp,d=g,a=d.root_adoption,r=d.receipt,sm=d.summary,b=d.binding,cr=d.creation,adm=d.admission,manifest=d.manifest,pre="generic";
    same(pre+".available_count",available21.length,21);ok(pre+".subject_absent",!available21.includes(p.module));ok(pre+".parents_present",p.imports.every(m=>available21.includes(m)));
    fields(pre+".provider",p,{status:PASS,physical_copy_available:true,no_compile:true,no_replay:true,qualified_receipt:gpin.receipt,root_adoption:gpin.root_adoption});
    same(pre+".source",p.source.git_blob,"0da6458bd5f104e230522520da5220d7a671663a");same(pre+".object",p.object.git_blob,"29bb1df349622f89da507ba69ac6d2dac0af3b56");
    fields(pre+".adoption",a,{schema:"P196_ROOT361_GENERIC_REPAIR01_ACTUAL_ADOPTION_V1",status:"LEAN_KERNEL_AND_IMPORTED_AXIOMS_VERIFIED",module:p.module,source:p.source,object:p.object,
      run:{id:53212757553,job:164785214019,attempt:1,head:"56fd15aae371d6561cb0601bce566b9b4291980d"},
      receipt:gpin.receipt,summary:gpin.summary,source_claim_binding:gpin.binding,original_create_commit:p.original_binding_commit,raw_original_log_endpoint_consumed_once:true,prior_failed_source:"27a2eeb40209a286211c29655cb4267722821a76"});
    integer(pre+".adoption.run_type",a.run.id);integer(pre+".adoption.job_type",a.run.job);same(pre+".adoption.check_count",a.checks.length,10);ok(pre+".adoption.all_checks",a.checks.every(x=>x.passed===true));
    fields(pre+".original",p,{original_run:a.run.id,original_job:a.run.job,original_head:a.run.head,original_attempt:1,original_invocations:1});integer(pre+".original.run_type",p.original_run);
    fields(pre+".receipt",r,{schema:"FFBA_ROOT361_ORIGINAL_TARGET_V1",module:p.module,source:p.source,source_after:p.source,object:p.object,imports:p.imports,source_commit:p.original_head,input_manifest:gpin.manifest,source_catalog:gpin.source_catalog,source_catalog_index:0,invocations:1,status:PASS,verification_status:PASS,
      transport_status:"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",source_entry_claim_created_by_runner:false,accepted_provider_compiles:0,accepted_provider_replays:0,expected_public_theorem_audits:8,expected_imported_axiom_reports:8,expected_existing_api_type_checks:[]});
    ["source_catalog_index","invocations","accepted_provider_compiles","accepted_provider_replays"].forEach(k=>integer(pre+".receipt.integer."+k,r[k]));
    trueFields(pre+".receipt",r,["source_entry_claim_created","root_original_binding_exists","root_original_binding_validated","local_exclusive_intent_created","compile_preserved_before_checker","provider_source_objects_unchanged"]);
    same(pre+".object_versions_length",r.object_versions.length,1);fields(pre+".object_version",r.object_versions[0],{stage:"compile",identity:p.object});
    identity(pre+".source_identity",r.exact_source_utf8,p.source);same(pre+".imports",imports(r.exact_source_utf8),p.imports);
    same(pre+".source_catalog.length",d.source_catalog.sources.length,1);
    fields(pre+".source_catalog.row",d.source_catalog.sources[0],{module:p.module,source_identity:p.source,imports:p.imports,full_source_utf8:r.exact_source_utf8,exact_ordered_audit_names:p.ordered_audits,proof_claim:r.proof_claim,verification_scope:r.verification_scope});
    fields(pre+".manifest",manifest,{status:"ROOT_FROZEN_FOR_ONE_EXECUTION",provider_catalog:ORIGINAL_GENERIC_TWO_CATALOG_PIN,source_catalog:r.source_catalog,controller_identity:b.controller,limits:PINNED_LIMITS,runtime:PINNED_RUNTIME,checker:PINNED_CHECKER});
    const auditSrc="import "+p.module+"\n\n"+p.ordered_audits.map(n=>"#print axioms "+n).join("\n\n")+"\n";
    same(pre+".audit_count",p.ordered_audits.length,8);same(pre+".receipt_audit_source",r.imported_audit_source_utf8,auditSrc);same(pre+".provider_audit_source",p.imported_audit_source_utf8,auditSrc);
    fields(pre+".type_audit",r.imported_api_type_checks,{names:[],passed:true,command_template:"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"});identity(pre+".audit_identity",auditSrc,r.imported_api_type_checks.source);
    exactKeys(pre+".stage_set",r.stages,["compile","official_checker","imported_axiom_audit"]);
    for(const [name,stage] of Object.entries(r.stages)){
      fields(pre+".stage."+name,stage,{status:"COLLECTED",process_created:true,exit_code:0,wall_timeout:false});integer(pre+".stage."+name+".exit_type",stage.exit_code);
      same(pre+".adopted_process."+name,a.processes[name],select(stage,["exit_code","wall_timeout","elapsed_seconds"]));
      for(const stream of ["stdout","stderr"])identity(pre+"."+name+"."+stream,stage[stream],stage[stream+"_identity"]);
    }
    same(pre+".official_stdout",r.stages.official_checker.stdout,"replaying "+p.module+"\n");
    for(const [key,stage] of [["inline_axiom_audit","compile"],["imported_axiom_audit","imported_axiom_audit"]]){const got=audit(r.stages[stage],p.ordered_audits);same(pre+"."+key+".pass",got.passed,true);same(pre+"."+key+".exact",got,r[key]);same(pre+"."+key+".adoption",got.reports,a.audits);}
    runtime(pre+".runtime",r);
    const entry=r.original_entry;
    fields(pre+".entry",entry,{binding:b,binding_identity:gpin.binding,binding_path:p.original_binding_path,commit:p.original_binding_commit,created_by_this_controller:false,repository_write_by_runner:false,readback_complete:true,local_status:"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",source_invocations:0});
    same(pre+".provider_binding",entry.binding_identity,p.original_binding_identity);integer(pre+".entry.invocation_type",entry.source_invocations);
    fields(pre+".binding",b,{schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:REPO,branch:"main",run_id:String(p.original_run),job_id:p.original_job,run_attempt:1,head:p.original_head,module:p.module,source:p.source,ordered_audits:p.ordered_audits,manifest:r.input_manifest,source_catalog:r.source_catalog,provider_catalog:ORIGINAL_GENERIC_TWO_CATALOG_PIN,max_original_compiler_entries:1,owner_anchor:8211901373,root_create_only_file_required:true,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"});
    same(pre+".binding.run_type",typeof b.run_id,"string");integer(pre+".binding.job_type",b.job_id);integer(pre+".binding.attempt_type",b.run_attempt);
    const plans=GENERIC_PROVIDER_SPECS.map(q=>({kind:"COPIED_EXACT_PROVIDER",module:q.module,source:q.source,object:q.object})),resolved=plans.map(plan=>({...plan,resolution:"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"}));
    same(pre+".parent_order",GENERIC_PROVIDER_SPECS.map(q=>q.module),p.imports);same(pre+".dependency_plan",b.direct_project_dependency_plan,plans);same(pre+".resolved_dependencies",entry.resolved_project_providers_before_entry,resolved);
    exactKeys(pre+".create.argument_keys",cr.arguments,["repository_full_name","branch","path","message","content"]);
    fields(pre+".creation",cr,{tool:"mcp__codex_apps__github_create_file",source_git_blob:p.source.git_blob,binding_identity:entry.binding_identity,binding:b});
    fields(pre+".create.arguments",cr.arguments,{repository_full_name:REPO,branch:"main",path:entry.binding_path});
    same(pre+".create.no_error",(Object.hasOwn(cr.original_response,"isError")?cr.original_response.isError:false),false);same(pre+".create.success",cr.original_response.structuredContent,{commit_sha:entry.commit});
    same(pre+".commit.no_error",(Object.hasOwn(cr.full_commit_response,"isError")?cr.full_commit_response.isError:false),false);same(pre+".readback.no_error",(Object.hasOwn(cr.full_file_readback,"isError")?cr.full_file_readback.isError:false),false);
    fields(pre+".readback",cr.full_file_readback.structuredContent,{content:cr.arguments.content,sha:entry.binding_identity.git_blob});identity(pre+".create_content",cr.arguments.content,entry.binding_identity);
    const commit=JSON.parse(cr.full_commit_response.structuredContent.content);same(pre+".decoded_binding",JSON.parse(cr.arguments.content),b);same(pre+".complete_commit",commit,cr.full_creation_commit);
    same(pre+".commit.sha",commit.sha,entry.commit);same(pre+".commit.parents",commit.parents.length,1);same(pre+".commit.files",commit.files.length,1);
    fields(pre+".sole_added",commit.files[0],{status:"added",filename:entry.binding_path,sha:entry.binding_identity.git_blob});
    const expectedEntry={source_git_blob:p.source.git_blob,tool:"mcp__codex_apps__github_create_file",request:{repository_full_name:REPO,branch:"main",path:entry.binding_path,content_identity:entry.binding_identity,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:{commit_sha:entry.commit}};
    exactKeys(pre+".admission.keys",adm,["schema","repository","run_id","run_attempt","head","manifest","entries"]);
    fields(pre+".admission",adm,{schema:"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",repository:REPO,run_id:String(p.original_run),run_attempt:1,head:p.original_head,manifest:r.input_manifest,entries:[expectedEntry]});same(pre+".admission.run_type",typeof adm.run_id,"string");
    fields(pre+".creation_authority",entry.creation_authority,{original_connector_record:expectedEntry,commit:entry.commit,single_added_file_commit_verified:true,creation_method_authority:"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",HTTP_status_not_exposed_by_connector:true});
    fields(pre+".summary",sm,{run_id:String(p.original_run),head:p.original_head,status:"PASS",accepted_provider_compiles:0,accepted_provider_replays:0,repository_api_mutations:0,p196_impossibility_claims:0});
    same(pre+".summary.target_count",sm.targets.length,1);fields(pre+".summary.row",sm.targets[0],{module:p.module,source:p.source,status:PASS,verification_status:PASS,invocations:1,original_entry:entry});
    same(pre+".probe",sm.audit_probe.status,"PROBE_PASS_NO_P196_CREDIT");same(pre+".probe_artifact",sm.audit_probe.carrier.artifact_id,b.probe_artifact);same(pre+".context_artifact",sm.initial_context_carrier.artifact_id,b.initial_context_artifact);
    const tr=d.transport,rb=d.physical,mat=d.materialization,tp=p.transport;
    fields(pre+".materialization",mat,{schema:"P196_ROOT361_GENERIC_REPAIR01_ACCEPTED_OBJECT_MATERIALIZATION_V1",status:"PHYSICAL_ORIGINAL_OBJECT_AVAILABLE",module:p.module,source:p.source,object:p.object,original_adoption:p.root_adoption,original_receipt:p.qualified_receipt,transport_receipt:gpin.transport,physical_receipt:gpin.physical,payload_commit:p.raw_object_publication.commit,payload_path:p.raw_object_publication.path,transport_run:53215127476,transport_job:164792692724,transport_head:"90bb5594ba03d82f6eef2340dfe95545817cded1"});
    zeros(pre+".materialization",mat,["original_proof_replays","new_theorems","source_entries","original_proof_log_endpoint_recalls"]);
    fields(pre+".provider_materialization",p,{materialization:gpin.materialization,full_binary_readback:gpin.physical,exact_transport_receipt:gpin.transport});same(pre+".raw_route",tp,{kind:"RAW_GIT",payload:p.object});
    const carrier=r.compile_carrier;
    fields(pre+".transport",tr,{schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",source:p.source,object:p.object,original_full_PASS_receipt:p.qualified_receipt,Root_adoption:p.root_adoption,original_run:p.original_run,original_head:p.original_head,
      artifact_id:carrier.artifact_id,artifact_name:carrier.artifact_name,outer_archive:carrier.outer_archive,package:carrier.package,package_member:carrier.package_member,extracted_member:"object/"+p.module.replace(/\./g,"/")+".olean",current_run:String(mat.transport_run),current_head:mat.transport_head,current_attempt:1,chunk_bytes:16384,chunk_count:Math.floor((p.object.bytes+16383)/16384),signed_redirect_authorization_forwarded:false});
    integer(pre+".transport.original_run_type",tr.original_run);same(pre+".transport.current_run_type",typeof tr.current_run,"string");
    zeros(pre+".transport",tr,["compiler_invocations","checker_invocations","source_entries","provider_rebuilds","original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"]);
    same(pre+".compile_carrier_adoption",a.compile_carrier,carrier);requestHistory(pre+".requests",tr);
    fields(pre+".physical",rb,{schema:"P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1",status:"EXACT_FULL_BYTES_PASS",module:p.module,source:p.source,accepted_object:p.object,payload:p.object,carrier_kind:"RAW_GIT",repository:REPO,commit:mat.payload_commit,path:mat.payload_path,encoding:"base64",full_base64_equal:true,full_decoded_payload_identity_checked:true,original_acceptance:p.root_adoption,original_compile_receipt:p.qualified_receipt,transport_receipt:gpin.transport,descriptor:null,proof_replays:0});
  }
  return {schema:"P196_FIRST_SIX_REPAIR01_EXPLICIT_ORIGINAL_PREDICATES_V1",status:"ALL_EXPLICIT_PREDICATES_PASS",python_executed:false,comparison_count:rows.length,checks:rows};
}


function firstSixFreeGlobals(controller, inventories) {
  const rows=[],definitions={},lines=controller.split("\n");
  lines.forEach((line,z)=>{
    let m=line.match(/^([A-Za-z_]\w*)\s*=/);if(m)definitions[m[1]]={kind:"module data",line:z+1};
    m=line.match(/^def ([A-Za-z_]\w*)\(/);if(m)definitions[m[1]]={kind:"module function",line:z+1};
    m=line.match(/^import ([A-Za-z_]\w*)/);if(m)definitions[m[1]]={kind:"import",line:z+1};
    m=line.match(/^from [\w.]+ import ([A-Za-z_]\w*)/);if(m)definitions[m[1]]={kind:"import",line:z+1};
  });
  const keywords=new Set("and as assert async await break class continue def del elif else except False finally for from global if import in is lambda None nonlocal not or pass raise return True try while with yield".split(" "));
  const builtins=new Set(["RuntimeError","len","any","type","int","str","set","dict","enumerate"]);
  for(const inventory of inventories) {
    const start=controller.indexOf("def "+inventory.function+"(");if(start<0)throw Error("Missing validator "+inventory.function);
    const rest=controller.slice(start),next=rest.slice(1).search(/\n(?:def |class |[A-Z][A-Z0-9_]*\s*=)/),body=next<0?rest:rest.slice(0,next+1);
    const locals=new Set(inventory.local_binding_inventory),kwarg=new Set(inventory.keyword_arguments);
    const masked=body.replace(/(?:[rRuUbBfF]{0,2})?(?:'''[\s\S]*?'''|"""[\s\S]*?"""|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*")|#[^\n]*/g,s=>s.replace(/[^\n]/g," "));
    const external=new Set(),unclassified=[];
    for(const match of masked.matchAll(/[A-Za-z_]\w*/g)) {
      const name=match[0],offset=match.index,prev=masked[offset-1],after=masked.slice(offset+name.length);
      if(prev==="."||keywords.has(name)||locals.has(name)||name===inventory.function)continue;
      if(kwarg.has(name)&&/^\s*=(?!=)/.test(after))continue;
      if(!builtins.has(name)&&!definitions[name])unclassified.push(name);
      external.add(name);
    }
    const expected=inventory.external_names.map(x=>x.name).sort(),actual=[...external].sort();
    const rowsFor=[...external].sort().map(name=>({name,kind:builtins.has(name)?"Python built-in":definitions[name]?.kind??"MISSING",binding_line:definitions[name]?.line??null,bound:builtins.has(name)||!!definitions[name]}));
    rows.push({function:inventory.function,locals:[...locals].sort(),expected_external_names:expected,actual_external_names:actual,
      same_external_inventory:JSON.stringify(actual)===JSON.stringify(expected),unbound:[...new Set(unclassified)].sort(),bindings:rowsFor,
      passed:unclassified.length===0&&JSON.stringify(actual)===JSON.stringify(expected)});
  }
  return {schema:"P196_FIRST_SIX_REPAIR01_FINITE_FREE_GLOBAL_AUDIT_V1",status:rows.every(r=>r.passed)?"PASS":"REJECT",python_executed:false,
    method:"Lexical names after masking string/comment tokens; manually scoped local/keyword inventories for exactly the three selected validator bodies. This is not a Python parser or interpreter.",
    checks:rows};
}



function runFirstSixRepairChecks(input,H) {
  const inputs=firstSixPredicateInputs(input.controller,input.manifest,input.providers,input.documents,H);
  const predicates=firstSixOriginalPredicates(inputs.B,H);
  const globals=firstSixFreeGlobals(input.controller,input.global_inventory);
  if(globals.status!=="PASS")throw Error("Assembled free-global audit failed");
  const specs = [
["undefined original17 pin", b=>{delete b.ORIGINAL17_CATALOG_PIN;}],
["undefined generic-two pin", b=>{delete b.ORIGINAL_GENERIC_TWO_CATALOG_PIN;}],
["original17 provider replaced with source catalog", b=>b.ORIGINAL17_CATALOG_PIN=b.CURRENT17_PROOF_EVIDENCE_PINS.source_catalog],
["generic provider replaced with source catalog", b=>b.ORIGINAL_GENERIC_TWO_CATALOG_PIN=b.STAGE33_GENERIC_EVIDENCE_PINS.source_catalog],
["original17 run string", b=>b.current17.root_adoption.run_id=String(b.current17.root_adoption.run_id)],
["original17 wrong catalog in binding", b=>b.current17.binding_1.provider_catalog=b.CURRENT17_PROOF_EVIDENCE_PINS.source_catalog],
["original17 summary wrapper in binding", b=>b.current17.receipt_3.original_entry.binding=b.current17.summary.targets[2]],
["original17 wrong adoption record", b=>b.current17.root_adoption.adopted[2]=b.current17.summary.targets[2]],
["original17 successful-create response wrapped twice", b=>b.current17.create_1.original_response.structuredContent={content:b.current17.create_1.original_response.structuredContent}],
["original17 null isError", b=>b.current17.create_1.original_response.isError=null],
["original17 child prior entry one", b=>b.current17.receipt_3.original_entry.original_run_source_invocations=1],
["original17 stage exit true", b=>b.current17.receipt_1.stages.compile.exit_code=true],
["original17 deleted stream identity", b=>{delete b.current17.receipt_2.stages.official_checker.stdout_identity;}],
["original17 different resolved object", b=>b.current17.receipt_3.original_entry.resolved_project_providers_before_entry[0].object=b.current17.receipt_1.object],
["materialization whole pin in git-only field", b=>b.current17.materialization.original_mathematical_adoption=b.CURRENT17_PROOF_EVIDENCE_PINS.root_adoption],
["transport wrong package wrapper", b=>b.current17.transport_1.package=b.current17.receipt_1.compile_carrier.outer_archive],
["transport signed authorization forwarded", b=>b.current17.transport_1.signed_redirect_authorization_forwarded=true],
["transport original run string", b=>b.current17.transport_2.original_run=String(b.current17.transport_2.original_run)],
["transport physical accepted-object changed", b=>b.current17.physical_2.accepted_object=b.current17.receipt_1.object],
["transport bounded sentinel removed", b=>b.CURRENT17_PROOF_COPY_SPECS[2].transport.maximum_decoded_bytes--],
["transport descriptor original receipt changed", b=>b.current17.descriptor_3.original_full_PASS_receipt=b.CURRENT17_PROOF_EVIDENCE_PINS.receipt_1],
["transport compressed roundtrip false", b=>b.current17.transport_3.compressed_roundtrip_verified=false],
["generic manifest wrong provider catalog", b=>b.generic.manifest.provider_catalog=b.STAGE33_GENERIC_EVIDENCE_PINS.source_catalog],
["generic binding numeric run", b=>b.generic.binding.run_id=Number(b.generic.binding.run_id)],
["generic summary row used as receipt", b=>b.generic.receipt=b.generic.summary.targets[0]],
["generic complete binding in admission", b=>b.generic.admission.entries=[b.generic.binding]],
["generic null isError", b=>b.generic.creation.original_response.isError=null],
["generic accepted provider recompiled", b=>b.generic.receipt.accepted_provider_compiles=1],
["generic runtime catalog changed", b=>b.generic.receipt.runtime_integrity_after.standard_catalog=b.STAGE33_GENERIC_EVIDENCE_PINS.source_catalog],
["generic current transport run numeric", b=>b.generic.transport.current_run=Number(b.generic.transport.current_run)],
["generic physical descriptor nonnull", b=>b.generic.physical.descriptor=b.STAGE33_GENERIC_EVIDENCE_PINS.receipt],
["generic copied parent reversed", b=>b.GENERIC_PROVIDER_SPECS.reverse()]
];
  const negatives=[];
  for(const [name,mutate] of specs){
    const b=JSON.parse(JSON.stringify(inputs.B));mutate(b);let error=null;
    try{firstSixOriginalPredicates(b,H);}catch(e){error=String(e);}
    if(error===null)throw Error("Negative unexpectedly accepted: "+name);
    negatives.push({name,rejected:true,error});
  }
  const oldGlobals=firstSixFreeGlobals(input.original_controller,input.global_inventory);
  const missing=oldGlobals.checks.flatMap(x=>x.unbound);
  if(JSON.stringify(missing)!==JSON.stringify(["ORIGINAL17_CATALOG_PIN","ORIGINAL_GENERIC_TWO_CATALOG_PIN"]))throw Error("Original missing-binding regression differs");
  const bindingRegression=[];
  for(const name of ["ORIGINAL17_CATALOG_PIN","ORIGINAL_GENERIC_TWO_CATALOG_PIN"]){
    const broken=input.controller.replace(new RegExp("^"+name+" = [^\\n]+\\n","m"),"");
    let error=null;try{firstSixPredicateInputs(broken,input.manifest,input.providers,input.documents,H);}catch(e){error=String(e);}
    if(error===null)throw Error("Missing binding accepted: "+name);
    bindingRegression.push({name,rejected:true,error});
  }
  return {schema:"P196_FIRST_SIX_REPAIR01_CONCRETE_VALIDATOR_CHECKS_V1",status:"PASS",
    controller:H(input.controller),original_controller:H(input.original_controller),python_executed:false,
    immutable_evidence_count:inputs.readback.length,immutable_evidence:inputs.readback,
    explicit_predicates:predicates,free_globals:globals,original_missing_bindings:oldGlobals,
    missing_binding_regressions:bindingRegression,semantic_negatives:{count:negatives.length,rejected:negatives.length,checks:negatives},
    scope:"Exactly the three new validator bodies, their assembled external bindings, complete pinned originals, record joins, audit parsing, and transport metadata. No network, binary read, compiler, checker, source claim, or ref action."};
}
