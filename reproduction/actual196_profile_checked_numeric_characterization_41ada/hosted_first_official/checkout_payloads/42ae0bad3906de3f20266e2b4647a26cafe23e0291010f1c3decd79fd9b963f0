function auditRecovery(F, input, H) {
  let checks=0; const groups=[];
  function need(ok,label){checks++;if(checks>100000)throw Error("Metadata check bound");if(!ok)throw Error(label);}
  function eq(a,b,label){need(JSON.stringify(a)===JSON.stringify(b),label);}
  function raw(path){need(typeof F[path]==="string","Raw fixture: "+path);return F[path];}
  function j(path){return JSON.parse(raw(path));}
  function group(name,start){groups.push({name,checks:checks-start,status:"PASS"});}
  function fn(s,name){const m=s.match(new RegExp("^def "+name+"\\(","m"));need(!!m,"Function "+name);const p=m.index,q=s.indexOf("\ndef ",p+1);return s.slice(p,q<0?s.length:q+1);}
  for(const row of input.fixtures){const r=raw(row.path);need(H(r).sha256===row.sha256,"Fixture SHA "+row.path);need(H(r).bytes===row.bytes,"Fixture bytes "+row.path);}
  const plan=j("plan.json"), official=j("expected_official_plan.json"), original=j("original_evidence/original_official_plan.json"),
    cr=j("original_evidence/original_compile_receipt.json"), rq=j("requirements.json"),
    oldRq=j("history/original_hosted_source/requirements.json"),
    oldManifest=j("history/original_hosted_source/source_manifest.json"),
    batch=j("history/original_hosted_source/plan.json"),
    originalContext=j("original_evidence/original_execution_context.json"),
    primary=j("original_evidence/strict_failure_primary.json"),
    rootAccept=j("original_evidence/root_strict_acceptance.json"),
    peer=j("original_evidence/independent_strict_review.json"),
    intake=j("original_evidence/context_receipt.json"),
    contextPeer=j("original_evidence/context_independent_review.json"),
    endpoint=j("history/deterministic_reconstruction/derived/harness/endpoint_plan.json"),
    inventory=j("history/deterministic_reconstruction/derived/harness/import_inventory.json"),
    inputs=j("history/deterministic_reconstruction/derived/harness/execution_inputs.json"),
    deriv=j("source_derivation.json"), diag=j("diagnostic_contract.json"), budget=j("diagnostic_budget.json");
  const ROOT="/workspace/scratch/41adaf5a294f/",newD="profile_numeric_certificate_chain/stage0_official_recovery_0001";
  let start=checks;
  need(cr.status==="COMPILER_SUCCESS"&&cr.returncode===0,"Genuine original strict success");
  need(cr.source_sha256===plan.original_source_sha256&&cr.object_sha256===plan.original_object_sha256&&cr.object_bytes===128520,"Same strict source/object");
  eq(cr.protected_inputs_before,cr.protected_inputs_after,"Original compile before/after");
  need(Object.keys(cr.protected_inputs_before).length===2513,"Complete original strict map");
  need(primary.actual_official_helper_calls===0&&primary.official_kernel_replays===0&&primary.fresh_imported_endpoint_audits===0&&primary.stage1_started===false,"Original zero-proof preflight failure");
  need(rootAccept.status==="STRICT_COMPILED_SAME_OBJECT_OFFICIAL_RECOVERY_PENDING"&&rootAccept.source_recompile_authorized===false,"Actual Root strict adoption");
  need(peer.strict_compile_accepted===true&&peer.source_recompile_authorized===false&&peer.complete_compile_protections===2513,"Actual independent strict peer");
  need(rootAccept.independent_peer.sha256===H(raw("original_evidence/independent_strict_review.json")).sha256,"Root adopts exact strict peer");
  need(rootAccept.root_primary.sha256===H(raw("original_evidence/strict_failure_primary.json")).sha256,"Root adopts exact raw primary");
  for(const p of [primary,rootAccept]){need(p.source_commit===plan.original_source_commit,"Original source head");need(p.run_id===51876317247&&p.job_id===160384986987&&p.attempt===1,"Original provider identity");}
  need(intake.status==="PASS_EXACT_ORIGINAL_CONTEXT_ONLY_NO_PROOF_ACCEPTANCE"&&intake.whole_archive_preservations===1&&intake.zip_directory_attempts===1&&intake.selected_body_openings===1&&intake.other_archive_body_reads===0,"Actual one-member original intake");
  need(intake.selected.sha256===H(raw("original_evidence/original_execution_context.json")).sha256&&intake.selected.bytes===35021,"Exact original context");
  need(contextPeer.status==="PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_SELECTED_CONTEXT_CUSTODY","Independent context custody");
  need(originalContext.source_commit===plan.original_source_commit&&originalContext.original_run.id===51876317247&&originalContext.original_run.run_attempt===1,"Original startup context identity");
  need(originalContext.plan_sha256===H(raw("history/original_hosted_source/plan.json")).sha256,"Original batch plan from original context");
  need(originalContext.source_manifest_sha256===H(raw("history/original_hosted_source/source_manifest.json")).sha256,"Original source manifest from original context");
  need(originalContext.execution_review_sha256===H(raw("history/original_hosted_source/execution_review.json")).sha256,"Old review is exact historical evidence");
  group("original accepted strict evidence and selected context",start);
  start=checks;
  const destinations=new Map(rq.destinations.map(r=>[r.path,r]));
  need(destinations.size===2535&&rq.required_paths===2535&&Object.keys(rq.contents).length===1519,"Restoration scope");
  for(const r of oldRq.destinations)eq(destinations.get(r.path),r,"Original base destination unchanged");
  for(const [key,value]of Object.entries(oldRq.contents))eq(rq.contents[key],value,"Original payload locator unchanged");
  for(const r of rq.destinations){need(r.path.startsWith(ROOT)&&!r.path.includes("/../"),"Canonical original destination");need(r.content_key===r.sha256,"Content-addressed destination");const c=rq.contents[r.content_key];need(!!c&&c.sha256===r.sha256&&c.bytes===r.bytes,"Complete source/byte locator");if(c.kind==="git_blob")need(/^[a-f0-9]{40}$/.test(c.blob)&&c.repository==="taco-jpg/p196-algorithm","Exact repository blob");}
  for(const [path,pin]of Object.entries(original.files)){eq(official.files[path],pin,"Original official row");const r=destinations.get(ROOT+path);need(r&&r.sha256===pin.sha256&&r.bytes===pin.bytes,"Restored original official bytes");}
  for(const [path,pin]of Object.entries(cr.protected_inputs_before)){const p=path.startsWith(ROOT)?path.slice(ROOT.length):path;need(official.files[p]?.sha256===pin,"No strict protection lost");}
  eq(official.modules,original.modules,"Same original target descriptors");
  eq(official.accepted_module_pins,original.accepted_module_pins,"Same accepted dependency identities");
  eq(official.closures,original.closures,"Same complete original object closure");
  need(Object.keys(official.files).length===2535&&Object.keys(official.accepted_module_pins).length===86&&Object.keys(official.closures.ProfileCompactCertificateCompleteness).length===87,"Exact file/import/closure scope");
  need(official.source_packet_subdirectory===batch.package&&batch.package.endsWith("/hosted_linter_repair_0001"),"Correct real source package");
  need(inventory.modules.length===86&&inventory.accepted_dependency_modules===86&&inventory.prospective_total_module_closure===87,"Actual emitted inventory");
  need(endpoint.endpoint_count===3&&endpoint.module_count===1&&endpoint.source_sha256===cr.source_sha256,"Actual three-endpoint source plan");
  eq(endpoint.endpoints,official.modules[0].endpoints,"Ordered unqualified endpoints");
  group("all original protections, payloads and same-object closure",start);
  start=checks;
  const pairs={coordinator:["history/original_hosted_source/run_fixed_batch.py","run_first_official.py"],
    binding_guard:["history/original_hosted_source/batch_binding.py","batch_binding.py"],
    wrapper_template:["history/original_hosted_source/templates/ProfileCompactCertificateCompleteness/run_first_replay.py.template","run_first_replay.py.template"],
    restorer:["history/original_hosted_source/restore_inputs.py","restore_inputs.py"],
    producer:["history/original_hosted_source/print_retained_diagnostics.py","print_retained_diagnostics.py"],
    workflow:["history/original_hosted_source/workflow.yml.draft","workflow.yml.draft"]};
  for(const [role,[a,b]]of Object.entries(pairs)){
    const d=deriv.operations[role];let text=raw(a);need(H(text).sha256===d.parent_sha256,"Parent "+role);
    let replacements=0;
    for(const op of d.operations){need(op.from.length>0&&op.count<=4096,"Bounded source operation");need(text.split(op.from).length-1===op.count,"Literal occurrences "+role);need(H(text).sha256===op.input_sha256,"Step input "+role);text=text.split(op.from).join(op.to);need(H(text).sha256===op.output_sha256,"Step output "+role);replacements+=op.count;}
    eq(text,raw(b),"Exact forward source "+role);need(H(text).sha256===d.output_sha256&&H(text).bytes===d.output_bytes,"Final source identity "+role);
    for(const op of d.operations.slice().reverse())for(const p of op.positions_in_output.slice().reverse()){need(text.slice(p,p+op.to.length)===op.to,"Inverse anchor "+role);text=text.slice(0,p)+op.from+text.slice(p+op.to.length);}
    eq(text,raw(a),"Exact inverse source "+role);need(d.operation_count===d.operations.length&&d.replacement_count===replacements,"Exact derivation counters "+role);
  }
  let wrapper=raw("run_first_replay.py.template");
  for(const[token,pin]of Object.entries(deriv.wrapper_actual_tokens)){need(wrapper.split(token).length===2,"Exactly one wrapper token");wrapper=wrapper.replace(token,pin);}
  eq(wrapper,raw("expected_run_first_replay.py"),"Five exact actual wrapper bindings");
  need(!wrapper.includes("/hosted_fixed_batch' and"),"No stale source-scope predicate");
  for(const n of ["need","sha","write","_audit","main"])eq(fn(raw(pairs.wrapper_template[0]),n),fn(raw("run_first_replay.py.template"),n),"Unchanged proof wrapper function "+n);
  for(const n of ["need","digest","checked","dump","load_json","safe_relative","api","copy_exact","sanitized_environment","child","load_guard"])eq(fn(raw(pairs.coordinator[0]),n),fn(raw("run_first_official.py"),n),"Unchanged coordinator helper "+n);
  need(!/def (compile_stage|prepare_stage|freeze_official)\(/.test(raw("run_first_official.py")),"No target compiler path");
  group("exact source deltas and retained proof functions",start);

  start=checks;
  const coord=raw("run_first_official.py"),guard=raw("batch_binding.py"),restorer=raw("restore_inputs.py"),
    producer=raw("print_retained_diagnostics.py"),workflow=raw("workflow.yml.draft"),
    activation=j("activation_contract.json");
  const named={
    requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",
    binding_guard_sha256:"batch_binding.py",official_template_sha256:"run_first_replay.py.template",
    official_plan_sha256:"expected_official_plan.json",official_wrapper_sha256:"expected_run_first_replay.py",
    helper_sha256:"replay_owned_module.py",workflow_sha256:"workflow.yml.draft",
    diagnostic_sha256:"print_retained_diagnostics.py",diagnostic_contract_sha256:"diagnostic_contract.json",
    diagnostic_budget_sha256:"diagnostic_budget.json",strict_acceptance_sha256:"original_evidence/root_strict_acceptance.json",
    original_context_sha256:"original_evidence/original_execution_context.json",
    original_compile_receipt_sha256:"original_evidence/original_compile_receipt.json",
    original_official_plan_sha256:"original_evidence/original_official_plan.json"};
  for(const[key,path]of Object.entries(named))need(plan[key]===H(raw(path)).sha256,"Named-file current pin "+key);
  need(coord.includes("PLAN_SHA = '"+H(raw("plan.json")).sha256+"'"),"Coordinator exact plan literal");
  need(restorer.includes("REQUIREMENTS_SHA = '"+H(raw("requirements.json")).sha256+"'"),"Restorer exact requirements literal");
  for(const [constant,path]of [
    ["DOWNLOADER_SHA","helpers/download_bootstrap_artifacts.py"],
    ["RUNTIME_RESTORER_SHA","helpers/restore_runtime_portable.py"]]){
    const row=input.source_rows.find(x=>x.path===path);need(!!row,"Helper source descriptor");
    need(restorer.includes(constant+" = '"+row.sha256+"'"),"Unchanged runtime helper pin "+constant);
  }
  const constants={
    ORIGINAL_COMPILED_HEAD:plan.original_source_commit,ORIGINAL_SOURCE_SHA:cr.source_sha256,
    ORIGINAL_COMPILE_SHA:H(raw("original_evidence/original_compile_receipt.json")).sha256,
    ORIGINAL_OBJECT_SHA:cr.object_sha256,ORIGINAL_PRIMARY_SHA:H(raw("original_evidence/strict_failure_primary.json")).sha256,
    ORIGINAL_CONTEXT_SHA:H(raw("original_evidence/original_execution_context.json")).sha256,
    ORIGINAL_BATCH_PLAN_SHA:H(raw("history/original_hosted_source/plan.json")).sha256,
    ORIGINAL_BATCH_REVIEW_SHA:H(raw("history/original_hosted_source/execution_review.json")).sha256,
    ORIGINAL_OFFICIAL_PLAN_SHA:H(raw("original_evidence/original_official_plan.json")).sha256,
    COMPILER_SHA:official.compiler_sha256,CHECKER_SHA:official.checker_sha256,HELPER_SHA:plan.helper_sha256};
  for(const[key,pin]of Object.entries(constants))need(guard.includes(key+" = '"+pin+"'"),"Exact original guard constant "+key);
  for(const role of ["actual_strict_acceptance","actual_strict_peer","actual_original_context_intake","actual_original_context_peer"]){
    const row=plan[role];need(row&&row.sha256===H(raw(row.path)).sha256&&row.bytes===H(raw(row.path)).bytes,"Genuine actual input descriptor "+role);
    need(j(row.path).status===row.status,"Genuine actual status "+role);
  }
  need(activation.required_root_review_status==="PASS_NUMERIC_CERTIFICATE_STAGE0_OFFICIAL_RECOVERY_SOURCE_AND_EXECUTION_BOUNDARY","Distinct new Root gate");
  need(activation.required_exact_review_and_dispatch_fields.source_manifest_sha256===null,"Declared manifest self-reference slot only");
  const exactFields=activation.required_exact_review_and_dispatch_fields;
  for(const[key,value]of Object.entries(exactFields)){
    if(key==="source_manifest_sha256")continue;
    const actual=key==="plan_sha256"?H(raw("plan.json")).sha256:key==="coordinator_sha256"?H(coord).sha256:plan[key];
    need(actual===value,"Current Root binding contract "+key);
  }
  need(coord.includes("type(review['maximum_new_target_compilations']) is int")&&coord.includes("review['maximum_new_target_compilations'] == 0"),"Strict integer-zero new compile authorization");
  need(coord.includes("dispatch['schema'] == '"+activation.required_dispatch_schema+"'")&&coord.includes("dispatch['mode'] == '"+activation.required_dispatch_mode+"'"),"Actual dispatch schema and mode, never peer schema");
  need(guard.indexOf("current_package, current, current_context = recovery_authority()")<guard.indexOf("package, batch, original_context = authority()"),"Fresh authority precedes historical provenance");
  need(coord.includes("state['actual_official_helper_calls'] = None")&&coord.includes("actual_proof_status_requires_original_retained_receipts"),"No completed proof inferred on child failure");
  need(workflow.includes(plan.branch)&&workflow.includes(plan.package)&&workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("workflow_dispatch:"),"Separate first-push workflow");
  group("all named current digests, actual gates and first-operation scope",start);
  start=checks;
  const selectorRecords=[];
  function selectors(source,scope,bindings){
    for(const[alias,value]of Object.entries(bindings)){
      const expression=new RegExp("\\b"+alias+"((?:\\[(?:'[^'\\n]+'|\"[^\"\\n]+\"|[0-9]+)\\])+)","g");
      let m,count=0;
      while((m=expression.exec(source))!==null){
        need(++count<=2048,"Bounded literal selector enumeration");
        const keys=[...m[1].matchAll(/\[(?:'([^'\n]+)'|"([^"\n]+)"|([0-9]+))\]/g)].map(k=>k[3]===undefined?(k[1]===undefined?k[2]:k[1]):Number(k[3]));
        let current=value;
        for(const key of keys){need(current!==null&&typeof current==="object"&&Object.prototype.hasOwnProperty.call(current,key),"Actual JSON field "+scope+":"+alias+m[1]);current=current[key];}
        selectorRecords.push({scope,alias,keys});
      }
    }
  }
  selectors(fn(guard,"recovery_authority"),"fresh guard",{
    plan,primary,actual:plan.actual_strict_acceptance,accepted:rootAccept,peer,
    intake:plan.actual_original_context_intake,receipt:intake,context_peer:contextPeer});
  selectors(fn(guard,"require_official_authorization"),"same-object authorization",{
    current:plan,batch,original_context:originalContext,original_plan:original,stage_plan:official,
    stage:batch.stages[0],row:official.modules[0],cr});
  selectors(fn(guard,"authority"),"unchanged original provenance",{
    context:originalContext,plan:batch,manifest:oldManifest,review:j("history/original_hosted_source/execution_review.json")});
  selectors(fn(coord,"context"),"fresh dispatch", {plan});
  selectors(fn(coord,"execute"),"same-object coordinator",{plan,requirements:rq,original_plan:original,official_plan:official,cr});
  selectors(fn(coord,"execute").slice(fn(coord,"execute").indexOf("    row = official_plan['modules'][0]")),"same-object target row",{row:official.modules[0]});
  selectors(fn(wrapper,"source_scope"),"corrected wrapper scope",{plan:official,source:endpoint,inventory,row:official.modules[0]});
  selectors(fn(wrapper,"protected"),"unchanged compiler evidence",{plan:official,cr});
  selectors(fn(restorer,"main"),"restorer original scope",{requirements:rq});
  need(selectorRecords.length>=200,"Material literal field coverage");
  for(const row of originalContext.bindings?Object.values(originalContext.bindings):[])need(typeof row==="string","Original observed binding type");
  for(const row of input.source_rows){
    need(typeof row.path==="string"&&!row.path.startsWith("/")&&!row.path.split("/").includes("..")&&!row.path.includes("\\"),"Canonical packet source path");
    need(/^[a-f0-9]{40}$/.test(row.git_blob)&&/^[a-f0-9]{64}$/.test(row.sha256)&&Number.isSafeInteger(row.bytes)&&row.bytes>=0,"Exact source descriptor shape");
  }
  need(input.future_runtime_json_is_declared_not_observed===true,"Future receipt/provider shape distinguished from originals");
  group("actual consumed JSON selectors and declared future boundary",start);
  start=checks;
  const paths=input.expected_source_paths;
  need(paths.length===204&&new Set(paths).size===204,"Exact complete prepared source path scope");
  const keys=new Set(Object.keys(official.files));
  for(const entry of inventory.modules){keys.add(ROOT+entry.source);keys.add(ROOT+entry.object);}
  for(const path of paths)keys.add(newD+"/prepared_source/"+path);
  for(const name of ["source_manifest.json","execution_review.json","dispatch.json"])keys.add(newD+"/prepared_source/"+name);
  for(const name of ["execution_context.json","active_workflow.yml"])keys.add(newD+"/"+name);
  for(const name of ["plan.json","run_first_replay.py","replay_owned_module.py","metadata_binding.json"])keys.add(newD+"/official_gate/"+name);
  need(keys.size===2920&&plan.expected_official_protection_keys===keys.size,"Full before/after protection key scope derived without a proof");
  need(plan.prepared_source_file_count===paths.length&&budget.expected_official_protection_keys===keys.size,"Expected count consumers agree");
  for(const r of rq.destinations)need(!r.path.startsWith(ROOT+newD+"/"),"Fresh runtime/recovery destinations disjoint from every restored original");
  eq(rq.runtime,oldRq.runtime,"Unchanged pinned runtime identity");
  eq(rq.artifacts,oldRq.artifacts,"Unchanged artifact transport descriptors");
  need(plan.maximum_new_target_compilations===0&&plan.maximum_new_same_object_replays===1&&plan.maximum_new_endpoint_audits===3&&plan.stage1_execution_authorized===false,"Smallest incomplete proof stage only");
  group("exact full protection map and runtime separation",start);
  start=checks;
  const startSelection=producer.indexOf("    selections = ["),endSelection=producer.indexOf("\n    ]",startSelection);
  need(startSelection>=0&&endSelection>startSelection,"Static bounded producer selection");
  const selections=producer.slice(startSelection,endSelection),observedRoles=[];
  const base={package:"{GITHUB_WORKSPACE}/"+plan.package,D:ROOT+newD,STATE:ROOT+newD+"/hosted_first_official",
    gate:ROOT+newD+"/official_gate",official:ROOT+newD+"/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001"};
  const rowPattern=/^\s*\('([^']+)', (.*), (ROOT|workspace)\),$/gm;
  for(const match of selections.matchAll(rowPattern)){
    const terms=match[2].split(" / ");need(terms.length>=2&&terms.length<=4,"Bounded fixed producer path");
    let path=base[terms[0]];need(typeof path==="string","Known fixed producer base");
    for(const term of terms.slice(1)){
      let suffix;
      if(/^'[^']*'$/.test(term))suffix=term.slice(1,-1);
      else if(term==="(name + '.json')")suffix="ProfileCompactCertificateCompleteness.json";
      else throw Error("Unrecognized producer path expression");
      path+="/"+suffix;
    }
    observedRoles.push({role:match[1],path,root:match[3]==="ROOT"?"workspace_root":"workspace"});
  }
  eq(observedRoles,diag.fixed_roles,"All exact ordered producer/contract paths");
  need(diag.fixed_role_count===25&&observedRoles.length===25&&new Set(observedRoles.map(x=>x.role)).size===25,"Exactly twenty-five distinct evidence roles");
  need(diag.producer_sha256===H(producer).sha256&&diag.producer_bytes===H(producer).bytes,"Producer contract identity");
  need(producer.includes("'schema': '"+diag.protocol_schema+"'")&&producer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024")&&producer.includes("MAX_TOTAL_BYTES = 32 * 1024 * 1024")&&producer.includes("CHUNK_BYTES = 3072"),"Exact framing and bounded transport constants");
  let totalRaw=0,totalBase64=0,chunks=0;
  need(budget.per_role.length===25,"One byte budget per fixed role");
  budget.per_role.forEach((row,i)=>{
    eq({role:row.role,path:row.path,root:row.root},observedRoles[i],"Ordered budget role");
    const size=row.successful_path_raw_byte_upper_bound;need(Number.isSafeInteger(size)&&size>0&&size<=diag.maximum_file_bytes,"Per-file raw allocation");
    need(row.base64_byte_upper_bound===4*Math.ceil(size/3),"Per-file padded base64 allocation");
    need(row.maximum_chunks===Math.ceil(size/diag.chunk_bytes),"Per-file chunk allocation");
    totalRaw+=size;totalBase64+=row.base64_byte_upper_bound;chunks+=row.maximum_chunks;
  });
  need(totalRaw===budget.aggregate_raw_byte_upper_bound&&totalRaw<=diag.maximum_total_bytes,"Complete valid-success raw budget");
  need(totalBase64===budget.aggregate_per_file_base64_byte_upper_bound&&chunks===budget.maximum_chunk_records,"Complete valid-success padded transport budget");
  need(budget.raw_cap===diag.maximum_total_bytes&&budget.file_cap===diag.maximum_file_bytes,"Budget matches enforced producer caps");
  need(coord.includes("<= 262144")&&budget.context_enforced_before_restoration_maximum_bytes===262144,"Actual context cap enforced before restoration");
  const literalRoles={official_plan:H(raw("expected_official_plan.json")).bytes,official_wrapper:H(raw("expected_run_first_replay.py")).bytes,active_workflow:H(workflow).bytes};
  for(const[role,size]of Object.entries(literalRoles))need(budget.per_role.find(r=>r.role===role).successful_path_raw_byte_upper_bound===size,"Exact fixed-size budget "+role);
  const retained=workflow.slice(workflow.indexOf("          path: |")).split("\n").slice(1).map(s=>s.trim()).filter(Boolean);
  function covered(path){const p=path.replace("{GITHUB_WORKSPACE}/","");return retained.some(r=>r.includes("*")?new RegExp("^"+r.replace(/[.+?^$()|[\]\\]/g,"\\$&").replace(/\*/g,"[^/]*")+"$").test(p):(p===r||p.startsWith(r+"/")));}
  for(const row of observedRoles)need(covered(row.path),"Always-retained exact producer path "+row.role);
  for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","original_log_sha256","original_log_bytes"])need(diag[key]===null,"Future original identity unbound "+key);
  need(plan.actual_recovery_source_commit===null&&plan.actual_run_id===null&&plan.actual_official_result===null&&plan.activation_authorized===false,"No invented execution or acceptance");
  group("bounded original evidence framing, storage and pending execution",start);
  return {schema:"p196-certificate-stage0-official-recovery-author-metadata-audit-v1",
    status:"PASS_AUTHOR_SOURCE_METADATA_CHECKS",independent_review:false,checks,groups,
    metadata_program_sha256:H(raw("validation/metadata_shape_audit.js")).sha256,
    metadata_input_sha256:H(JSON.stringify(input,null,2)+"\n").sha256,
    actual_json_selector_count:selectorRecords.length,literal_json_selectors:selectorRecords,
    prepared_source_files:204,original_strict_protections:2513,original_official_files:2523,
    restoration_paths:2535,restoration_payloads:1519,expected_full_protection_keys:2920,
    accepted_imports:86,closure:87,producer_roles:25,aggregate_raw_budget:totalRaw,aggregate_padded_base64_budget:totalBase64,
    original_source_and_object_unchanged:true,subject_imports:0,subject_executions:0,python_ast_calls:0,
    compiler_calls:0,checker_calls:0,proof_calls:0,original_log_reads:0,original_archive_reads:0,
    original_intakes_repeated:0,activation_authorized:false};
}
