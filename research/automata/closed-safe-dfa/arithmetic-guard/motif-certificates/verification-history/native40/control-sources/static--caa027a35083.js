function checkNative40AdopterCurrentSelectors(D,B,H){
  const checks=[],findings=[];
  const require=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);};
  const equal=H.equal,exact=(a,b,name)=>require(equal(a,b),name);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  const read=(w,label,pin)=>{require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" complete wrapper");exact(H.textPin(w.raw),w.pin,label+" whole bytes");if(pin)exact(w.pin,pin,label+" exact pin");return JSON.parse(w.raw);};
  const values={};
  for(const[k,p]of Object.entries(B.document_pins)){
    if(k==="current_publisher_source"){exact(H.textPin(D[k].raw),p,k+" whole source");exact(D[k].pin,p,k+" wrapper");}
    else values[k]=read(D[k],k,p);
  }
  for(const[k,v]of Object.entries(B.records))exact(values[k],v,"whole current immutable record "+k);
  const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption;
  const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback;
  exact(plan.counts,B.expected_counts,"frozen seven-source counts");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy208 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual40 original208 execution origin");
  exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"observer original208 authority is immutable");
  exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"explicit concurrent held-union boundary");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact actual observer input");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){native[name]=read(observedInput.documents[name],"actual original "+name);refs[name]=observedInput.documents[name].pin;}
  exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"all six original document roles");
  exact(obs.schema,"P196_FINITE196_NATIVE40_OBSERVATION_V1","current observation schema");
  require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified actual observation status");
  exact(obs.findings,[],"no actual observation findings");
  require(Array.isArray(obs.checks)&&obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates pass");
  exact(obs.plan,B.plan,"actual observer exact plan");
  exact(obs.documents,refs,"all six original observer document pins");
  exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"observation exact actual origin");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
  exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"sole terminal original run");
  require(Array.isArray(native.jobs.jobs)&&native.jobs.jobs.length===1,"one original native job");
  exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"sole terminal original job identity");
  exact(native.activation,plan.original_activation,"entire original published activation");
  exact(refs.activation,plan.frozen.activation,"original activation byte identity");
  const inv=native.inventory,custody=native.custody;
  exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE40_RESULT_V1",B.origin.run_id,B.origin.head],"actual original result origin");
  exact(native.result.inventory,refs.inventory,"original result inventory identity");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE40_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"exact whole current inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"complete original member inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer read every original member");
  exact(refs.custody,B.actual_evidence.custody,"exact raw Root custody identity");
  exact(custody,B.current_custody_record,"whole actual Root custody record retained");
  exact([custody.schema,custody.status],["P196_ROOT_NATIVE40_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"actual immutable pre-observation custody schema");
  exact(custody.origin,B.origin,"current custody full original origin");
  for(const key of ["run","jobs","result","inventory"])exact(custody[key],refs[key],"direct current custody pin "+key);
  exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"distinct activation serialization preserves whole values");
  exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"actual saved activation member identity");
  require(!equal(custody.activation_saved,refs.activation),"distinct published and native serialization pins retained");
  exact([custody.member_readback,custody.physical_readback,custody.physical_checkpoint],[D.member_readback.pin,D.physical_stage_readback.pin,B.actual_evidence.physical_commit],"current custody physical whole-read chain");
  exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.all_member_bytes_available,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,true,[]],"complete current custody counts and whole bytes");
  exact([custody.source_invocations,custody.imported_type_invocations,custody.prior_provider_compiler_invocations],[6,3,0],"exact original source/type entries and no accepted-source recompile");
  exact([custody.original_source_type_pass,custody.original_source_fail,custody.original_explicit_uninvoked],[[0,5,6].map(i=>plan.targets[i].module),[1,2,3].map(i=>plan.targets[i].module),[plan.targets[4].module]],"Root preserved measured source/type partition");
  exact(custody.full_public_types_pass,6,"six complete current public types");
  exact([custody.observer_invocations,custody.adopter_invocations],[0,0],"immutable custody pre-observation snapshot stays truthful");
  exact([rawReadback.schema,rawReadback.status],["P196_ROOT_NATIVE40_ORIGINAL_COMPLETE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBER_BYTES_VERIFIED"],"actual complete member readback schema");
  exact([rawReadback.inventory,rawReadback.raw_tree],[refs.inventory,inv.raw_tree],"whole member readback exact original identities");
  exact([rawReadback.physical_checkpoint,rawReadback.physical_readback],[B.actual_evidence.physical_commit,D.physical_stage_readback.pin],"whole member physical checkpoint");
  exact([rawReadback.file_count,rawReadback.unique_blob_count,rawReadback.total_bytes,rawReadback.text_paths,rawReadback.binary_paths,rawReadback.findings],[inv.file_count,inv.unique_blob_count,inv.total_bytes,66,6,[]],"complete72/66text/6binary cardinality");
  exact([rawReadback.text_bytes,rawReadback.binary_bytes,rawReadback.original_log_requests,rawReadback.prior_provider_binary_acquisitions],[744533,1290928,1,0],"whole byte partition and no prior-provider binary acquisition");
  require(Array.isArray(rawReadback.files)&&rawReadback.files.length===inv.file_count,"every whole current member represented");
  require(rawReadback.files.every(r=>r.whole_bytes_available===true),"every original member fully available");
  const binaryRows=rawReadback.files.filter(r=>r.path.endsWith(".olean"));
  exact(binaryRows.length,6,"all six complete original binary objects");
  require(Array.isArray(rawReadback.binary_readbacks)&&rawReadback.binary_readbacks.length===binaryRows.length,"whole binary readback rows complete");
  exact(rawReadback.binary_readbacks.map(r=>r.path).sort(),binaryRows.map(r=>r.path).sort(),"exact binary whole-read membership");
  for(const row of rawReadback.binary_readbacks){
    exact([row.pin,row.encoding,row.whole_verified,row.physical_checkpoint],[binaryRows.find(r=>r.path===row.path).pin,"base64",true,B.actual_evidence.physical_commit],"binary original whole bytes "+row.path);
  }
  const rb={...rawReadback,members:rawReadback.files.map(r=>({path:r.path,pin:r.pin,matched:r.whole_bytes_available===true}))};
  const logEntry=values.original_log_entry;
  exact([logEntry.schema,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.attempt,logEntry.run_number,logEntry.requests_authorized,logEntry.automatic_retry],["P196_ROOT_NATIVE40_ORIGINAL_LOG_ENTRY_V1",B.origin.run_id,B.origin.job_id,B.origin.head,1,1,1,false],"exact sole original log entry");
  exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log whole pin and single-request custody");
  const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
  exact([observerReceipt.schema,observerReceipt.status],["P196_ROOT_NATIVE40_ACTUAL_OBSERVER_RECEIPT_V1","ACTUAL_ORIGINAL_OBSERVER_COMPLETE_NO_ADMISSION_YET"],"current actual observer receipt");
  exact([observerReceipt.entry,observerReceipt.result,observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],
    [D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin,B.observer_peer],"current observer exact entry/source/input/result");
  exact([observerReceipt.comparisons,observerReceipt.findings,observerReceipt.complete_batch,observerReceipt.all_current_members_read,observerReceipt.current_member_count,observerReceipt.admitted_candidates,observerReceipt.public_types,observerReceipt.ordered_audits],
    [obs.comparisons,[],obs.complete_batch,true,inv.file_count,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],"receipt reflects actual complete observation");
  exact([observerReceipt.actual_observer_invocations,observerReceipt.prior_provider_recompilations,observerReceipt.original_endpoint_requests,observerReceipt.adopter_invocations],[1,0,0,0],"one actual observer and no native/original/adopter replay");
  exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE40_OBSERVER_ENTRY_V1","ROOT_AUTHORIZED_SINGLE_PURE_CURRENT_BYTE_OBSERVATION"],"exact sole actual observer entry");
  exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.origin],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head}],"actual observer entry exact subject/origin");
  exact([observerEntry.current_member_count,observerEntry.current_member_bytes,observerEntry.authorized_observer_invocations,observerEntry.automatic_retry_allowed,observerEntry.source_or_type_or_provider_compiler_invocations_authorized],[inv.file_count,inv.total_bytes,1,false,0],"actual entry whole member counts and isolated boundary");
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE40_BOUND_OBSERVER_PEER_V1","CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW",[]],"distinct bound observer review closed");
  exact(observerPeer.subject,{source:B.observer,plan:B.plan,input:D.observer_input.pin},"current exact observer review subject");
  exact([observerPeer.static_checker,observerPeer.static_input_map,observerPeer.exact_reproduced_checks,observerPeer.static_comparisons],[B.observer_static_review.checker,B.observer_static_review.input_map,B.observer_static_review.checks,343],"complete reproduced current observer static");
  require(observerPeer.root_checks.length===5&&observerPeer.root_checks.every(r=>r.ok===true)&&observerPeer.comparison_count===348,"all five Root joins plus343 complete checks");
  exact([observerPeer.actual_custody,observerPeer.whole_member_readback,observerPeer.physical_checkpoint,observerPeer.member_count,observerPeer.member_bytes,observerPeer.pre_entry_all_members_rehydrated],[refs.custody,D.member_readback.pin,B.actual_evidence.physical_commit,inv.file_count,inv.total_bytes,true],"distinct review whole current-byte bindings");
  exact(observerPeer.execution,{observer:0,source_compiler:0,type_compiler:0,original_endpoint:0},"distinct review remains pure");

  exact(plan.current_publication_history,B.current_native40_publication_history,"whole actual40 publication history");
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"whole separate complete Python data gate");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"historical syntax-only qualification retained");
  const publicationReceipt=values.current_publication_receipt,publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
  exact([publicationReceipt.schema,publicationReceipt.status],["P196_ROOT_NATIVE40_PUBLICATION_RECEIPT_V1","ORIGINAL_NATIVE40_ENTERED_RESULTS_PENDING"],"actual publisher immutable precompletion receipt schema");
  exact([publicationReceipt.entry,publicationReceipt.publisher,publicationReceipt.result,publicationReceipt.activation],[D.current_publication_entry.pin,B.control_publisher,D.current_publication_result.pin,refs.activation],"current publisher complete immutable chain");
  exact([publicationReceipt.stage_commit,publicationReceipt.stage_readback,publicationReceipt.origin,publicationReceipt.automatic_retry_allowed],[B.origin.stage,D.current_initial_stage_readback.pin,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head,attempt:1,run_number:1},false],"actual original registration and publication stage");
  exact([publicationReceipt.original_log_requests,publicationReceipt.observer_invocations,publicationReceipt.adopter_invocations],[0,0,0],"immutable publisher precompletion counters retained");
  exact([publicationEntry.schema,publicationEntry.status,publicationEntry.publisher,publicationEntry.controller,publicationEntry.manifest,publicationEntry.workflow,publicationEntry.peer,publicationEntry.release],["P196_ROOT_NATIVE40_NATIVE_PUBLICATION_ENTRY_V1","ROOT_AUTHORIZED_ONE_FIXED_BATCH_PUBLICATION",B.control_publisher,plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"exact current publisher entry");
  exact([publicationEntry.stage_commit,publicationEntry.stage_readback,publicationEntry.automatic_retry_allowed],[B.origin.stage,D.current_initial_stage_readback.pin,false],"publisher actual original parent");
  exact([publicationEntry.source_count,publicationEntry.complete_public_type_count,publicationEntry.ordered_audit_count,publicationEntry.prior_provider_compiler_invocations_authorized],[7,21,21,0],"exact single fixed seven-source authorization");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original publication six parent checks");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"actual activation exact frozen source controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[7,21,21,0],"frozen seven sources21 types and no provider recompile");
  exact([B.current_native40_publication_history.publisher_invocations,B.current_native40_publication_history.actual_native_activations],[1,1],"whole current publisher/native history");
  const publisherSource=D.current_publisher_source;
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native40 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=values.current_release,rootPeer=values.current_control_peer,currentManifest=values.current_manifest;
  exact([rootRelease.schema,rootRelease.status],["P196_ROOT_FINITE196_NATIVE40_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact current flat release");
  for(const [key,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,publisher:B.control_publisher}))exact(rootRelease[key],pin,"literal current flat release "+key);
  exact([rootRelease.source_count,rootRelease.public_type_count,rootRelease.ordered_audit_count,rootRelease.source_invocations_authorized,rootRelease.prior_provider_compiler_invocations_authorized,rootRelease.automatic_retry_allowed],[7,21,21,7,0,false],"release fixed scope and no replay");
  exact(rootRelease.source_order,plan.targets.map(t=>t.module),"released exact topological source order");
  exact(rootRelease.current_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"released exact adopted208 authority");
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_ROOT_FINITE196_NATIVE40_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE40_CONTROL",[]],"actual current control peer closed");
  exact([rootPeer.subject.controller,rootPeer.subject.manifest,rootPeer.subject.workflow,rootPeer.subject.publisher],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,B.control_publisher],"whole current control subject");
  exact([rootPeer.static.comparisons,rootPeer.static.findings,rootPeer.static.root_reproduced_exact,rootPeer.static.whole_input_roles,rootPeer.static.whole_input_unique_documents,rootPeer.static.whole_input_bytes],[3109,[],true,116,106,13715323],"complete reproduced current static review");
  exact([currentManifest.counts,currentManifest.limits],[plan.counts,plan.limits],"literal frozen counts and limits");
  exact(currentManifest.baseline,plan.baseline,"entire original208 manifest baseline");
  exact(currentManifest.current_consumption,{authority:D.prior_consumption.pin,count:1152,excluded_source_ids:ledger.excluded_source_ids},"unchanged full original1152 source ledger");
  exact(currentManifest.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),plan.expected_inputs_verified.verified,"all seven exact current source/driver/API/peer tuples");
  exact([plan.expected_inputs_verified.manifest,plan.expected_inputs_verified.baseline,plan.expected_inputs_verified.counts,plan.expected_inputs_verified.excluded_source_count],[plan.frozen.manifest,plan.baseline,plan.counts,1152],"exact full original verification output");
  const initialStageReadback=values.current_initial_stage_readback;
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.origin.stage,0],"actual current control-stage byte custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all current stage placements exact");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"canonical current staged control "+row.name);
  const gateReceipt=values.complete_validation_receipt,gateResult=values.complete_validation_result;
  exact([gateReceipt.schema,gateReceipt.status],["P196_ROOT_NATIVE40_ACTUAL_DATA_GATE_RECEIPT_V1","ACTUAL_ORIGINAL_DATA_VALIDATION_PASS_CLOSED"],"actual complete isolated data gate closed");
  exact([gateReceipt.controller,gateReceipt.manifest,gateReceipt.result],[plan.frozen.controller,plan.frozen.manifest,D.complete_validation_result.pin],"gate exact controller/manifest/result roles");
  exact([rootRelease.actual_data_gate,rootPeer.actual_data_gate,publicationEntry.actual_data_gate],[D.complete_validation_receipt.pin,D.complete_validation_receipt.pin,D.complete_validation_receipt.pin],"control/publisher bind separate actual full Python gate");
  exact([gateResult.schema,gateResult.status,gateResult.input,gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",B.actual_complete_validation_preflight.input,372,46761034,[]],"actual gate all372 whole documents");
  require(Array.isArray(gateResult.cases)&&gateResult.cases.length===1,"exact sole data validation case");
  const gateCase=gateResult.cases[0];
  exact([gateCase.name,gateCase.controller,gateCase.manifest,gateCase.actual_outcome,gateCase.matches_expected,gateCase.exception,gateCase.require_evaluations,gateCase.validate_inputs_distinct_require_sites,gateCase.validate_inputs_predicate_sites.length,gateCase.validate_inputs_unvisited_require_sites,gateCase.require_failures,gateCase.api_adapter_attempts],["fresh_native40_full_validation",plan.frozen.controller,plan.frozen.manifest,"RETURNED",true,null,3641,788,788,[],[],[]],"every complete actual Python predicate reached successfully");
  exact(gateCase.inputs_verified,plan.expected_inputs_verified,"full actual original verification output equals reviewed plan");
  exact([gateReceipt.actual_require_evaluations,gateReceipt.actual_predicate_sites,gateReceipt.all_sites_visited,gateReceipt.whole_documents,gateReceipt.whole_document_bytes],[3641,788,true,372,46761034],"actual complete gate counters");
  exact(gateReceipt.scope,{whole_controller_AST_parse:true,selected_exact_functions_compiled_and_executed:true,whole_controller_compile:false,controller_main:false,Lean_source_or_driver:false,provider_restore:false},"exact actual gate parse/selected-function scope without whole-module execution");
  exact([gateResult.execution.data_only_checker_invocations,gateResult.execution.extracted_validate_inputs_invocations],[1,1],"single isolated data gate execution");
  for(const key of ["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","original_endpoint_requests","observer_invocations","adopter_invocations","publisher_invocations"])exact(gateResult.execution[key],0,"complete data gate no "+key);

  return{schema:"P196_NATIVE40_ADOPTER_CURRENT_SELECTOR_CHECKS_V1",status:findings.length?"FINDINGS":"BOUNDED_CURRENT_METADATA_SELECTORS_CLOSED",checks,comparisons:checks.length,findings,excluded_scope:["retained historical validator invocation","provider union/output construction","physical observer companion not yet supplied at checker preparation"],execution:{adopter:0,observer:0,native:0,source:0,type:0,original_endpoints:0}};
}

function checkNative40AdopterPreparation(A,D,H){
  const checks=[],findings=[],equal=H.equal;
  const test=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);};
  const eq=(a,b,name)=>test(equal(a,b),name);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  for(const[k,w]of Object.entries(A)){test(w&&typeof w.raw==="string"&&pinOK(w.pin),"complete static wrapper "+k);eq(H.textPin(w.raw),w.pin,"whole static artifact "+k);}
  const B=JSON.parse(A.bindings.raw),inv=JSON.parse(A.inverse.raw),map=JSON.parse(A.input_map.raw);
  eq(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"all exact current roles");
  for(const[k,p]of Object.entries(B.document_pins)){test(D[k]&&typeof D[k].raw==="string","whole current wrapper "+k);eq(D[k].pin,p,"exact document pin "+k);eq(H.textPin(D[k].raw),p,"whole current bytes "+k);}
  const v=Object.fromEntries(Object.entries(D).filter(([k])=>k!=="current_publisher_source").map(([k,w])=>[k,JSON.parse(w.raw)]));
  const source=A.source.raw,prefix=A.retained_prefix.raw,prior=A.prior_source.raw;
  eq(prefix+inv.prior_output_constructor,prior,"whole prior helper reconstruction");
  eq(H.textPin(inv.prior_output_constructor),inv.prior_output_constructor_pin,"removed old output constructor identity");
  eq(source,prefix+"\nconst NATIVE40_ADOPTION_BINDINGS="+A.bindings.raw.trim()+";\n"+inv.entire_current_append,"whole current helper reconstruction");
  eq(inv.prior_source,A.prior_source.pin,"inverse prior source");eq(inv.retained_prefix,A.retained_prefix.pin,"inverse literal retained prefix");eq(inv.current_source,A.source.pin,"inverse current source");
  test(!prefix.includes("function buildFinite196Native39Adoption(")&&prefix.includes("function validateFinite196Native39Adoption("),"prior validator retained without old output constructor");
  test(inv.entire_current_append.includes("const retained=validateFinite196Native39Adoption(retainedInput);"),"current helper retains complete prior validation");
  test(!/buildFinite196Native39Adoption\s*\(/.test(inv.entire_current_append),"no old output constructor call");
  eq(["header","prior208","metadata","generic","tail","constructor"].map(k=>inv.components[k].raw).join(""),inv.entire_current_append,"all exact code component bytes");
  for(const[k,w]of Object.entries(inv.components))eq(H.textPin(w.raw),w.pin,"whole component "+k);
  const g=JSON.parse(A.generic_inverse.raw);let f=g.entire_before;
  for(const e of g.edits){eq(f.split(e.before).length,2,"unique generic edit "+e.before);f=f.replace(e.before,e.after);}
  eq(f,g.entire_after,"generic gates forward");eq(f,inv.components.generic.raw,"literal generic source/type/axiom/partial block");
  for(const e of [...g.edits].reverse()){eq(f.split(e.after).length,2,"unique reverse "+e.after);f=f.replace(e.after,e.before);}
  eq(f,g.entire_before,"generic gates reverse");eq(g.edits.length,5,"only five authority constant/label substitutions");
  const md=inv.metadata_derivation;let metadata=md.before.replaceAll("Native39","Native40").replaceAll("NATIVE39","NATIVE40").replaceAll("native39","native40");
  for(const e of md.edits){eq(metadata.split(e.before).length,2,"unique metadata edit "+e.label);metadata=metadata.replace(e.before,e.after);}
  eq(metadata,inv.components.metadata.raw,"current metadata full forward");
  for(const e of [...md.edits].reverse()){eq(metadata.split(e.after).length,2,"unique metadata reverse "+e.label);metadata=metadata.replace(e.after,e.before);}
  eq(metadata,md.before.replaceAll("Native39","Native40").replaceAll("NATIVE39","NATIVE40").replaceAll("native39","native40"),"current metadata full reverse");
  eq(map.source,A.source.pin,"input map current source");eq(map.bindings,A.bindings.pin,"input map bindings");eq(map.documents,B.document_pins,"input map complete current roles");
  const oldMap=JSON.parse(D.historical_native39_input_map.raw);
  eq(map.retained_native39,{schema:oldMap.input_schema,documents:oldMap.documents,retained_native38:oldMap.retained_native38},"whole exact retained input-map hydration");
  const prior208=v.prior_providers,ledger=v.prior_consumption,oldAd=v.prior_adoption,rat=v.prior_ratification,obs=v.observation,plan=v.plan;
  eq([prior208.providers.length,prior208.counts.providers,prior208.counts.total_object_bytes],[208,208,119365528],"actual208 whole dimensions");
  eq(prior208.providers.slice(0,205),JSON.parse(A.prior205.raw).providers,"entire first205 literal");
  eq(prior208.providers.slice(0,203),JSON.parse(A.prior203.raw).providers,"entire original203 literal");
  test(new Set(prior208.providers.map(r=>r.module)).size===208,"208 distinct retained modules");
  eq(prior208.providers.reduce((n,r)=>n+r.object.bytes,0),119365528,"all208 original binary bytes");
  for(const row of prior208.providers){test(pinOK(row.source)&&pinOK(row.object)&&row.object.bytes>0,"retained complete identity "+row.module);test(!plan.targets.some(t=>t.module===row.module||equal(t.source,row.source)),"fresh target disjoint from "+row.module);}
  eq([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1152,1152,1152],"complete current1152");
  eq([rat.actual_authority.providers,rat.actual_authority.current,rat.actual_authority.adoption],[D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin],"actual208 ratification output roles");
  const actual=v.prior_adopter_result;
  for(const[name,role]of [["providers","prior_providers"],["current","prior_consumption"],["adoption","prior_adoption"]]){eq(actual.documents[name].pin,D[role].pin,"prior result pin "+name);eq(actual.documents[name].raw,D[role].raw,"prior result full bytes "+name);}
  eq(v.prior_adopter_receipt.documents,rat.actual_authority,"prior receipt exact output roles");
  for(const k of B.preserved_history_keys)test(Object.prototype.hasOwnProperty.call(oldAd,k),"retained whole history field "+k);
  eq([obs.comparisons,obs.findings,obs.complete_batch,obs.all_current_members_read,obs.current_member_count],[929,[],true,true,72],"actual observer complete929/0");
  eq(obs.source_dispositions.map(s=>[s.index,s.status,s.consumed]),[[0,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[1,"SOURCE_REJECTED",true],[2,"SOURCE_REJECTED",true],[3,"SOURCE_REJECTED",true],[4,"EXPLICIT_UNINVOKED",false],[5,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[6,"SOURCE_AND_TYPE_PASS_CANDIDATE",true]],"all seven exact source states");
  const input=JSON.parse(D.observer_input.raw),native=Object.fromEntries(Object.entries(input.documents).map(([k,w])=>[k,JSON.parse(w.raw)]));
  const members=new Map(native.inventory.files.map(r=>[r.path,r.pin]));
  for(const s of obs.source_dispositions){
    const t=plan.targets[s.index];eq(s.source,t.source,"literal current source "+s.index);eq(s.consumed,members.has("source_"+s.index+"/SOURCE_CONSUMED.json"),"actual consumed marker "+s.index);test(!ledger.excluded_source_ids.includes(t.source.git_blob),"fresh source not prior consumed "+s.index);
  }
  for(const c of obs.admitted_candidates){
    const t=plan.targets[c.index];eq([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"complete candidate "+c.index);
    eq(members.get(c.object_member.path),c.object,"original source object "+c.index);eq(members.get(c.type_object_member.path),c.type_object_member.pin,"original type object "+c.index);
    test(c.object.bytes>0&&c.type_object_member.pin.bytes>0,"positive source/type objects "+c.index);
    eq(c.printed_axioms.map(r=>r.declaration),t.audits,"complete audit order "+c.index);
    test(c.printed_axioms.every(r=>r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"permitted actual axioms "+c.index);
  }
  const consumed=obs.source_dispositions.filter(r=>r.consumed),bytes=obs.admitted_candidates.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  eq(B.derived_dimensions,{providers:211,exclusions:1158,new_admissions:3,new_bytes:1238888},"actual-derived union dimensions");
  eq([bytes,ids.length,119365528+bytes],[1238888,1158,120604416],"candidate bytes and exact consumption union");
  test(!ids.includes(plan.targets[4].source.git_blob),"explicitly-uninvoked Minimal outside exclusions");
  const meta=checkNative40AdopterCurrentSelectors(D,B,H);
  for(const c of meta.checks)test(c.pass,"current selectors: "+c.name);
  eq(meta.findings,[],"all current selectors pass without builder");
  const original=v.physical_stage_readback,companion=v.companion_stage_readback;
  for(const[r,b,label]of [[original,B.actual_physical_checkpoint,"original"],[companion,B.actual_companion_checkpoint,"observer companion"]]){
    eq([r.schema,r.status,r.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"whole "+label+" readback");
    eq([r.commit,r.tree,r.parent,r.paths],[b.commit,b.tree,b.parent,b.paths],"exact "+label+" checkpoint");
    eq(r.checks.length,r.paths,"all "+label+" placements");test(r.checks.every(x=>x.matched===true),"all "+label+" identities matched");
  }
  const physical=new Map(original.checks.map(r=>[r.path,r.sha])),cp=new Map(companion.checks.map(r=>[r.path,r.sha]));
  for(const row of native.inventory.files)eq(physical.get(B.actual_member_prefix+row.path),row.pin.git_blob,"physical current original "+row.path);
  const roles={custody:input.documents.custody.pin,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin};
  eq(Object.keys(B.companion_role_paths).sort(),Object.keys(roles).sort(),"all physical companion roles");
  for(const[k,p]of Object.entries(roles))eq(cp.get(B.companion_role_paths[k]),p.git_blob,"physical observer companion "+k);
  const rawPrefix=B.actual_member_prefix,metadataPrefix=B.actual_metadata_prefix;
  const originalCompanions={
    [rawPrefix+"ORIGINAL_RUN.json"]:input.documents.run.pin,[rawPrefix+"ORIGINAL_JOBS.json"]:input.documents.jobs.pin,
    [rawPrefix+"RESULT.json"]:input.documents.result.pin,[rawPrefix+"INVENTORY.json"]:input.documents.inventory.pin,
    [rawPrefix+"RAW_TREE.json"]:D.raw_tree_metadata.pin,[rawPrefix+"ORIGINAL_LOG.txt"]:native.custody.original_log,
    [rawPrefix+"ORIGINAL_LOG_ENTRY.json"]:D.original_log_entry.pin,
    [metadataPrefix+"PUBLISHER_ENTRY.json"]:D.current_publication_entry.pin,[metadataPrefix+"PUBLISHER_RESULT.json"]:D.current_publication_result.pin,[metadataPrefix+"PUBLISHER_RECEIPT.json"]:D.current_publication_receipt.pin
  };
  eq([...physical.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),[...native.inventory.files.map(r=>rawPrefix+r.path),...Object.keys(originalCompanions).filter(path=>path.startsWith(rawPrefix))].sort(),"exact physical72 members plus seven original companions");
  for(const[path,p]of Object.entries(originalCompanions))eq(physical.get(path),p.git_blob,"original metadata placement "+path);
  const tree=v.raw_tree_metadata;
  eq([tree.sha,tree.truncated],[native.inventory.raw_tree,false],"complete original raw tree identity");
  eq(tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),native.inventory.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole raw tree inventory bijection");
  const ctor=inv.components.constructor.raw;
  for(const t of ["const providers=[...prior.providers,...admissions];","providers.slice(0,208)","binary_full_readback:{prior208:copy(prior.binary_full_readback),native40:D.member_readback.pin}","...copy(retainedHistories)","prior_native39_original_execution_authority","prior_native39_concurrent_held_qualification_union","native40_uninvoked:uninvoked","held_source_recompilation_authorized:false","first208_complete_rows_literal:true"])test(ctor.includes(t),"literal output preservation "+t);
  eq(B.execution_by_author,{adopter:0,observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0},"author no actual helper calls");
  return{schema:"P196_NATIVE40_ADOPTER_PREPARATION_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_PREPARATION_PENDING_ROOT_DISTINCT_REVIEW_AND_SOLE_ACTUAL_CALL",comparisons:checks.length,checks,findings,scope:"Whole-byte/static binding, retained source inverse, current metadata selectors and actual candidate accounting. No current or retained validator, observer, adopter output constructor, compiler or original endpoint is invoked.",execution:{adopter:0,retained_validator:0,observer:0,source:0,type:0,provider:0,original_endpoints:0,refs:0}};
}
