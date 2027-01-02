function inspectNative45AdopterMetadata(input,B,H){
 const audit=[],values={},D=input.documents;
 const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native45 metadata: "+label);},exact=(a,b,label)=>require(H.equal(a,b),label);
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const read=(w,label,pin)=>{require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" wrapper");exact(H.textPin(w.raw),w.pin,label+" bytes");if(pin)exact(w.pin,pin,label+" pin");return JSON.parse(w.raw);};
 exact(input.schema,"P196_FINITE196_NATIVE45_ADOPTION_BUILDER_INPUT_V1","input schema");
 exact(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"current document roles");
 for(const[k,p]of Object.entries(B.document_pins)){if(k==="current_publisher_source"){require(typeof D[k].raw==="string","whole publisher");exact([H.textPin(D[k].raw),D[k].pin],[p,p],"publisher identity");}else values[k]=read(D[k],k,p);}
 for(const[k,r]of Object.entries(B.records))exact(values[k],r,"whole immutable metadata "+k);
 const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption,priorAdoption=values.prior_adoption,ratification43=values.prior_ratification;
 const priorEntry=values.prior_adopter_entry,priorReceipt=values.prior_adopter_receipt,priorResult=values.prior_adopter_result,priorPeer=values.prior_adopter_peer,priorPostcheck=values.prior_adopter_postcheck;
 exact([prior.schema,prior.status],["P196_ACTUAL221_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE43_PARTITION_ADOPTED"],"actual221 schema");
 exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[221,221,127649712],"actual221 counts");
 exact([prior.adoption,prior.current1171],[D.prior_adoption.pin,D.prior_consumption.pin],"actual221 documents");
 exact([priorAdoption.schema,priorAdoption.status],["P196_FINITE196_NATIVE43_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE43_PARTITION"],"prior43 complete");
 exact([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1171,1171,1171],"unique current1171");
 exact([ratification43.schema,ratification43.status],["P196_ROOT_ACTUAL221_AUTHORITY_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL43_SEVEN_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL214"],"actual221 ratification");
 exact([ratification43.providers,ratification43.current,ratification43.adoption],[D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin],"ratified outputs");
 exact([ratification43.actual_adopter_result,ratification43.actual_adopter_receipt,ratification43.root_postcheck],[D.prior_adopter_result.pin,D.prior_adopter_receipt.pin,D.prior_adopter_postcheck.pin],"ratified actual43 chain");
 exact([ratification43.first214_complete_rows_literal,ratification43.recompilation_of_admitted_sources_authorized],[true,false],"literal214 no replay");
 exact(ratification43.global_status,{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"},"no global promotion");
 exact([priorEntry.schema,priorEntry.status],["P196_ROOT_NATIVE43_ADOPTER_ENTRY_V1","ROOT_AUTHORIZED_EXACT_DATA_ADOPTER_ONCE_NOT_YET_ENTERED"],"prior actual43 entry");
 exact([priorEntry.source,priorEntry.bindings,priorEntry.input_map,priorEntry.peer,priorEntry.entry],[B.historical_native43_source,B.historical_native43_bindings,D.historical_native43_input_map.pin,D.prior_adopter_peer.pin,"buildFinite196Native43Adoption(input)"],"prior reviewed entry");
 exact(priorEntry.automatic_retry,false,"prior entry no automatic retry");
 exact([priorReceipt.schema,priorReceipt.status],["P196_ROOT_NATIVE43_ACTUAL_ADOPTER_RECEIPT_V1","CLOSED_ONE_ACTUAL_DATA_ADOPTER_SUCCESS"],"prior actual43 completion");
 exact([priorReceipt.source,priorReceipt.bindings,priorReceipt.input_map,priorReceipt.peer,priorReceipt.entry,priorReceipt.result],[B.historical_native43_source,B.historical_native43_bindings,D.historical_native43_input_map.pin,D.prior_adopter_peer.pin,D.prior_adopter_entry.pin,D.prior_adopter_result.pin],"prior complete receipt chain");
 exact(priorReceipt.documents,{adoption:D.prior_adoption.pin,current:D.prior_consumption.pin,providers:D.prior_providers.pin},"prior exact outputs");
 exact([priorReceipt.actual_invocations,priorReceipt.complete_results,priorReceipt.automatic_retry],[1,1,false],"prior actual invocation counters");
 exact(priorReceipt.execution,{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},"prior receipt data-only scope");
 exact([priorResult.schema,priorResult.status,priorResult.complete_batch],["P196_FINITE196_NATIVE43_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",true],"prior result completion");
 exact(priorResult.execution,priorReceipt.execution,"prior result data-only scope");
 exact([priorResult.counts,ratification43.counts],[priorReceipt.counts,priorReceipt.counts],"prior whole dimensions");
 for(const[n,k,v]of [["providers","prior_providers",prior],["current","prior_consumption",ledger],["adoption","prior_adoption",priorAdoption]]){exact(read(priorResult.documents[n],"prior actual "+n,D[k].pin),v,"prior whole output "+n);exact(priorResult.documents[n].raw,D[k].raw,"prior output serialization "+n);}
 exact([priorPeer.schema,priorPeer.status,priorPeer.source,priorPeer.bindings,priorPeer.input_map,priorPeer.findings],["P196_ROOT_NATIVE43_DISTINCT_ADOPTER_PEER_V1","CLOSED_EXACT_DATA_ADOPTER_REVIEW_PENDING_ROOT_ENTRY",B.historical_native43_source,B.historical_native43_bindings,D.historical_native43_input_map.pin,[]],"prior distinct subject");
 exact([priorPostcheck.schema,priorPostcheck.status,priorPostcheck.source,priorPostcheck.result,priorPostcheck.receipt,priorPostcheck.comparisons,priorPostcheck.findings],["P196_ROOT_NATIVE43_ADOPTER_POSTCHECK_V1","CLOSED_EXACT_ACTUAL_ADOPTION",B.historical_native43_source,D.prior_adopter_result.pin,D.prior_adopter_receipt.pin,19,[]],"prior actual postcheck");
 exact(priorPostcheck.documents,priorReceipt.documents,"prior postchecked output pins");
 require(priorPostcheck.checks.length===19&&priorPostcheck.checks.every(r=>r.passed===true),"all prior postchecks passed");
 exact(priorPostcheck.execution,{adopter_replay:0,observer_replay:0,source:0,type:0,native:0},"prior postcheck no replay");
 exact([priorReceipt.validation.current_comparisons,priorReceipt.validation.current_findings,priorReceipt.validation.retained_native42_complete_validation],[1872,[],true],"prior43 actual retained42 validation");
 exact([plan.baseline.actual221,plan.baseline.current1171,plan.baseline.native43_adoption,plan.baseline.native43_ratification],[D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"original43 authority");
 exact(plan.prior_actual_authority.native43_actual_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"plan actual221");
 exact(plan.prior_actual_authority.native43_ratification,ratification43,"whole actual221 ratification");
 exact(plan.prior_actual_authority.source_and_type_admissions,priorAdoption.source_and_type_admissions,"prior exact source/type rows");
 exact(plan.prior_actual_authority.native43_original_execution_authority,priorAdoption.original_execution_authority,"prior original214 runtime");
 exact([plan.expected_restore.providers.length,plan.expected_restore.object_bytes],[221,127649712],"original221 restore");
 exact(plan.counts,B.expected_counts,"fixed ten-source counts");
 exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy221 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual43 origin");
 exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"frozen provider table");
 exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"no observer rebase");
 const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback;
 require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"actual observer input");
 const refs={},native={};for(const n of ["run","jobs","result","inventory","activation","custody"]){native[n]=read(observedInput.documents[n],"original "+n);refs[n]=observedInput.documents[n].pin;}
 exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"six original roles");
 exact(obs.schema,"P196_FINITE196_NATIVE45_OBSERVATION_V1","observation schema");
 require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified observation status");
 exact(obs.findings,[],"actual observation findings");require(obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates");
 exact(obs.plan,B.plan,"actual exact plan");exact(obs.documents,refs,"all observed document pins");
 exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual observation origin");
 exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
 exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"terminal original run");
 require(native.jobs.jobs.length===1,"sole original job");exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"terminal original job");
 exact(native.activation,plan.original_activation,"whole published activation");exact(refs.activation,plan.frozen.activation,"published activation bytes");
 const inv=native.inventory,custody=native.custody;
 exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE45_RESULT_V1",B.origin.run_id,B.origin.head],"result origin");exact(native.result.inventory,refs.inventory,"result inventory");
 exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE45_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"current original inventory");
 require(inv.files.length===inv.file_count,"complete inventory");exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer all members");
 exact(refs.custody,B.actual_evidence.custody,"raw custody identity");exact(custody,B.current_custody_record,"whole actual custody");
 exact([custody.schema,custody.status],["P196_ROOT_NATIVE45_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"truthful pre-observation custody");
 exact(custody.origin,B.origin,"complete original custody origin");for(const k of ["run","jobs","result","inventory"])exact(custody[k],refs[k],"direct custody "+k);
 exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"published activation equality");
 exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"saved activation exact member");require(!H.equal(custody.activation_saved,refs.activation),"distinct serializations retained");
 exact([custody.member_readback,custody.physical_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"whole current custody chain");
 exact(custody.physical_checkpoint,{commit:B.actual_physical_checkpoint.commit,tree:B.actual_physical_checkpoint.tree,parent:B.actual_physical_checkpoint.parent,prefix:plan.checkpoint_root+"/original"},"actual physical custody");
 exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,[]],"whole custody cardinality");
 exact([custody.source_compiler_invocations,custody.imported_type_compiler_invocations,custody.prior_provider_compiler_invocations,custody.admissions_claimed],[6,4,0,0],"actual native entries without admission");
 exact(custody.current_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin,providers_count:221,object_bytes:127649712,source_exclusions:1171},"custody exact prior221");
 exact(custody.retained_tree_only_custody,D.retained_tree_custody.pin,"prior tree-only custody retained");
 exact([rawReadback.schema,rawReadback.status],["P196_NATIVE45_WHOLE_MEMBER_READBACK_V1","PASS"],"whole82 actual-byte readback");
 exact([rawReadback.original_result,rawReadback.inventory],[refs.result,refs.inventory],"readback original records");
 exact([rawReadback.physical_checkpoint,rawReadback.physical_readback],[B.actual_physical_checkpoint.commit,D.physical_stage_readback.pin],"readback physical origin");
 exact([rawReadback.member_count,rawReadback.total_bytes,rawReadback.unique_whole_blobs,rawReadback.binary_members,rawReadback.failures,rawReadback.findings,rawReadback.original_endpoint_requests,rawReadback.compiler_invocations],[82,2023663,73,8,[],[],0,0],"whole82 counts and no endpoint/compiler replay");
 require(rawReadback.members.length===inv.file_count,"all readback rows");
 for(const row of rawReadback.members){const binary=row.path.endsWith(".olean");exact([row.whole_read,row.identity_match,row.encoding],[true,true,binary?"strict_base64":"strict_utf8"],"whole strict readback "+row.path);exact(row.pin,inv.files.find(r=>r.path===row.path)?.pin,"exact member readback "+row.path);}
 const binaryRows=rawReadback.members.filter(r=>r.path.endsWith(".olean"));exact([binaryRows.length,binaryRows.reduce((n,r)=>n+r.pin.bytes,0)],[8,1168736],"all eight binaries");
 const rb={...rawReadback,members:rawReadback.members.map(r=>({path:r.path,pin:r.pin,matched:r.whole_read===true&&r.identity_match===true}))};
 exact(values.activation_saved,native.activation,"saved and published activation complete logical values");
 const physicalPaths=new Map(),companionPaths=new Map();
 for(const[record,bound,paths,label]of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
  exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
  exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint");
  require(record.checks.length===record.paths,"all "+label+" paths");
  for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
 }
 const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
 exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"original prefixes");
 for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"original physical member "+row.path);
 exact([...physicalPaths.keys()].filter(p=>p.startsWith(rawPrefix)).sort(),inv.files.map(r=>rawPrefix+r.path).sort(),"exact82 original subtree");
 const rawTree=values.raw_tree_metadata;exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"complete original tree");
 exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole tree equals inventory");
 const originalCompanions={
  [metadataPrefix+"ORIGINAL_RUN.json"]:refs.run,[metadataPrefix+"ORIGINAL_JOBS.json"]:refs.jobs,
  [metadataPrefix+"ORIGINAL_RESULT.json"]:refs.result,[metadataPrefix+"ORIGINAL_INVENTORY.json"]:refs.inventory,
  [metadataPrefix+"ORIGINAL_LOG.txt"]:custody.original_log,[metadataPrefix+"ORIGINAL_LOG_ENTRY.json"]:D.original_log_entry.pin,
  [metadataPrefix+"ORIGINAL_RAW_TREE.json"]:D.raw_tree_metadata.pin,
  [metadataPrefix+"ORIGINAL_CUSTODY.json"]:D.retained_tree_custody.pin
 };
 for(const[path,pin]of Object.entries(originalCompanions)){require(pinOK(pin),"complete original companion pin");exact(physicalPaths.get(path),pin.git_blob,"physical original metadata "+path);}
 const companionRoles={custody:refs.custody,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin};
 exact(Object.keys(B.companion_role_paths).sort(),Object.keys(companionRoles).sort(),"all current observer companion roles");
 for(const[role,pin]of Object.entries(companionRoles)){const path=B.companion_role_paths[role];require(path.startsWith(metadataPrefix+"observer-bound/"),"same bound observer namespace");exact(companionPaths.get(path),pin.git_blob,"complete physical companion "+role);}
 require(B.actual_companion_checkpoint.commit!==B.actual_physical_checkpoint.commit,"original and observer companion checkpoints retained separately");
 const logEntry=values.original_log_entry;
 exact([logEntry.schema,logEntry.run,logEntry.job,logEntry.head,logEntry.original_requests_authorized,logEntry.publisher_result],["P196_ROOT_NATIVE45_ORIGINAL_LOG_ENTRY_V1",B.origin.run_id,B.origin.job_id,B.origin.head,1,D.current_publication_result.pin],"actual sole original log entry");
 exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log pin and single request");
 const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
 exact([observerReceipt.schema,observerReceipt.status,observerReceipt.findings],["P196_ROOT_NATIVE45_OBSERVER_RECEIPT_V1","VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",[]],"compact actual observer receipt");
 exact([observerReceipt.entry,observerReceipt.observation,observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],[D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin,B.observer_peer],"actual observer exact full chain");
 exact([observerReceipt.custody,observerReceipt.member_readback,observerReceipt.run,observerReceipt.job],[refs.custody,D.member_readback.pin,B.origin.run_id,B.origin.job_id],"actual observer custody and origin");
 exact([observerReceipt.actual_observer_entries,observerReceipt.source_compiler_invocations,observerReceipt.original_endpoint_requests,observerReceipt.adopter_entries],[1,0,0,0],"one current observer without replay");
 exact([observerReceipt.comparisons,observerReceipt.admission_candidates,observerReceipt.full_types,observerReceipt.current_members],[obs.comparisons,obs.admitted_source_count,obs.admitted_full_types,obs.current_member_count],"actual receipt result dimensions");
 exact(observerEntry.schema,"P196_ROOT_NATIVE45_OBSERVER_ENTRY_V1","sole actual observer entry");
 exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.custody,observerEntry.member_readback],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,refs.custody,D.member_readback.pin],"entry exact subject/custody");
 exact([observerEntry.physical_checkpoint,observerEntry.run,observerEntry.authorized_entries,observerEntry.original_endpoint_requests],[B.actual_physical_checkpoint.commit,B.origin.run_id,1,0],"entry actual original bytes and sole authorization");
 exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_NATIVE45_BOUND_OBSERVER_ROOT_PREENTRY_PEER_V1","CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE",[]],"actual distinct bound peer");
 exact([observerPeer.source,observerPeer.plan,observerPeer.input],[B.observer,B.plan,D.observer_input.pin],"peer exact direct subject");
 exact([observerPeer.comparisons,observerPeer.observer_entries,observerPeer.compiler_entries,observerPeer.original_endpoint_requests],[55,0,0,0],"whole source/plan inverse peer");
 require(observerPeer.checks.length===55&&observerPeer.checks.every(r=>r.pass===true),"all independent pre-entry checks");
 exact([obs.comparisons,obs.complete_batch,obs.all_current_members_read,obs.current_member_count,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[1060,true,true,82,4,10,10],"complete actual observation dimensions");
 const oi=values.observer_interface;
 exact([oi.source,oi.plan,oi.input,oi.entry],[B.observer,B.plan,D.observer_input.pin,"observeFinite196Native45(planRaw,input,readMember)"],"complete bound observer interface");
 exact([oi.root_actual_observation.peer,oi.root_actual_observation.entry,oi.root_actual_observation.result,oi.root_actual_observation.receipt,oi.root_actual_observation.invocations],[B.observer_peer,D.observer_entry.pin,D.observation.pin,D.observer_receipt.pin,1],"interface exact Root actual observation");
 exact([oi.direct_custody,oi.whole_member_readback],[refs.custody,D.member_readback.pin],"interface complete byte custody");
 exact([plan.current_publication_history,plan.complete_validation_preflight,plan.activation_consumer_preflight],[B.current_native45_publication_history,B.actual_complete_validation_preflight,B.actual_activation_consumer],"whole current publication and two distinct validation histories");
 exact([plan.syntax_only_preflight.required,plan.syntax_only_preflight.enforced_by_current_workflow,plan.syntax_only_preflight.complete_controller_AST_parse_before_module_entry,plan.syntax_only_preflight.complete_controller_compile_without_module_execution_before_module_entry],[true,plan.frozen.workflow,true,true],"retained required bootstrap syntax contract");
 exact([B.actual_syntax_preflight.current_native_execution_not_yet_observed,B.actual_syntax_preflight.original_job,B.actual_syntax_preflight.original_result],[false,refs.jobs,refs.result],"actual original evidence joined additively to syntax contract");
 const publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
 exact([B.current_native45_publication_history.entry,B.current_native45_publication_history.result,B.current_native45_publication_history.publisher,B.current_native45_publication_history.separate_publisher_receipt],[D.current_publication_entry.pin,D.current_publication_result.pin,B.control_publisher,null],"publisher whole records no invented receipt");
 exact([publicationEntry.schema,publicationEntry.status],["P196_ROOT_NATIVE45_PUBLISHER_ENTRY_V1","ROOT_AUTHORIZED_EXECUTION_ONLY_SUCCESSOR_ONCE"],"exact current publisher entry");
 for(const[k,p]of Object.entries({publisher:B.control_publisher,controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,release:plan.frozen.release}))exact(publicationEntry[k],p,"actual publisher entry "+k);
 exact([publicationEntry.actual_activation_consumer,publicationEntry.retained_actual_predicate_gate,publicationEntry.closed_zero_entry44,publicationEntry.maximum_publisher_invocations,publicationEntry.mathematical_source_count,publicationEntry.public_type_count,publicationEntry.prior_provider_compiler_invocations_authorized,publicationEntry.automatic_retry],[D.current_activation_consumer_receipt.pin,D.current_validation_receipt.pin,D.zero_entry44.pin,1,10,33,0,false],"reviewed execution-only publication and separate actual gates");
 const stageReadback=values.current_stage_readback;
 exact([stageReadback.schema,stageReadback.status,stageReadback.commit,stageReadback.tree,stageReadback.parent,stageReadback.paths,stageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.prepared_publication_checkpoint.commit,B.prepared_publication_checkpoint.tree,B.prepared_publication_checkpoint.parent,B.prepared_publication_checkpoint.paths,0],"all prepared publication paths");
 require(stageReadback.checks.length===stageReadback.paths&&stageReadback.checks.every(r=>r.matched===true),"prepared files fully read back");
 exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.checks,publicationSuccess.ref.success],[B.origin.stage,B.origin.head,refs.activation,6,true],"actual publisher exact parent and head");
 exact(B.prepared_publication_checkpoint.commit,B.origin.stage,"actual publisher parent is exact CP819 stage");
 exact([B.current_native45_publication_history.stage,B.current_native45_publication_history.stage_readback,B.current_native45_publication_history.head,B.current_native45_publication_history.activation],[B.origin.stage,D.current_stage_readback.pin,B.origin.head,refs.activation],"truthful stage lineage");
 exact([B.current_native45_publication_history.publisher_invocations,B.current_native45_publication_history.native_activations,B.current_native45_publication_history.automatic_retry],[1,1,false],"one current native publication");
 const controlPeer=values.current_control_peer,release=values.current_release;
 exact([controlPeer.schema,controlPeer.status,controlPeer.findings,controlPeer.comparisons],["P196_ROOT_NATIVE45_EXECUTION_ONLY_CONTROL_REVIEW_V1","CLOSED_COMPACT_FINITE196_NATIVE45_CONTROL",[],55],"current control review and exact consumer token");
 exact(controlPeer.subject,{controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,publisher:B.control_publisher},"complete control subject");
 exact([controlPeer.retained_actual_predicate_gate,controlPeer.retained_zero_entry,controlPeer.manifest_and_selected_mathematics_unchanged,controlPeer.whole_validate_inputs_unchanged],[D.current_validation_receipt.pin,D.zero_entry44.pin,true,true],"actual44 gate transferred by complete identity");
 exact([release.schema,release.status],["P196_ROOT_NATIVE45_FROZEN44_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"current flat release");
 for(const k of ["controller","manifest","workflow"])exact(release[k],plan.frozen[k],"release "+k);
 exact([release.peer,release.retained_data_gate,release.zero_entry44,release.frozen_mathematical_manifest,release.counts,release.automatic_retry,release.old44_closed],[plan.frozen.control_peer,D.current_validation_receipt.pin,D.zero_entry44.pin,plan.frozen.manifest,B.expected_counts,false,true],"release exact frozen scope and retained history");
 const manifest=values.current_manifest;
 exact(D.current_manifest.pin,plan.frozen.manifest,"frozen manifest bytes");
 exact([manifest.baseline,manifest.counts,manifest.build_order],[plan.baseline,plan.counts,plan.targets],"whole frozen authority and ordered targets");
 exact(manifest.public_type_audits_by_module,Object.fromEntries(plan.targets.map(t=>[t.module,t.public_type_audit])),"all complete frozen public type contracts");
 exact(plan.expected_inputs_verified,{manifest:D.current_manifest.pin,baseline:manifest.baseline,verified:plan.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:manifest.counts,excluded_source_count:1171,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0},"exact current INPUTS_VERIFIED contract");
 const gate=values.current_validation_result,gateReceipt=values.current_validation_receipt,preflight=B.actual_complete_validation_preflight,transfer=values.validation_identity,gateEnvelope=values.current_validation_envelope;
 exact([gate.schema,gate.status,gate.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",[]],"complete retained real44 data gate");
 exact([gateReceipt.schema,gateReceipt.status],["P196_ROOT_NATIVE44_COMPLETE_DATA_VALIDATION_RECEIPT_V1","ACTUAL_COMPLETE_DATA_VALIDATION_PASS"],"actual44 data gate receipt");
 exact([preflight.result,preflight.receipt,preflight.validation_identity,gateReceipt.result,gateReceipt.envelope],[D.current_validation_result.pin,D.current_validation_receipt.pin,D.validation_identity.pin,D.current_validation_result.pin,D.current_validation_envelope.pin],"full actual44 gate result chain");
 exact([gateEnvelope.result,gateEnvelope.exit_code,gateEnvelope.checker,gateEnvelope.input],[D.current_validation_result.pin,0,gateReceipt.checker,gateReceipt.input],"actual data gate envelope");
 exact([gate.input,gateReceipt.controller,gateReceipt.manifest],[gateReceipt.input,preflight.exact_validated_controller,plan.frozen.manifest],"exact executed44 proof inputs");
 exact([gate.documents_whole_read,gate.document_bytes,gate.cases.length],[570,80300969,1],"all actual44 gate input documents");
 const currentCase=gate.cases[0];
 exact([currentCase.name,currentCase.controller,currentCase.manifest,currentCase.actual_outcome,currentCase.matches_expected,currentCase.exception],["fresh_native44_full_validation",preflight.exact_validated_controller,plan.frozen.manifest,"RETURNED",true,null],"actual complete44 predicate evaluation");
 exact([currentCase.require_evaluations,currentCase.validate_inputs_distinct_require_sites,currentCase.validate_inputs_unvisited_require_sites,currentCase.require_failures,currentCase.api_adapter_attempts],[6998,2326,[],[],[]],"all exact44 predicates reached without failure");
 exact(currentCase.inputs_verified,plan.expected_inputs_verified,"real Python proof input result exact");
 exact([Object.keys(currentCase.selected_exact_functions).length,gate.exact_prior_validation_index_guard.positive_controls,gate.exact_prior_validation_index_guard.negative_controls,gate.exact_prior_validation_index_guard.findings],[10,4,12,[]],"ten exact functions and sixteen AST controls");
 require(gate.exact_prior_validation_index_guard.checks.every(r=>r.matched===true),"all bounded AST controls");
 exact([gateReceipt.whole_documents,gateReceipt.whole_document_bytes,gateReceipt.require_evaluations,gateReceipt.require_sites,gateReceipt.unvisited_require_sites,gateReceipt.failed_require_evaluations,gateReceipt.cache_misses],[570,80300969,6998,2326,0,0,0],"actual complete receipt coverage");
 exact([gateReceipt.original_log_requests,gateReceipt.source_compiler_invocations,gateReceipt.type_compiler_invocations,gateReceipt.native_controller_invocations,gateReceipt.automatic_retry,gateReceipt.closed,gateReceipt.findings],[1,0,0,0,false,true,[]],"closed once-only data gate");
 require(gateReceipt.checks.length>0&&gateReceipt.checks.every(r=>r.ok===true),"all Root original data gate postchecks");
 exact(gate.execution,{data_only_checker_invocations:1,extracted_validate_inputs_invocations:1,whole_controller_module_execution:0,controller_main_invocations:0,runtime_installs:0,provider_restores:0,source_compiler_invocations:0,imported_type_compiler_invocations:0,original_endpoint_requests:0,observer_invocations:0,adopter_invocations:0,publisher_invocations:0},"actual44 data-only execution");
 exact([transfer.schema,transfer.prior_controller,transfer.current_controller,transfer.manifest,transfer.retained_actual_result,transfer.retained_actual_receipt,transfer.root_control_peer,transfer.closed_zero_entry44],["P196_NATIVE45_RETAINED_NATIVE44_VALIDATION_IDENTITY_V1",preflight.exact_validated_controller,plan.frozen.controller,plan.frozen.manifest,D.current_validation_result.pin,D.current_validation_receipt.pin,D.current_control_peer.pin,D.zero_entry44.pin],"exact complete retained validation identity");
 exact(transfer.identical_functions,["require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","validate_inputs"],"complete unchanged proof helper set");
 exact(transfer.actual_coverage,{evaluations:6998,sites:2326,failed:0,unvisited:0,cache_misses:0},"literal validation transferred with actual coverage");
 exact([transfer.repeated_historical_validation_invocations,transfer.source_type_runtime_invocations,preflight.duplicate_predicate_evaluations,preflight.not_the_current_native_origin],[0,0,0,true],"no invented repeated predicate/native evaluation");
 const consumer=values.current_activation_consumer_result,consumerReceipt=values.current_activation_consumer_receipt,consumerPlan=plan.activation_consumer_preflight;
 exact([consumer.schema,consumer.status,consumer.findings,consumer.comparisons],["P196_NATIVE45_ACTIVATION_CONSUMER_RESULT_V1","PASS_EXACT_ACTIVATION_CONSUMER",[],232],"actual exact activation consumer");
 exact([consumer.controller,consumer.manifest,consumer.peer,consumer.release,consumer.retained_validation,consumer.retained_data_gate],[plan.frozen.controller,plan.frozen.manifest,D.current_control_peer.pin,D.current_release.pin,transfer.raw_validation,D.current_validation_receipt.pin],"actual consumer exact current control and retained proof bytes");
 exact([consumerReceipt.schema,consumerReceipt.status,consumerReceipt.result,consumerReceipt.current_control_peer,consumerReceipt.current_release,consumerReceipt.comparisons,consumerReceipt.cases,consumerReceipt.negative_controls],["P196_ROOT_NATIVE45_ACTIVATION_CONSUMER_RECEIPT_V1","ACTUAL_EXACT_ACTIVATION_CONSUMER_PASS",D.current_activation_consumer_result.pin,D.current_control_peer.pin,D.current_release.pin,232,8,6],"actual bounded consumer receipt");
 exact([consumerReceipt.checker,consumerReceipt.input,consumerReceipt.interface],[consumerPlan.checker,consumerPlan.input,consumerPlan.interface],"actual bounded checker contract");
 exact([consumerPlan.result,consumerPlan.receipt,consumerPlan.actual_receipt_record],[D.current_activation_consumer_result.pin,D.current_activation_consumer_receipt.pin,consumerReceipt],"whole actual activation consumer in plan");
 exact([consumerReceipt.source_invocations,consumerReceipt.type_invocations,consumerReceipt.native_invocations,consumerReceipt.original_log_requests,consumerReceipt.closed,consumerReceipt.findings],[0,0,0,1,true,[]],"consumer zero native scope and sole original log");
 require(consumerReceipt.checks.length>0&&consumerReceipt.checks.every(r=>r.ok===true),"all actual consumer Root checks");
 require(consumer.checks.length===232&&consumer.checks.every(r=>r.pass===true),"all actual consumer predicates");
 exact(consumer.execution,{adopter:0,controller_main:0,controller_module:0,git_ref_changes:0,network_requests:0,observer:0,offline_guard_cases:8,restore:0,runtime:0,source:0,type:0,validate_inputs:0},"actual consumer isolated execution");
 exact([consumer.document_count,consumer.cases.length,Object.keys(consumer.selected_functions).sort()],[15,8,["activation_guard","blobsha","check","identity","require","sha"]],"bounded whole consumer documents and functions");
 exact(consumer.cases.map(r=>[r.name,r.success,r.context_is_actual_native_origin,r.native_invocations,r.network_requests]),[
 ["original44_status_failure",false,true,0,0],["current45_exact_reviewed_bindings",true,false,0,0],
 ["negative_old_peer_status",false,false,0,0],["negative_wrong_peer_controller",false,false,0,0],
 ["negative_peer_findings",false,false,0,0],["negative_wrong_release_status",false,false,0,0],
 ["negative_wrong_release_manifest",false,false,0,0],["negative_wrong_activation_manifest",false,false,0,0]
 ],"prior failure plus exact positive and six negative consumer cases");
 exact([consumer.cases[0].exception,consumer.cases[1].exception],[{message:"Independent executable control peer",type:"RuntimeError"},null],"original44 failure reproduced and exact45 fixture accepted");
 const zero44=values.zero_entry44;
 exact([zero44.schema,zero44.status,zero44.manifest,zero44.data_gate_pass_retained,zero44.replay],["P196_ROOT_NATIVE44_ZERO_ENTRY_RECEIPT_V1","CLOSED_ACTIVATION_METADATA_FAILURE_ALL_TEN_SOURCES_UNENTERED",plan.frozen.manifest,D.current_validation_receipt.pin,false],"closed actual44 zero-entry");
 exact(zero44.actual,{controller_invocations:1,controller_syntax_parse_and_compile_pass:true,complete_validation_calls_in_native:0,source_compiler_invocations:0,imported_type_compiler_invocations:0,provider_restores:0,runtime_installs:0,consumed_markers:0},"no invented44 source or data adoption");
 exact(zero44.authority_unchanged,{...B.original_authority,providers_count:221,object_bytes:127649712,source_exclusions:1171},"zero44 current221 authority retained");
 exact(zero44.unentered_sources,plan.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source})),"all ten untouched44 subjects equal current45 selection");
 exact([plan.historical_native44_zero_entry_history.receipt,plan.historical_native44_zero_entry_history.record],[D.zero_entry44.pin,zero44],"whole zero44 history retained in current plan");
 exact(plan.historical_native44_zero_entry_history,B.native44_zero_entry_history,"whole zero44 binding");
 exact(plan.transport_preflight,B.current_transport_history,"closed42 transport retained separately");
 exact(plan.native41_zero_entry_history,B.native41_zero_entry_history,"closed41 no-source history literal");
 exact([plan.transport_preflight.actual_current_transport_calls,plan.transport_preflight.current_controller],[null,plan.frozen.controller],"no invented current transport counter");
 exact(plan.transport_preflight.retained_closed_native42,priorAdoption.native42_transport_history,"complete prior42 transport evidence");
 exact(plan.native41_zero_entry_history,priorAdoption.prior_native41_zero_entry_history,"prior zero41 unchanged");
 return{audit,values,D,plan,prior,ledger,priorAdoption,ratification43,obs,native,refs,rb};
}

