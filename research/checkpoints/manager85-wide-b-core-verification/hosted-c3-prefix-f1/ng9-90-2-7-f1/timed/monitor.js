async function runHostedNg9Remaining2TimedAttempt1(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/ng9-90-2-7-f1/";
 const G1="p196-c3-nongrowing-bit-classification-native-9-24-r231",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2",MG="p196-manager85-current-ownership-verification-receipt-audit";
 const session=load("manager_successor_join").session;
 const bootstrapIntegrity=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const integritySource=load("manager257_ng9_remaining2_timed_integrity_library_source");
 require(typeof integritySource==="string"&&bootstrapIntegrity.utf8(integritySource).length===4937
   &&bootstrapIntegrity.sha256(integritySource)==="0246524a0fc5de89bfe10ce5e8da2205b2f127d8d34869829a52a9324c37d6c5","Exact reviewed compact integrity helper source required");
 const integrityAPI=Function(integritySource+";return {hashLibrary,readinessStringIntegrityCache};")();
 const H=integrityAPI.hashLibrary();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding,prefix83ReadinessIdentity:readinessIdentity}=Function(load("manager257_ng9_remaining2_timed_readiness_validator_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding,prefix83ReadinessIdentity};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager257_ng9_remaining2_timed_attempt1_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 let validationIntegrity=null;
 try {


 const candidate=load("manager257_ng9_remaining2_timed_candidate"),attempt=1,commit=candidate?.commit_sha;
 const manifest=load("manager257_ng9_remaining2_timed_manifest");
 const allocatedSource={event:9116,replyTo:9114,event_bytes:2560,event_sha256:"c568a6617a56bfa8ba237f62894fa700721bced277560b0f13f33c01968c26c9",event_value_sha256:"d6184c67d807f9ba61bb65f516a37a471bc3d1462ac8ab454740dd7aeb524756",
   allocation_bytes:386206,allocation_sha256:"112fce03ad0020bb5dd77c49b02fcae64c2f45305046d33870991c3b8403b269"};
 const successor=manifest?.current_execution_successor,historical8537=manifest?.historical_8537_authority;
 require(successor?.schema==="manager257-ng9-remaining2-current-source-assignment-v1"
   &&canon(successor)===canon({"allocation_event":9116,"allocation_record":{"bytes":386206,"git_blob":"2bd0ef907b915013893adbe6007fe9f57414593a","path":"evidence/ng9_remaining2/allocation9116/source_owner_allocation.json","sha256":"112fce03ad0020bb5dd77c49b02fcae64c2f45305046d33870991c3b8403b269"},"checked_acceptance_event":9112,"current_claim":null,"event_record":{"bytes":2560,"git_blob":"acab9f11e419de6c23f717d6b0a36a1afab7e793","path":"evidence/ng9_remaining2/allocation9116/actual_source_event.json","sha256":"c568a6617a56bfa8ba237f62894fa700721bced277560b0f13f33c01968c26c9"},"executor_agent_number":257,"native_execution_authorized":false,"native_fence":2,"native_task_id":"p196-c3-nongrowing-bit-classification-native-9-24-r231","schema":"manager257-ng9-remaining2-current-source-assignment-v1"})
   &&canon(manifest.source_allocation)===canon({"allocation_event":9116,"allocation_record":{"bytes":386206,"git_blob":"2bd0ef907b915013893adbe6007fe9f57414593a","path":"evidence/ng9_remaining2/allocation9116/source_owner_allocation.json","sha256":"112fce03ad0020bb5dd77c49b02fcae64c2f45305046d33870991c3b8403b269"},"event_record":{"bytes":2560,"git_blob":"acab9f11e419de6c23f717d6b0a36a1afab7e793","path":"evidence/ng9_remaining2/allocation9116/actual_source_event.json","sha256":"c568a6617a56bfa8ba237f62894fa700721bced277560b0f13f33c01968c26c9"},"native_execution_authorized":false,"schema":"manager257-ng9-remaining2-source-allocation-binding-v1","source_owner":82,"source_scope_sha256":"f7bf0f5978c4ad4294a9317b86f0f5a2a0e4630d5cc587b2a3c7486e9ac02738"})
   &&successor.allocation_event===allocatedSource.event&&successor.checked_acceptance_event===9112
   &&successor.native_execution_authorized===false&&successor.current_claim===null
   &&manifest.execution_authority?.native_allocation_event===allocatedSource.event
   &&manifest.native_allocation_receipt?.bytes===allocatedSource.allocation_bytes
   &&manifest.native_allocation_receipt.sha256===allocatedSource.allocation_sha256
   &&manifest.native_allocation_receipt.git_blob==="2bd0ef907b915013893adbe6007fe9f57414593a"
   &&canon(manifest.native_allocation_receipt)===canon(successor.allocation_record)
   &&manifest.native_allocation_event_record?.bytes===allocatedSource.event_bytes
   &&manifest.native_allocation_event_record.sha256===allocatedSource.event_sha256
   &&manifest.native_allocation_event_record.git_blob==="acab9f11e419de6c23f717d6b0a36a1afab7e793"
   &&canon(manifest.native_allocation_event_record)===canon(successor.event_record)
   &&manifest.current_native_claim_record===null
   &&manifest.current_native_claim_is_initial_source_provenance_only===false
   &&candidate?.source_allocation_event_sha256===allocatedSource.event_sha256
   &&candidate.source_allocation_reply_to===allocatedSource.replyTo,
   "Genuine current90 source allocation9116 and unbound fresh claim required before provider observation");
 require(historical8537&&hash(canon(historical8537))==="8453cd9049bff2cc977ea5b1aeb8e8d3147d78e2ede26e1cacdcece2fc748f19"
   &&historical8537.source_allocation.event===8537
   &&historical8537.source_allocation.complete_correction_record.sha256==="157c61b26b80d50d58403b20f39da900a2620b1502d99cf9b55c2e50e0e53c18",
   "All five original8537 authority fields remain exact historical evidence");
 require(canon(manifest.historical_8753_source_scope_record)===canon({"bytes":241507,"git_blob":"0610aa4b86e50ea95e154199840ad4cbd88368fa","path":"evidence/ng9_remaining3/history8753/input-manifest.json","sha256":"de1b9b13faaf3e19ddf1131d11fb94b55e2d81857f9a7eee74a07421610e782c"})
   &&[{"bytes":2398,"git_blob":"bbc0e87c83c277f30c0c9cdb8a7fffd894631a81","path":"evidence/ng9_remaining3/successor257/actual_initial_claims.json","sha256":"26fd09656a6d8d7aff4773c47faa69ee9c915799c871a612d174b9b55d3ed03b"},{"bytes":175859,"git_blob":"6834c6301957fa30a5cb3318f273b0831d55d9b5","path":"evidence/ng9_remaining3/successor257/actual_source_allocation.json","sha256":"89bc487a14be96f1b8def3e946220455b9af4877a6d50fa37bd2590bd5cc3fa8"},{"bytes":1922,"git_blob":"757bf77e69196b63843a91cd728b4358176737cf","path":"evidence/ng9_remaining3/successor257/actual_source_event.json","sha256":"b0cb2545aa33be5b32b80a87978dbd14613d200a12a7f5218e52407f4fce865b"}].every(record=>
     manifest.files.filter(row=>row.path===record.path&&canon(row)===canon(record)).length===1),
   "Original8753 source scope and bbc0 initial claim remain exact historical records, never a current claim");
 require(candidate?.transport_review_passed===true&&candidate.validator_independent_review_passed===true
   &&candidate.source_review_passed===true&&candidate.monitor_independent_review_passed===true
   &&candidate.native_task_id===G1&&candidate.native_fence===2,"Exact independently reviewed NG9 candidate required");
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=9116,
   "Concrete NG9 source and current hosted observation fields required");
 const K=constants(commit,manifest,H,canon);
 require(hash(canon(manifest))===K.INACTIVE_MANIFEST_SHA&&manifest.activation_enabled===false
   &&manifest.accepted_input_count===90&&manifest.execution_authority.native_task_id===G1
   &&manifest.execution_authority.native_fence===2&&manifest.execution_authority.native_owner_agent_number===257
   &&manifest.execution_authority.executor_agent_number===257&&manifest.execution_authority.native_allocation_event===K.NATIVE_ALLOCATION_EVENT
   &&candidate.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&K.NATIVE_ALLOCATION_EVENT===allocatedSource.event
   &&manifest.execution_authority.current_scope_event===null&&manifest.execution_authority.priority_order_event===null
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&manifest.native_scope_sha256===K.NATIVE_SCOPE_SHA&&candidate.native_scope_sha256===K.NATIVE_SCOPE_SHA,
   "Exact inactive source9116 allocation and separately unbound live events required");
 require(manifest.targets.length===2&&hash(canon(manifest.targets))===K.TARGETS_SHA
   &&manifest.new_module_count===2&&manifest.endpoint_count===7&&manifest.new_native_stage_count_max===6
   &&manifest.full_audit_argument_count===95&&manifest.same_witness_contract.explicit_argument_count===95
   &&manifest.same_witness_contract.public_type_or_audit_edits===0
   &&manifest.accepted_imports.length===90&&hash(canon(manifest.accepted_imports))===K.ACCEPTED90_ROWS_SHA
   &&hash(canon(manifest.accepted_imports.slice(0,89)))===K.ACCEPTED89_ROWS_SHA
   &&hash(canon(manifest.accepted_imports.slice(0,83)))===K.ACCEPTED83_ROWS_SHA
   &&canon(manifest.original89_manifest_record)===canon(K.ORIGINAL89_MANIFEST_RECORD)
   &&manifest.original89_manifest_record.sha256==="90cadbd9c3af98702e71b83bdbe7e14c6bde319eeda8c15861a7971221bef83b"
   &&manifest.accepted_zeroone.checked_acceptance_event===9112
   &&canon(manifest.accepted_imports[89])===canon(manifest.accepted_zeroone.row)
   &&manifest.accepted_zeroone.native_rebuilds===0&&manifest.accepted_zeroone.native_replays===0
   &&manifest.targets.every(t=>!manifest.accepted_imports.some(row=>row.module===t.module))
   &&manifest.old_dependency_builds===0&&manifest.old_dependency_replays===0
   &&manifest.historical_accepted_scopes.first_checked_event===8260
   &&manifest.historical_accepted_scopes.companion_checked_event===8353
   &&manifest.historical_accepted_scopes.first_and_companion_are_DAG_inputs===false
   &&candidate.queue_amendment_event===8401&&manifest.queue_amendment.event===8401
   &&manifest.queue_amendment.source_allocation_event===8378
   &&manifest.queue_amendment.supersedes_ordering_only_event===8365
   &&manifest.queue_amendment.native_execution_authorized===false
   &&candidate.source_review_sha256==="98c5d7fd9eeb844cd92643e422039d071f795797dad78dcec6c5e2d6226fce3c"
   &&manifest.source_reviews.historical_8860_source_reviews.existing_combined_review.sha256===candidate.source_review_sha256
   &&candidate.source_repair_review_sha256===K.REPAIR_REVIEW_SHA
   &&manifest.source_repair_binding.independent_source_review_record.sha256===candidate.source_repair_review_sha256
   &&manifest.source_repair_binding.independent_source_review_record.bytes===194714
   &&manifest.source_repair_binding.source_only_uncompiled===true
   &&manifest.source_repair_binding.public_types_and_full_audit_unchanged===true
   &&manifest.source_reviews.historical_8860_source_reviews.existing_source_dependency_report.sha256==="a9dd0f0153fb35838f8727d2225916acdfc50ee153997d0825081662c7685258"
   &&K.NATIVE_SCOPE_SHA==="f7bf0f5978c4ad4294a9317b86f0f5a2a0e4630d5cc587b2a3c7486e9ac02738",
   "Exact remaining2 seven full types/95 arguments, original89 and checked ZeroOne90th pair required");
 const completionCheckpointRaw=load("manager231_ng9_uniform_completion_checkpoint_body");
 require(typeof completionCheckpointRaw==="string"&&H.utf8(completionCheckpointRaw).length===65755
   &&hash(completionCheckpointRaw)==="8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463",
   "Complete immutable V21 Uniform-completion checkpoint bytes required");
 const completed=JSON.parse(completionCheckpointRaw)?.current_claims?.uniform_completed;
 const completion={schema:"manager231-ng9-restored-uniform-completion-evidence-v1",
   provenance:"RESTORED_IMMUTABLE_CHECKPOINT_NOT_A_SERVICE_RESPONSE",
   checkpoint:{git_blob:"ee79a8e6a2d7ce4b8314075f43f899ded9b6a5f8",bytes:65755,
     sha256:"8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463"},
   original_record_path:"current_claims.uniform_completed",original_task:completed};
 require(completed?.taskId==="p196-c4-uniform-v2-native-2-6-r85"&&completed.agentNumber===181&&completed.fence===3
   &&completed.status==="completed"&&completed.resultEventId===7661,"Actual accepted Uniform foundation missing");
 const prior=manifest.historical_accepted_scopes.uniform_foundation;
 require(prior.start_event.seq===7641&&prior.release_event.seq===7652&&prior.checked_acceptance_event.seq===7661
   &&prior.checked_acceptance_event.actor==="agent:181"&&prior.checked_acceptance_event.kind==="result"
   &&prior.checked_acceptance_event.payload.verification.status==="checked"
   &&prior.terminal_metadata_sha256==="3bfa6f065930a25ab9147f31a040efcbe807671ab5635f6b726ddee08107f547",
   "Exact accepted Uniform foundation retained separately from latest operational cleanup");
 require(manifest.operational_predecessor&&candidate.operational_predecessor_release_event===9037
   &&candidate.operational_predecessor_handoff_sha256==="0448f0519d398561c39d3c127dd518f7cd2fc6e911620e1340af6d436d0a63db"
   &&candidate.operational_predecessor_sha256==="0185b77b7368c2dbcf35ff32586ce8336cc83be58c4a4be3ad4fb352ff6f296a"
   &&candidate.predecessor_terminal_metadata_sha256==="1b924800d9e2caf32b315a480895b17ac4c4a0fe71597721faab879b659a8c51"
   &&candidate.checked_prefix_capsule_sha256==="ef130c517b41534d33c3e99557281bf5c0692662ebf4502305dbaaabffcbea61"
   &&candidate.checked_zeroone_record_sha256==="8674089140e9a8bc5520a2e5d182bff0e3e16f421ff56548ac26d84683c0ff7d"
   &&candidate.checked_zeroone_event_sha256==="dd0a141ebfb7ad7eb6cbfcf417b5566b0c7fe08fce5faece84f08dab981ebbb3",
   "Original9037 cleanup, historical8492 and genuine ZeroOne9112 remain separately bound");
 require(hash(load("manager257_ng9_remaining2_timed_readiness_validator_source"))===candidate.validator_sha256
   &&hash(load("manager257_ng9_remaining2_timed_monitor_source"))===candidate.monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.control_independent_review_sha256)
   &&candidate.bridge_sha256===K.BRIDGE_SHA&&candidate.workflow_sha256===K.WORKFLOW_SHA,
   "Exact independently reviewed validator, NG9 monitor, workflow and bridge required");
 const activation=load("manager257_ng9_remaining2_timed_activation_actual");
 require(activation?.status==="ACTUAL_NG9_SOURCE_CAS_AND_REF_READBACK"
   &&activation.commit_sha===commit&&activation.parent_sha===candidate.parent_sha
   &&activation.force===false&&activation.full_tree_verified===true&&activation.actual_ref_readback===true,
   "Root's actual reviewed source activation receipt required; monitor cannot dispatch or retry");
 require(!load("manager257_ng9_remaining2_timed_attempt1_monitor_started"),"NG9 monitor already started; inspect original state");
 function originalEvent(value){if(value?.structuredContent)value=value.structuredContent;if(value?.event)value=value.event;return value;}
 const predecessor=load("manager257_ng9_remaining2_timed_operational_predecessor");
 const terminal=originalEvent(load("manager257_ng9_remaining2_timed_terminal_observation_event"));
 const release=originalEvent(load("manager257_ng9_remaining2_timed_terminal_release_event"));
 const checkedPrefix=originalEvent(load("manager257_ng9_remaining2_timed_prefix_checked_event"));
 const checkedZeroOne=originalEvent(load("manager257_ng9_remaining2_timed_zeroone_checked_event"));
 const sourceAllocation=originalEvent(load("manager257_ng9_remaining2_timed_source_allocation_event"));
 const queueAmendment=originalEvent(load("manager257_ng9_remaining2_timed_queue_amendment_event"));
 require(predecessor?.schema==="manager257-ng9-remaining2-original519087-predecessor-v1"
   &&predecessor.attempt_id==="ng9r3_gh51908732385_a1_ef35f57c"
   &&predecessor.terminal_observation_semantics==="GENUINE_AFTER_COMPLETION_EVENT9012_NOT_PRESTART"
   &&predecessor.native_execution_authorized===false&&predecessor.spent_grant_event===9007
   &&predecessor.historical_prefix6_checked_event===8492&&predecessor.new_zeroone_checked_event===9112
   &&predecessor.queue_selector==="ROOT231_NG9_NEXT_AFTER_CHECKED_PREFIX_ONLY"
   &&hash(canon(predecessor))===candidate.operational_predecessor_sha256
   &&canon(predecessor)===canon(manifest.operational_predecessor)
   &&predecessor.terminal_record.bytes===2686
   &&predecessor.terminal_record.sha256===candidate.operational_predecessor_handoff_sha256
   &&predecessor.original_terminal_metadata_record.bytes===26739
   &&predecessor.original_terminal_metadata_record.sha256===candidate.predecessor_terminal_metadata_sha256
   &&canon(predecessor.zeroone_checked_record)===canon(manifest.accepted_zeroone.checked_acceptance_record)
   &&canon(predecessor.zeroone_checked_event_record)===canon(manifest.accepted_zeroone.checked_acceptance_event_record)
   &&predecessor.authorization_record.bytes===2613
   &&predecessor.authorization_record.sha256==="9c1702085123f726ecd6974b96e1a64336431d7238d03a91c6a1cef24f9d0926"
   &&predecessor.final_grant_record.bytes===35029
   &&predecessor.final_grant_record.sha256==="fd734a6e73563f3cafd9ffccd24d613b81af439a97f3a7f49ce3435ac26b19c4",
   "Exact original519087 predecessor and spent9007; accepted six and ZeroOne are reused without replay");
 require(terminal?.seq===9012&&terminal.actor==="agent:257"&&terminal.sender?.kind==="agent"&&terminal.sender.number===257
   &&terminal.kind==="message"&&terminal.replyTo===9007
   &&release?.seq===9037&&release.actor==="agent:257"&&release.sender?.kind==="agent"&&release.sender.number===257
   &&release.kind==="message"&&release.replyTo===9012
   &&canon(manifest.operational_predecessor.terminal_observation_event)===canon(terminal)
   &&canon(manifest.operational_predecessor.release_event)===canon(release)
   &&hash(canon(terminal))==="35a4889913b8e2c94ca5632a21e3457092728d839268160733f69a1d399a1c8c"
   &&hash(canon(release))==="693726b9b10ee7a33e7e7754961dbc5b574769fc81128003d8a9d0a25eebd2fc",
   "Parsed genuine9012/9037 values match original records; raw byte pins stay separately authenticated");
 require(checkedPrefix?.seq===8492&&checkedPrefix.actor==="agent:231"&&checkedPrefix.sender?.kind==="agent"&&checkedPrefix.sender.number===231
   &&checkedPrefix.kind==="result"&&checkedPrefix.replyTo===8476&&checkedPrefix.payload?.verification?.status==="checked"
   &&hash(canon(checkedPrefix))==="94c567e4da4ee760c6278367bf46e8b0948e3d1c280842b8a7954316abcd3af3"
   &&canon(checkedPrefix)===canon(K.ORIGINAL89_BASELINE_MANIFEST.operational_predecessor.checked_acceptance_event),
   "Actual8492 event identity is distinct from its complete ef130 checked-prefix capsule; no whole-task finish is inferred");
 require(checkedZeroOne?.seq===9112&&checkedZeroOne.actor==="agent:257"&&checkedZeroOne.sender?.kind==="agent"&&checkedZeroOne.sender.number===257
   &&checkedZeroOne.kind==="result"&&checkedZeroOne.replyTo===9101&&checkedZeroOne.payload?.verification?.status==="checked"
   &&hash(canon(checkedZeroOne))==="d8201b08873baa6bb0456c3e7a4bbbd10fca33a7d2d9cf8033d0226ba2e50a6b"
   &&checkedZeroOne.payload.refs.includes(manifest.accepted_zeroone.checked_acceptance_record.git_blob)
   &&checkedZeroOne.payload.text.includes(manifest.accepted_zeroone.checked_acceptance_record.sha256),
   "Genuine checked9112 names the complete original ZeroOne record; canonical event value is distinct from raw-byte custody");
 require(sourceAllocation?.seq===allocatedSource.event&&sourceAllocation.actor==="agent:82"&&sourceAllocation.sender?.kind==="agent"&&sourceAllocation.sender.number===82
   &&sourceAllocation.kind==="message"&&sourceAllocation.replyTo===allocatedSource.replyTo&&sourceAllocation.target==="agent:257"
   &&hash(canon(sourceAllocation))===allocatedSource.event_value_sha256
   &&canon(sourceAllocation)===canon(K.CURRENT_SUCCESSOR_EVENT)
   &&canon(sourceAllocation.payload.refs)===canon(["e87e2d0076304260be9f21de442344d0de944b76","5d902ac9ef0b6dca8ca412fe888fd05bb876bd94","2bd0ef907b915013893adbe6007fe9f57414593a","ebf4c7c86b13bd15c3af2933778b5813ca45e3a5","ede00d41be2e5fff06040430d799868b6f36532f"])
   &&queueAmendment?.seq===8401&&queueAmendment.actor==="agent:82"&&queueAmendment.sender?.kind==="agent"&&queueAmendment.sender.number===82
   &&queueAmendment.kind==="message"&&queueAmendment.replyTo===8391
   &&hash(canon(queueAmendment))===manifest.queue_amendment.event_record.sha256,
   "Genuine9116 source-only allocation and retained8401 ordering remain separate from fresh257 execution authority");
 require(commit!=="77fb999c70399302dfba7e6e141b5f604b41e838"
   &&commit!=="aa3ce3ec4e507def88199e2e35ecc72a5be54943"
   &&commit!=="41249a1fae5564afcddd39eff5edfa4f8bfce719"
   &&commit!=="b283c86713b807e8c26e4932812b83370c674723"
   &&commit!=="d788420ed388fb8ad6f9b93bf81dbb98f2d87749"
   &&commit!=="26e7e090e1a5bc7938c9a60781ee714005a3cf25"
   &&commit!=="e50e373fee99c4e52cede496a82cc388a91734cb"
   &&commit!=="14b9fab3f09af5e9e2123146ac68845891fe9a0b"
   &&commit!=="2e80bf2a4597b8dd656157c0f8449125726e4d5c"
   &&commit!=="ba04b5f980747c9bdc84fccbd29c13b2da70926e",
   "A fresh reviewed NG9 source commit is required; no prior prefix run may be reused");
 evidence("monitor_started",true);
 let run,job,rid=null;
 for(let n=0;n<100;n++){
  const observed=doc(evidence("run_discovery",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs?head_sha="+commit+"&event=push&per_page=100"})));
  require(Number.isSafeInteger(observed.total_count)&&Array.isArray(observed.workflow_runs)&&observed.total_count===observed.workflow_runs.length,"Complete unprojected run-discovery JSON required");
  require(observed.workflow_runs.every(x=>Number.isSafeInteger(x.id)&&Number.isSafeInteger(x.run_attempt)&&["head_sha","head_branch","path","event"].every(k=>typeof x[k]==="string")),"Actual full run identity fields are required; compact projections are not discovery evidence");
  require(Array.isArray(observed.workflow_runs),"Complete actual commit workflow run list required");
  const matches=observed.workflow_runs.filter(x=>x.head_sha===commit&&x.head_branch===branch
    &&x.path===".github/workflows/manager85-isolated-data-recovery.yml"&&x.event==="push");
  require(matches.length<=1,"Ambiguous new NG9 workflow runs");
  if(matches.length===1){run=matches[0];require(run.run_attempt===attempt,"Unexpected retried NG9 run");rid=run.id;break;}
  progress("WAITING_FRESH_NG9_PUSH_RUN",{commit});
  await sleep(2000);
 }
 require(Number.isSafeInteger(rid)&&rid!==51828435196&&rid!==51834006376&&rid!==51840935001&&rid!==51849948985&&rid!==51861381333&&rid!==51871606288&&rid!==51883759163&&rid!==51890305371&&rid!==51905004438&&rid!==51908732385&&rid!==51927606457&&rid!==51931096580,"A unique fresh NG9 source-push run is required; old native and DATA-reader runs are excluded");
 evidence("actual_run_id",rid);
 const expected={...candidate,run_id:rid,run_attempt:attempt,source_commit:commit};
 evidence("expected",expected);

 let preflightPassed=false;
 for(let n=0;n<180;n++){
  const current=doc(evidence("actual_run",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid})));
  require(current.head_sha===commit&&current.run_attempt===attempt,"Prefix83 run source or attempt changed");
  run=current;
  const jobs=doc(evidence("actual_jobs",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid+"/attempts/"+attempt+"/jobs"})));
  require(jobs.total_count===jobs.jobs.length&&jobs.jobs.length<=1,"Unexpected prefix83 jobs");
  job=jobs.jobs.find(x=>x.name===candidate.job_name);
  if(job){
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==160169291561&&job.id!==160173890904&&job.id!==160231396302&&job.id!==160237892539&&job.id!==160249140367&&job.id!==160271286436&&job.id!==160300169734&&job.id!==160336934876&&job.id!==160369893993&&job.id!==160409019184&&job.id!==160429930096&&job.id!==160476969325&&job.id!==160488810628&&job.id!==160549095035&&job.id!==160560072775,"Wrong fresh NG9 job identity");
   evidence("actual_job_id",job.id);
   const ps=job.steps?.find(x=>x.name===candidate.preflight_step_name);
   if(ps?.status==="completed"&&ps.conclusion==="success"){preflightPassed=true;break;}
   require(job.status!=="completed"&&!(ps?.status==="completed"),"Prefix83 ended before successful preflight");
  }else require(run.status!=="completed","Prefix83 run completed without its expected job");
  progress("WAITING_ACTUAL_PREFIX83_PREFLIGHT",{run_id:rid,job_id:job?.id,current_steps:job?.steps?.filter(x=>x.status==="in_progress").map(x=>({number:x.number,name:x.name}))});
  await sleep(2000);
 }
 require(preflightPassed,"Actual prefix83 preflight not completed in bounded wait");
 const gr=evidence("prefix83_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:G1,fence:2}));
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:7}));
 require(sc(gr).task.taskId===G1&&sc(gr).task.agentNumber===257&&sc(gr).task.fence===2&&sc(gr).task.status==="active","Prefix83 current claim mismatch");
 require(sc(rr).task.taskId===R88&&sc(rr).task.agentNumber===257&&sc(rr).task.fence===7&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 const mr=evidence("management_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:MG,fence:11}));
 require(sc(mr).task.taskId===MG&&sc(mr).task.agentNumber===257&&sc(mr).task.fence===11&&sc(mr).task.status==="active","Current management claim mismatch");
 store("manager257_ng9_remaining2_timed_native_claim_current",gr);store("manager257_ng9_remaining2_timed_parked_r88_claim_current",rr);store("manager257_ng9_remaining2_timed_management_claim_current",mr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const actualDataRun={repository:repo,branch,commit,run_id:String(rid),run_attempt:String(attempt)};
 const liveBinding=liveScopeBinding(manifest,K,actualDataRun),liveBindingBody=canon(liveBinding),liveBindingSHA=hash(liveBindingBody);
 evidence("actual_live_scope_binding",{binding:liveBinding,body:liveBindingBody,sha256:liveBindingSHA});
 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager257-hosted-ng9-remaining2-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"257: remaining NG9 two-module preflight passed; fresh current scope and priority",
  text:"Actual remaining NG9 run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery, original83 and original89 admission, and exact original ZeroOne byte restoration. Current90 contains the unchanged original89 plus the one pair checked9112. Root257 holds "+G1+" at fence2, management fence11 and parked R88 fence7. Under "+liveBinding.queue_selector+", select only the two remaining targets; overlapping new allocations=[]. Genuine source-owner allocation9116 binds exact e87/f7bf scope and the already-reviewed private ZeroZeroOne repair; full public types, explicit hne and all-zero distinctions are unchanged. Historical8492 preserves six modules/twelve endpoints/108 arguments, and checked9112 preserves ZeroOne1/5/59 separately. Latest original native attempt was observed9012 after completion and released9037; spent9007 is not reused. Only original recorded cleanup is asserted. Scope90 accepted inputs,2 new modules,7 full endpoints,95 audit arguments,max6 stages; no accepted pair is rebuilt, replayed or re-audited. Exact scope "+candidate.native_scope_sha256+". This genuine257 event establishes current_scope and priority_order for "+liveBinding.schema+". Exact live binding SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". It concerns only root257's owned queue; historical6851 remains UNKNOWN. It is not a native grant. Actual readiness,47 completed DATA guards, full preflight/cleanup evidence, independent executable review and a fresh final grant remain required.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:257"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===257
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>Math.max(candidate.native_allocation_event,9112)
   &&typeof scopeEvent.payload?.text==="string"&&scopeEvent.payload.text.includes(liveBindingSHA)
   &&scopeEvent.payload.text.includes(liveBinding.schema),"Genuine later scope/priority message does not bind this actual run");
 const sync2=evidence("post_decision_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:sc(sync1).cursor,limit:100}));
 require(!sc(sync2).hasMore&&sc(sync2).cursor>=sc(decision).event.seq,"Actual current decision not covered by service cursor");
 const time=evidence("coordination_clock",await tools.clock__curr_time({}));
 const observed=Date.parse(time.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 require(Number.isFinite(observed),"Actual clock unavailable");
 const observation={schema:"manager181-actual-hosted-prefix83-public-scope-observation-v1",actual_run:run,actual_job:job,prefix83_renewal:sc(gr),r88_renewal:sc(rr),management_renewal:sc(mr),uniform_completion:completion,operational_predecessor:manifest.operational_predecessor,live_scope_binding:liveBinding,live_scope_sha256:liveBindingSHA,fresh_sync:sc(sync1),decision:scopeEvent,post_decision_sync:sc(sync2),clock:time};
 const obsBody=canon(observation);evidence("scope_observation_body",obsBody);
 function taskClaim(raw){const t=sc(raw).task,task={};for(const k of ["taskId","agentNumber","fence","status","expiresAt","updatedAt"])task[k]=t[k];return {task,source_record_sha256:hash(canon(sc(raw)))};}
 const seed={schema:"manager181-hosted-prefix83-public-coordination-v1",actual_hosted_run:{repository:repo,run_id:String(rid),run_attempt:String(attempt),head_sha:commit,ref:"refs/heads/"+branch},task_claim:taskClaim(gr),same_owner_coordination:{scope:liveBinding.queue_selector,observed_at_unix_seconds:observed,inspected_through_cursor:sc(sync2).cursor,next_task_id:G1,overlapping_allocations:[],latest_coordination_event:scopeEvent,current_scope_event:scopeEvent,priority_order_event:scopeEvent,predecessor_release_event:candidate.operational_predecessor_release_event,predecessor_handoff_sha256:candidate.operational_predecessor_handoff_sha256,historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY",old_host_cleanup_claimed:false,exhaustive_global_roster_claimed:false,source_record_sha256:hash(obsBody)}};
 const seedBody=canon(seed);evidence("coordination_body",seedBody);
 const cp=evidence("coordination_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"coordination/"+rid+"-"+attempt+".json",message:"Record fresh actual prefix83 coordination "+rid+"/"+attempt,content:seedBody}));
 require(!!sc(cp).commit_sha,"Actual coordination commit missing");
 progress("FRESH_PREFIX83_COORDINATION_DELIVERED",{run_id:rid,job_id:job.id,event:sc(decision).event.seq,commit:sc(cp).commit_sha});

 const readyPath=base+"readiness/"+rid+"-"+attempt+".json";
 let rawReady=null;
 for(let n=0;n<60;n++){
  const fetch=evidence("latest_readiness_fetch",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:readyPath,ref:branch,encoding:"utf-8"}));
  if(!fetch.isError&&typeof fetch.structuredContent?.content==="string"&&fetch.structuredContent.content.length>0){rawReady=fetch.structuredContent.content;break;}
  if(!fetch.isError||!JSON.stringify(fetch).includes("404")){
   const fallback=evidence("readiness_raw_fallback",await tools.mcp__codex_apps__github_fetch({url:"https://raw.githubusercontent.com/"+repo+"/"+branch+"/"+readyPath}));
   if(!fallback.isError&&typeof fallback.structuredContent?.content==="string"&&fallback.structuredContent.content.length>0){rawReady=fallback.structuredContent.content;break;}
  }
  if(n%3===0){const jr=evidence("latest_actual_jobs",await tools.mcp__codex_apps__github_fetch_workflow_run_jobs({repo_full_name:repo,run_id:rid}));const j=sc(jr).jobs.find(x=>x.id===job.id);require(j&&j.status!=="completed","Job ended before actual readiness publication");}
  await sleep(1000);
 }
 require(rawReady,"No actual readiness obtained within bounded wait");
 evidence("actual_readiness_descriptor_body",rawReady);
 validationIntegrity=integrityAPI.readinessStringIntegrityCache(H);
 const restoredReadiness=await reassembleRemaining3ReadinessParts(rawReady,
  {repository:repo,branch,source_commit:commit,run_id:String(rid),run_attempt:String(attempt),path:readyPath},
  validationIntegrity,canon,async part=>{
   const response=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:part.git_blob});
   const value=sc(response);require(typeof value.content==="string","Complete immutable readiness part body required");
   return value.content;
  });
 evidence("actual_readiness_transport_reassembly",restoredReadiness.receipt);
 rawReady=restoredReadiness.raw;
 const ready=JSON.parse(rawReady);
 const t2=evidence("readiness_validation_clock",await tools.clock__curr_time({}));
 const now=Date.parse(t2.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 const checked=validate(rawReady,expected,seedBody,manifest,K,load("manager85_original_input_recovery_contract"),load("manager85_runtime_materialization_contract_parsed"),validationIntegrity,canon,now);
 const {data_values:validatedDataValues,successor_values:validatedStagingValues,...validationReceipt}=checked;
 evidence("root_readiness_validation",validationReceipt);
 evidence("readiness_payload_retention",{schema:"manager257-readiness-retention-receipt-v1",
   complete_original_bytes_validated:true,logical_readiness:restoredReadiness.receipt.logical_readiness,
   descriptor_sha256:restoredReadiness.receipt.descriptor_sha256,part_count:restoredReadiness.receipt.part_count,
   omitted_duplicate_result_fields:["data_values","successor_values"],
   data_record_paths:Object.keys(validatedDataValues).sort(),staging_record_paths:Object.keys(validatedStagingValues).sort(),
   full_validation_check_count:checked.check_count,
   integrity_library_sha256:"0246524a0fc5de89bfe10ce5e8da2205b2f127d8d34869829a52a9324c37d6c5"});
 require(checked.status==="PASS_ACTUAL_PREFIX83_READINESS_METADATA_NO_NEW_PROOF","Root readiness did not pass");

 require(hash(checked.independent_executable_review_body)===checked.independent_executable_review_sha256&&canon(checked.independent_executable_review)===checked.independent_executable_review_body,"Actual executable review body mismatch");
 const template={...ready.final_grant_binding_template,independent_review_sha256:checked.independent_executable_review_sha256};
 require(canon(template)===canon(checked.final_grant_binding)&&hash(canon(template))===checked.final_grant_binding_sha256,"Resolved grant binding changed more than its sole review slot");
 evidence("actual_executable_review_body",checked.independent_executable_review_body);
 evidence("actual_resolved_final_binding",checked.final_grant_binding);

 async function observeFreshGrantBoundary(phase,grantRecord=null,beforePost=null){
  const claims={};
  for(const [role,taskId,fence]of [["native",G1,2],["r88",R88,7],["management",MG,11]]){
   const renewed=evidence(phase+"_fresh_"+role+"_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId,fence}));
   claims[role]=sc(renewed);
  }
  const current=await Promise.allSettled([
   tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid}),
   tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid+"/attempts/"+attempt+"/jobs"})
  ]);
  require(current.every(x=>x.status==="fulfilled"),"Both fresh current provider observations are required");
  const observedRun=doc(evidence(phase+"_fresh_run",current[0].value));
  const observedJobs=doc(evidence(phase+"_fresh_jobs",current[1].value));
  const freshClock=evidence(phase+"_fresh_clock",await tools.clock__curr_time({}));
  const snapshot={run:observedRun,jobs:observedJobs,claims,clock:freshClock};
  const boundary=checkRemaining2FreshGrantBoundary(snapshot,ready,
   {run_id:rid,run_attempt:attempt,job_id:job.id,source_commit:commit,branch,validation_clock_unix_seconds:now,
    scope_event_seq:scopeEvent.seq,final_grant_binding_sha256:checked.final_grant_binding_sha256},
   phase,grantRecord,beforePost);
  const identityChecks=[];
  readinessIdentity(ready,expected,seedBody,manifest,K,validationIntegrity,canon,boundary.conservative_now_unix_seconds,
   (ok,name)=>{identityChecks.push({name,pass:!!ok});require(ok,"Fresh original readiness identity: "+name);});
  evidence(phase+"_fresh_grant_boundary",{...boundary,original_readiness_identity_checks:identityChecks});
  return boundary;
 }
 const beforeGrant=await observeFreshGrantBoundary("BEFORE_GRANT");

 const grantEvent=evidence("actual_final_grant_event",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager257-hosted-ng9-remaining2-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"257: exact remaining NG9 two-module final grant",
  text:"Root257 grants the exact reviewed remaining NG9 scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Genuine source allocation9116, retained ordering8401, actual current scope/priority event "+scopeEvent.seq+" and live binding "+liveBindingSHA+" are distinct. Latest original AFTER observation9012/release9037 and spent9007 remain historical. Accepted six under8492 and ZeroOne1/5/59 under9112 remain existing inputs. Scope90 original accepted pairs,2 remaining modules,7 full endpoints,95 audit arguments,max6 stages. Full public types, all-zero alternatives and explicit hne premises remain exact. The current source review remains source-only; the new executable review derives only from actual47 guard records and complete preflight/cleanup/readiness. No accepted input is rebuilt, replayed or re-audited. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits and native engine remain unchanged. The3000s outer bound,60s grace,10s forced reap,15s pipe bounds and20853 gate cap stay exact. Partial successful prefixes and all failure output must be preserved; no promise that all6 stages finish is made. Compile, official SAME-object replay and full intended-type/axiom audit remain required for each newly accepted module. Preserve original resource/terminal records. Only this fresh run/census/nonce/33-field binding is granted; no concurrent R88 allocation. R88 follows genuine NG9 cleanup. Historical6851 remains UNKNOWN. No new theorem acceptance or original196 resolution is claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 await observeFreshGrantBoundary("BEFORE_DELIVERY",sc(grantEvent).event,beforeGrant);
 evidence("readiness_integrity_cache",validationIntegrity.cacheReceipt());
 validationIntegrity.clearCache();
 const delivery={schema:"manager181-hosted-prefix83-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager257-ng9-remaining2-exact2-7-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
 const grantBody=canon(delivery);evidence("actual_grant_delivery_body",grantBody);
 const gp=evidence("grant_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"grants/"+rid+"-"+attempt+".json",message:"Deliver exact fresh prefix83 grant "+rid+"/"+attempt,content:grantBody}));
 require(!!sc(gp).commit_sha,"Actual prefix83 grant commit missing");
 progress("GRANT_DELIVERED",{run_id:rid,run_attempt:attempt,job_id:job.id,event:sc(grantEvent).event.seq,commit:sc(gp).commit_sha,root_checks:checked.check_count});
 const rb=evidence("actual_grant_literal_readback",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:base+"grants/"+rid+"-"+attempt+".json",ref:sc(gp).commit_sha,encoding:"utf-8"}));
 require(sc(rb).content===grantBody,"Actual complete prefix83 grant readback differs");evidence("actual_grant_literal_readback_verified",true);
 return {status:"FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING",run_id:rid,run_attempt:attempt,job_id:job.id,grant_event:sc(grantEvent).event.seq,readiness_sha256:checked.readiness_sha256,grant_sha256:hash(grantBody),new_accepted_endpoints:0};
 } catch(error) {
 if(validationIntegrity){evidence("readiness_integrity_cache_at_failure",validationIntegrity.cacheReceipt());validationIntegrity.clearCache();}
 const result={status:"NG9_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY",error_type:error?.name||"Error",message:String(error?.message||error).slice(0,1500),observed_at:new Date().toISOString(),new_accepted_endpoints:0};
 evidence("monitor_failure",result);notify(result);return result;
 }
}

async function reassembleRemaining3ReadinessParts(descriptorRaw,e,H,canon,fetchPart) {
 const MAX_LOGICAL=16*1024*1024,MAX_PART=3*1024*1024,MAX_PARTS=6,MAX_DESCRIPTOR=64*1024;
 const need=(ok,name)=>{if(!ok)throw Error("Readiness transport rejected: "+name);};
 const keys=(v,w)=>v!==null&&typeof v==="object"&&!Array.isArray(v)
  &&Object.keys(v).sort().join("|")===[...w].sort().join("|");
 const identity=s=>{if(typeof H.stringIntegrity==="function")return H.stringIntegrity(s);const b=H.utf8(s);return {bytes:b.length,sha256:H.sha256(b)};};
 const hash=s=>identity(s).sha256;
 need(typeof descriptorRaw==="string"&&identity(descriptorRaw).bytes>0
  &&identity(descriptorRaw).bytes<=MAX_DESCRIPTOR,"bounded descriptor bytes");
 const d=JSON.parse(descriptorRaw);
 need(canon(d)===descriptorRaw,"exact canonical descriptor; no duplicate fields");
 need(keys(d,["schema","encoding","repository","branch","source_commit","run_id","run_attempt",
  "readiness_repository_path","logical_readiness","part_count","parts"]),"exact descriptor field set");
 need(d.schema==="manager231-readiness-lossless-parts-v1"&&d.encoding==="utf-8"
  &&d.repository===e.repository&&d.branch===e.branch&&d.source_commit===e.source_commit
  &&d.run_id===e.run_id&&d.run_attempt===e.run_attempt&&d.readiness_repository_path===e.path,
  "exact current repository/branch/source/run/attempt/readiness path");
 need(keys(d.logical_readiness,["bytes","sha256"])&&Number.isInteger(d.logical_readiness.bytes)
  &&d.logical_readiness.bytes>0&&d.logical_readiness.bytes<=MAX_LOGICAL
  &&/^[0-9a-f]{64}$/.test(d.logical_readiness.sha256),"logical byte/hash bound");
 need(Number.isInteger(d.part_count)&&d.part_count>0&&d.part_count<=MAX_PARTS
  &&Array.isArray(d.parts)&&d.parts.length===d.part_count,"finite complete part count");
 const prefix=e.path.slice(0,-5)+".parts/"+d.logical_readiness.sha256+"/";
 let offset=0;const paths=new Set();
 for(let i=0;i<d.parts.length;i++){
  const p=d.parts[i],last=i===d.parts.length-1;
  need(keys(p,["index","offset","bytes","sha256","git_blob","path"])
   &&p.index===i&&Number.isInteger(p.offset)&&p.offset===offset
   &&Number.isInteger(p.bytes)&&p.bytes>0&&p.bytes<=MAX_PART
   &&(last||p.bytes>=MAX_PART-3)
   &&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(p.git_blob)
   &&p.path===prefix+String(i).padStart(4,"0")+".utf8"&&!paths.has(p.path),
   "ordered unique fixed-path bounded part "+i);
  paths.add(p.path);offset+=p.bytes;
  need(offset<=d.logical_readiness.bytes,"part offsets exceed logical body");
 }
 need(offset===d.logical_readiness.bytes,"complete no-gap logical byte coverage");
 need(typeof fetchPart==="function","immutable source reader");
 const results=await Promise.allSettled(d.parts.map(p=>fetchPart(p)));
 const bodies=[];
 for(let i=0;i<results.length;i++){
  need(results[i].status==="fulfilled","immutable part read completed "+i);
  const body=results[i].value;
  need(typeof body==="string"&&identity(body).bytes===d.parts[i].bytes
   &&hash(body)===d.parts[i].sha256,"complete part bytes/hash "+i);
  bodies.push(body);
 }
 const raw=bodies.join("");
 need(identity(raw).bytes===d.logical_readiness.bytes&&hash(raw)===d.logical_readiness.sha256,
  "complete original logical readiness bytes/hash");
 return {raw,receipt:{schema:"manager231-readiness-lossless-reassembly-v1",
  status:"PASS_TRANSPORT_BYTES_ONLY_SEMANTIC_READINESS_REVIEW_PENDING",
  descriptor_bytes:identity(descriptorRaw).bytes,descriptor_sha256:hash(descriptorRaw),
  logical_readiness:d.logical_readiness,parts:d.parts,part_count:d.part_count,
  native_calls:0,semantic_review_performed:false}};
}

function checkRemaining2FreshGrantBoundary(snapshot,ready,e,phase,grantEvent=null,beforePost=null) {
 const checks=[],need=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error("Fresh grant boundary rejected: "+name);};
 const rawClock=snapshot.clock?.current_time;
 need(typeof rawClock==="string"&&/^\d{4}-\d\d-\d\d \d\d:\d\d:\d\d UTC$/.test(rawClock),"authoritative second-resolution UTC clock");
 const lower=Date.parse(rawClock.replace(" UTC","Z").replace(" ","T"))/1000,now=lower+1;
 need(Number.isFinite(lower)&&lower>=e.validation_clock_unix_seconds,"clock obtained after full validation and fresh observations");
 need(phase==="BEFORE_GRANT"||phase==="BEFORE_DELIVERY","exact finite grant boundary phase");
 const run=snapshot.run,jobs=snapshot.jobs;
 need(run&&run.id===e.run_id&&run.run_attempt===e.run_attempt&&run.head_sha===e.source_commit&&run.head_branch===e.branch&&run.path===".github/workflows/manager85-isolated-data-recovery.yml"&&run.event==="push"&&run.status==="in_progress"&&run.conclusion===null,"same current active source-push run");
 need(jobs&&jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"complete sole current job response");
 const job=jobs.jobs[0];
 need(job&&job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===e.run_attempt&&job.head_sha===e.source_commit&&job.name==="recover-data"&&job.status==="in_progress"&&job.conclusion===null&&job.completed_at===null,"same active current job");
 need(Array.isArray(job.steps)&&new Set(job.steps.map(x=>x.number)).size===job.steps.length,"complete unambiguous job steps");
 const step=n=>job.steps.find(x=>x.number===n),preflight=step(10),publication=step(11),wait=step(12),native=step(13);
 need(preflight?.name==="Run prefix83 DATA guards and stage the Boolean-only active copy"&&preflight.status==="completed"&&preflight.conclusion==="success","actual preflight remains successful");
 need(publication?.name==="Publish actual prefix83 readiness and await current coordination"&&publication.status==="completed"&&publication.conclusion==="success","actual readiness publication remains successful");
 need(wait?.name==="Await the exact fresh prefix83 final grant"&&wait.status==="in_progress"&&wait.conclusion===null&&wait.completed_at===null&&Number.isFinite(Date.parse(wait.started_at))&&Date.parse(wait.started_at)<=now*1000,"host is still awaiting this grant");
 const unset=x=>x===null||x===undefined;
 need(native?.name==="Invoke the original prefix83 controller without credentials"&&["pending","queued"].includes(native.status)&&native.conclusion===null&&unset(native.started_at)&&unset(native.completed_at),"native step has not started");
 for(const [role,taskId,fence]of [["native","p196-c3-nongrowing-bit-classification-native-9-24-r231",2],["r88","p196-r88-empty-marker-one-joint-and-actual-native-2-2",7],["management","p196-manager85-current-ownership-verification-receipt-audit",11]]){
  const task=snapshot.claims?.[role]?.task;
  need(task&&task.taskId===taskId&&task.agentNumber===257&&task.fence===fence&&task.status==="active"&&Number.isInteger(task.updatedAt)&&task.updatedAt<=now*1000&&Number.isInteger(task.expiresAt)&&task.expiresAt>now*1000,"fresh same-owner task fence and unexpired lease "+role);
 }
 need(ready.maximum_wait_seconds===90&&Number.isFinite(ready.deadline_unix_seconds)&&ready.deadline_unix_seconds-now>=15,"unchanged deadline with conservative fifteen-second delivery reserve");
 need(Number.isFinite(ready.fresh_census?.observed_at_unix_seconds)&&now-ready.fresh_census.observed_at_unix_seconds<=120&&now>=ready.fresh_census.observed_at_unix_seconds-1,"unchanged census freshness ceiling");
 if(phase==="BEFORE_DELIVERY"){
  need(beforePost?.phase==="BEFORE_GRANT"&&Number.isFinite(beforePost.clock_lower_bound_unix_seconds),"actual preceding before-post observation");
  need(grantEvent&&grantEvent.kind==="message"&&grantEvent.actor==="agent:257"&&grantEvent.sender?.kind==="agent"&&grantEvent.sender.number===257&&Number.isInteger(grantEvent.seq)&&grantEvent.seq>e.scope_event_seq&&grantEvent.seq!==9190&&grantEvent.replyTo===e.scope_event_seq,"fresh same-owner grant response and exact reply");
  need(Number.isInteger(grantEvent.createdAt)&&grantEvent.createdAt>=beforePost.clock_lower_bound_unix_seconds*1000&&grantEvent.createdAt<=now*1000&&grantEvent.createdAt<ready.deadline_unix_seconds*1000,"actual grant event created before the unchanged host deadline");
  need(typeof grantEvent.payload?.text==="string"&&grantEvent.payload.text.includes(e.final_grant_binding_sha256),"returned event binds the exact resolved grant");
 }else need(grantEvent===null&&beforePost===null,"no grant event exists at the before-post boundary");
 return {schema:"manager257-ng9-remaining2-fresh-grant-boundary-v1",phase,clock:snapshot.clock,clock_resolution_seconds:1,clock_lower_bound_unix_seconds:lower,conservative_now_unix_seconds:now,deadline_unix_seconds:ready.deadline_unix_seconds,seconds_remaining:ready.deadline_unix_seconds-now,run_id:e.run_id,job_id:e.job_id,source_commit:e.source_commit,checks,check_count:checks.length,failed_checks:0,native_calls:0};
}
