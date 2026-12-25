/* Exact Uniform hosted readiness metadata validator. No network, filesystem, subprocess, or native invocation. Original source-only reviews remain immutable. */
function uniformExpectedConfiguration(e,K,need) {
 const sha=/^[0-9a-f]{64}$/,git=/^[0-9a-f]{40}$/;
 need(Number.isSafeInteger(Number(e.run_id))&&Number(e.run_id)>0&&Number.isSafeInteger(Number(e.run_attempt))&&Number(e.run_attempt)>0&&git.test(e.source_commit),"actual positive hosted run attempt source");
 need(sha.test(e.bridge_sha256)&&sha.test(e.workflow_sha256),"published bridge and workflow source pins");
 const fixed={"CONTROLLER_SHA":"b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6","SOURCE_BUNDLE_SHA":"89ce19bd6345952d0709879586767319c72dc8b81b27a06eaf993278716adb9c","ASSEMBLER_SHA":"3655ac4bb062c8d5910874705d3aa3f4307d556cc733fcba9aa4d6793d21f859","SOURCE_REVIEW_SHA":"59368eb660ea25256ab09b8110122a7a84aa0859622e5fe37f544173c52a87aa","SOURCE_DELTA_REVIEW_SHA":"9079e08951239df53f463d5b1a0ce696c46cb70790718bbd5c7960da2b3de024","ALLOCATION_RECEIPT_SHA":"1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2","NATIVE_SCOPE_SHA":"0aaa44540ed6a73fbd5266570eece586178d2af122e8ebb69d1deb1cdc74acae","NATIVE_ALLOCATION_EVENT":7425,"CURRENT_SCOPE_EVENT":7425,"PRIORITY_ORDER_EVENT":7425,"INACTIVE_MANIFEST_SHA":"625fc8e0bfa55d061606257615a66f06978132d6cd24c524a5d819de7d4981ec","ACTIVE_MANIFEST_SHA":"1bc07bde87ce77025970f8f6f4858b70578383b114f71b6f56c480b1bc7f9b83","INACTIVE_MANIFEST_BYTES":303346,"MATERIALIZER_SHA":"5b59ed83831b6e9c52288b67d66853a775eea51916a9cf24c6c797a068f1105a","PREFLIGHT_SHA":"d490a5e567e43759ecdff9138c1854007e026be16854d47f846cdef75897a6ba","GUARD_SHA":"b4180106c2c054724cd7c72d70f38e735f9faf2e71eef28478824d7cef34c1b1","CARRIER_STATUS_REVIEW_SHA":"15def571f2b7883a7f974a8425d5e67ce4dfed88e77f90e9295d7586b4d65f13","SUCCESSOR_AUTHORITY_REVIEW_SHA":"336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8","AUTHORITY_SHA":"a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67","OVERLAY_SHA":"a9c97608fbe5e4b17884055b54ac9da165d8f7dc927ff9f4ee07b65a11194ae4"};
 need(Object.entries(fixed).every(([k,v])=>K[k]===v),"exact published Uniform source and actual181 allocation7425 pins");
 const pins=["AUTHORITY_SHA","CARRIER_STATUS_REVIEW_SHA","SUCCESSOR_AUTHORITY_REVIEW_SHA","OVERLAY_SHA","CONTROLLER_SHA","INACTIVE_MANIFEST_SHA","ACTIVE_MANIFEST_SHA","SOURCE_REVIEW_SHA","SOURCE_DELTA_REVIEW_SHA","TRANSPORT_CONFIG_SHA","ALLOCATION_RECEIPT_SHA","NATIVE_SCOPE_SHA","SOURCE_BUNDLE_SHA","ASSEMBLER_SHA","MATERIALIZER_SHA","PREFLIGHT_SHA","GUARD_SHA"];
 need(pins.every(k=>typeof K[k]==="string"&&sha.test(K[k])),"all final Uniform source and scope pins are concrete");
 need(Number.isInteger(K.NATIVE_ALLOCATION_EVENT)&&K.NATIVE_ALLOCATION_EVENT>7239&&Number.isInteger(K.CURRENT_SCOPE_EVENT)&&K.CURRENT_SCOPE_EVENT>=7201&&Number.isInteger(K.PRIORITY_ORDER_EVENT)&&K.PRIORITY_ORDER_EVENT>=7201,"fresh explicit bound-scope allocation identity");
 need(Number.isInteger(K.INACTIVE_MANIFEST_BYTES)&&K.INACTIVE_MANIFEST_BYTES>0&&Array.isArray(K.TARGETS)&&K.TARGETS.length===2&&K.SAME_WITNESS_CONTRACT&&K.RESOURCE_LIMITS,"full independently bound Uniform input contract");
}

function deriveUniformOperationalConfig(sourceCommit,H,canon) {
 if(!/^[0-9a-f]{40}$/.test(sourceCommit))throw Error("Exact actual hosted source commit required");
 const template={"actual_executable_review":null,"assembler_sha256":"3655ac4bb062c8d5910874705d3aa3f4307d556cc733fcba9aa4d6793d21f859","assembly_bundle_sha256":"89ce19bd6345952d0709879586767319c72dc8b81b27a06eaf993278716adb9c","data_runner_sha256":"cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed","deadlines":{"census_seconds":120,"coordination_seconds":90,"grant_seconds":90,"native_outer_seconds":3000},"future":{"allocation_record":{"bytes":16382,"sha256":"1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2"},"companion_carrier":{"bytes":3955249,"sha256":"a92f731b200a5f64d576df32732032206a5d992c9f7e5cc4aaedac2114e335b3"},"execution_authority":{"current_scope_event":7425,"executor_agent_number":181,"native_allocation_event":7425,"native_fence":3,"native_owner_agent_number":181,"native_task_id":"p196-c4-uniform-v2-native-2-6-r85","priority_order_event":7425},"independent_carrier_status_delta_review":{"bytes":12586,"sha256":"15def571f2b7883a7f974a8425d5e67ce4dfed88e77f90e9295d7586b4d65f13"},"independent_source_review":{"bytes":20569,"sha256":"59368eb660ea25256ab09b8110122a7a84aa0859622e5fe37f544173c52a87aa"},"independent_status_delta_review":{"bytes":12220,"sha256":"9079e08951239df53f463d5b1a0ce696c46cb70790718bbd5c7960da2b3de024"},"independent_successor_authority_review":{"bytes":37384,"sha256":"336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8"},"preflight_guard_program_sha256":"b4180106c2c054724cd7c72d70f38e735f9faf2e71eef28478824d7cef34c1b1","reviewed_inactive_manifest_sha256":"625fc8e0bfa55d061606257615a66f06978132d6cd24c524a5d819de7d4981ec","workflow_source_head":null},"gate_sha256":"b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6","isolated_branch":"research/manager85-isolated-data-recovery","native_grant":null,"native_scope":{"accepted_input_count":97,"accepted_original_inputs":95,"accepted_prefix_inputs":1,"endpoint_count":6,"new_module_count":2,"new_native_stages_max":6,"old_dependency_builds":0,"old_dependency_replays":0,"required_companion_inputs":1},"public_prefix":"research/checkpoints/manager85-wide-b-core-verification/hosted-uniform-v2-f1/","repository":"taco-jpg/p196-algorithm","runtime_receipt_sha256":"0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f","schema":"manager85-disabled-hosted-uniform-transport-config-v1","source_status":"UNPARSED_UNEXECUTED_INACTIVE","transport_enabled":false};
 const original=canon(template);
 if(H.sha256(H.utf8(original))!=="8ed93222bcbe74bd7f2c23cc9c9335d89f16a60e559437e09d0fe0354a6cead4")throw Error("Frozen disabled transport template changed");
 const operational=JSON.parse(original);operational.transport_enabled=true;operational.future.workflow_source_head=sourceCommit;
 const inverse=JSON.parse(canon(operational));inverse.transport_enabled=false;inverse.future.workflow_source_head=null;
 if(canon(inverse)!==original)throw Error("Operational transport changed another field");
 const body=canon(operational);
 return {template,template_sha256:H.sha256(H.utf8(original)),operational,body,bytes:H.utf8(body).length,sha256:H.sha256(H.utf8(body))};
}

function uniformReadinessConstants(sourceCommit,c,H,canon) {
 const K={"CONTROLLER_SHA":"b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6","SOURCE_BUNDLE_SHA":"89ce19bd6345952d0709879586767319c72dc8b81b27a06eaf993278716adb9c","ASSEMBLER_SHA":"3655ac4bb062c8d5910874705d3aa3f4307d556cc733fcba9aa4d6793d21f859","SOURCE_REVIEW_SHA":"59368eb660ea25256ab09b8110122a7a84aa0859622e5fe37f544173c52a87aa","SOURCE_DELTA_REVIEW_SHA":"9079e08951239df53f463d5b1a0ce696c46cb70790718bbd5c7960da2b3de024","ALLOCATION_RECEIPT_SHA":"1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2","NATIVE_SCOPE_SHA":"0aaa44540ed6a73fbd5266570eece586178d2af122e8ebb69d1deb1cdc74acae","NATIVE_ALLOCATION_EVENT":7425,"CURRENT_SCOPE_EVENT":7425,"PRIORITY_ORDER_EVENT":7425,"TARGETS_SHA":"704a03485d6a628452abdbcff5a7eee7df5e3bd3e1190594d28effb90bb9c5e3","SAME_WITNESS_SHA":"373c4242de511409bac5702312e3008e32cdd0247316baddbd309492aa6d7bc7","RESOURCE_LIMITS_SHA":"08109029dc4351f834f4279f8d1ce96ad63f07f08c71c7090fe5c309551d85ca","INACTIVE_MANIFEST_SHA":"625fc8e0bfa55d061606257615a66f06978132d6cd24c524a5d819de7d4981ec","ACTIVE_MANIFEST_SHA":"1bc07bde87ce77025970f8f6f4858b70578383b114f71b6f56c480b1bc7f9b83","INACTIVE_MANIFEST_BYTES":303346,"MATERIALIZER_SHA":"5b59ed83831b6e9c52288b67d66853a775eea51916a9cf24c6c797a068f1105a","PREFLIGHT_SHA":"d490a5e567e43759ecdff9138c1854007e026be16854d47f846cdef75897a6ba","GUARD_SHA":"b4180106c2c054724cd7c72d70f38e735f9faf2e71eef28478824d7cef34c1b1","CARRIER_STATUS_REVIEW_SHA":"15def571f2b7883a7f974a8425d5e67ce4dfed88e77f90e9295d7586b4d65f13","SUCCESSOR_AUTHORITY_REVIEW_SHA":"336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8","AUTHORITY_SHA":"a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67","OVERLAY_SHA":"a9c97608fbe5e4b17884055b54ac9da165d8f7dc927ff9f4ee07b65a11194ae4"};
 K.TRANSPORT_CONFIG_SHA=deriveUniformOperationalConfig(sourceCommit,H,canon).sha256;
 K.TARGETS=c.targets;K.SAME_WITNESS_CONTRACT=c.same_witness_contract;K.RESOURCE_LIMITS=c.resource_limits;
 return K;
}

function uniformFinalGrantBinding(c,a,H,canon) {
 const authority=c.execution_authority;
 if(c.future_G1_admission===null||c.native_allocation_receipt===null)throw Error("Actual G1 admission and Uniform allocation are required");
 return {
  schema:"manager85-uniform-v2-exact2-6-final-grant-binding-v1",
  native_task_id:authority.native_task_id,native_fence:authority.native_fence,
  executor_agent_number:181,native_allocation_event:authority.native_allocation_event,
  current_scope_event:authority.current_scope_event,priority_order_event:authority.priority_order_event,
  native_allocation_receipt_sha256:c.native_allocation_receipt.sha256,
  attempt_id:a.attempt_id,controller_sha256:a.controller_sha256,
  active_manifest_sha256:a.manifest_sha256,
  reviewed_inactive_manifest_sha256:a.reviewed_inactive_manifest_sha256,
  independent_review_sha256:a.independent_review_sha256,
  native_scope_sha256:c.native_scope_sha256,targets:c.targets,
  accepted_original95_rows_sha256:H.sha256(H.utf8(canon(c.accepted_imports))),
  actual_G1_admission:c.future_G1_admission,
  actual_G1_source_object_bindings:c.future_G1_inputs,
  existing_input_count:95,admitted_G1_input_count:2,accepted_input_count:97,
  new_module_count:2,endpoint_count:6,new_native_stage_count_max:6,
  resource_limits:c.resource_limits,allowed_axioms:c.allowed_axioms,
  old_dependency_builds:0,old_dependency_replays:0,
  canonical_gate:false,new_canonical_keys:[null,null],
  claim_sha256:a.claim_sha256,fresh_census_sha256:a.fresh_census_sha256,
  serialized_handoff_sha256:a.serialized_handoff_sha256
 };
}

function uniformManifestScope(c,K,H,canon,need) {
 const hash=s=>H.sha256(H.utf8(s)),a=c.execution_authority;
 need(c.activation_enabled===false&&hash(canon(c))===K.INACTIVE_MANIFEST_SHA,"exact Uniform inactive manifest");
 need(a.native_task_id==="p196-c4-uniform-v2-native-2-6-r85"&&a.native_fence===3&&a.native_owner_agent_number===181&&a.executor_agent_number===181,"distinct Uniform task owner fence");
 need(a.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&a.native_allocation_event>7201&&a.current_scope_event===K.CURRENT_SCOPE_EVENT&&a.priority_order_event===K.PRIORITY_ORDER_EVENT&&c.native_allocation_receipt.sha256===K.ALLOCATION_RECEIPT_SHA,"actual post-admission Uniform allocation");
 need(c.accepted_imports.length===95&&hash(canon(c.accepted_imports))==="7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4","original95 unchanged");
 need(c.accepted_input_count===97&&c.original_accepted_input_count===95&&c.expected_total_input_count===97&&c.pending_G1_input_count===0&&c.future_G1_admission!==null,"complete actual97 admission");
 need(c.future_G1_inputs.length===2&&c.future_G1_contract.length===2&&c.future_G1_inputs[0].module==="P196Research57.BWideZeroMiddleAncestry"&&c.future_G1_inputs[1].module==="P196Research82.BWideCFourCorrelatedHistory","exact two admitted G1 modules");
 need(c.accepted_prefix_input.source_sha256==="8040222886d3acf9b576533907763bcbc627eae68194b6bbfb7c7aeae1d7a607"&&c.accepted_prefix_input.object_sha256==="804b0f582d55588f59937719825b960d6dddbb81b7e86a0b521128270091ea32"&&c.accepted_prefix_input.accepted_kernel_key_provenance===null,"accepted prefix source object and null canonical key");
 need(c.accepted_prefix_admission.handoff.sha256==="c834fb117d5ca8e7ab7e1a42f86d75903d8b9c9b6e378082a822e8d4e66ffee7"&&c.accepted_prefix_admission.independent_review.sha256==="613f236c66e30aef29fba30c28f6ef498c79f6a88dbfd0a25751d2c4babf8e08","genuine prefix handoff review");
 need(c.future_G1_admission.handoff.sha256==="abf7a3f7fd492f54c171697b47f1d79b2d6c465039eb803f6ff7a04a98cf560b"&&c.future_G1_admission.independent_review.sha256==="5f915c7d897a7ad6048d9333eb042556c6c455d774c8db311c72e4708151a6e0"&&c.future_G1_admission.carrier_sha256==="a92f731b200a5f64d576df32732032206a5d992c9f7e5cc4aaedac2114e335b3","genuine companion handoff review carrier");
 need(c.future_G1_inputs[1].expected_source.sha256==="cbf30c5093723a8f7857ebf4d460a95e501b257c0bfaf02c17bc088940b6401e"&&c.future_G1_inputs[1].future_object.sha256==="be358a7c87395f7cff0e929c5083f0f5d827b74d8e3363ee9df85975299fc0b4"&&c.future_G1_inputs.every(x=>x.canonical_key===null),"accepted companion and null canonical keys");
 need(hash(canon(c.targets))==="704a03485d6a628452abdbcff5a7eee7df5e3bd3e1190594d28effb90bb9c5e3"&&hash(canon(c.same_witness_contract))==="373c4242de511409bac5702312e3008e32cdd0247316baddbd309492aa6d7bc7"&&hash(canon(c.resource_limits))==="08109029dc4351f834f4279f8d1ce96ad63f07f08c71c7090fe5c309551d85ca","original full Uniform types SAME-witness contract and caps");
 need(c.targets.length===2&&c.targets.reduce((n,t)=>n+t.endpoints.length,0)===6&&c.new_module_count===2&&c.endpoint_count===6&&canon(c.targets)===canon(K.TARGETS)&&canon(c.same_witness_contract)===canon(K.SAME_WITNESS_CONTRACT),"exact two Uniform sources six full types SAME witnesses");
 need(hash(canon({targets:c.targets,accepted_imports:c.accepted_imports,future_G1_inputs:c.future_G1_inputs,same_witness_contract:c.same_witness_contract}))===c.native_scope_sha256&&c.native_scope_sha256===K.NATIVE_SCOPE_SHA,"final97 scope digest");
 need(canon(c.resource_limits)===canon(K.RESOURCE_LIMITS)&&c.resource_limits.address_space_bytes===8589934592&&c.resource_limits.cpu_affinity_count===1&&c.resource_limits.module_proof_budget_seconds===1190&&c.resource_limits.unconditional_cleanup_seconds_max===5,"unchanged native ceilings");
 need(canon(c.allowed_axioms)===canon(["Classical.choice","Quot.sound","propext"])&&c.old_dependency_builds===0&&c.old_dependency_replays===0&&c.canonical_gate===false&&c.canonical_ledger_mutations===false&&c.p196_decided===false,"no old proof repetition or canonical expansion");
}

function uniformReadinessIdentity(r,e,seedRaw,c,K,H,canon,now,need) {
 const hash=s=>H.sha256(H.utf8(s)),id=r.actual_hosted_run,seed=JSON.parse(seedRaw),q=r.fresh_census;
 const branch="research/manager85-isolated-data-recovery",ref="refs/heads/"+branch;
 const compact={repository:"taco-jpg/p196-algorithm",run_id:String(e.run_id),run_attempt:String(e.run_attempt),head_sha:e.source_commit,ref};
 need(r.schema==="manager85-hosted-uniform-ready-v1"&&r.status==="READY_WAITING_FOR_ROOT181_GRANT"&&r.native_calls===0&&r.activation_granted===false,"actual disabled Uniform readiness");
 need(id.GITHUB_RUN_ID===compact.run_id&&id.GITHUB_RUN_ATTEMPT===compact.run_attempt&&id.GITHUB_SHA===e.source_commit&&id.GITHUB_REF===ref&&canon(seed.actual_hosted_run)===canon(compact),"exact actual Uniform hosted run");
 need(seed.schema==="manager85-hosted-uniform-public-coordination-v1"&&r.root_public_input_body===seedRaw&&r.root_public_input_sha256===hash(seedRaw),"literal root Uniform coordination");
 need(r.bridge_source_sha256===e.bridge_sha256&&r.transport_config_sha256===K.TRANSPORT_CONFIG_SHA&&r.controller_sha256===K.CONTROLLER_SHA,"exact bridge transport and native controller");
 need(r.active_manifest_sha256===K.ACTIVE_MANIFEST_SHA&&r.reviewed_inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&hash(canon({...c,activation_enabled:true}))===K.ACTIVE_MANIFEST_SHA,"Boolean-only active copy");
 const fields=x=>Object.keys(x).sort(),sameKeys=(x,ks)=>canon(fields(x))===canon(ks.slice().sort());
 const a=c.execution_authority,coord=seed.same_owner_coordination;
 need(sameKeys(seed,["schema","actual_hosted_run","task_claim","same_owner_coordination"])&&sameKeys(seed.task_claim,["task","source_record_sha256"])&&/^[0-9a-f]{64}$/.test(seed.task_claim.source_record_sha256),"exact public coordination and claim provenance fields");
 const claim=seed.task_claim.task;
 need(sameKeys(claim,["taskId","agentNumber","fence","status","expiresAt","updatedAt"])&&Number.isInteger(claim.updatedAt)&&claim.updatedAt<=now*1000,"complete actual public claim fields and observation");
 need(sameKeys(coord,["scope","observed_at_unix_seconds","inspected_through_cursor","next_task_id","overlapping_allocations","latest_coordination_event","predecessor_release_event","predecessor_handoff_sha256","historical6851_outcome","old_host_cleanup_claimed","exhaustive_global_roster_claimed","source_record_sha256"]),"exact scoped coordination fields");
 need(claim.taskId===a.native_task_id&&claim.agentNumber===181&&claim.fence===a.native_fence&&claim.status==="active"&&Number.isInteger(claim.expiresAt)&&claim.expiresAt>now*1000,"current genuine Uniform claim");
 need(coord.predecessor_release_event===7168&&coord.predecessor_handoff_sha256==="abf7a3f7fd492f54c171697b47f1d79b2d6c465039eb803f6ff7a04a98cf560b"&&coord.scope==="ROOT181_UNIFORM_AFTER_ACCEPTED_G1_ONLY"&&coord.next_task_id===a.native_task_id&&coord.overlapping_allocations.length===0&&coord.old_host_cleanup_claimed===false&&coord.exhaustive_global_roster_claimed===false&&coord.historical6851_outcome==="UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY","bounded actual same-owner coordination preserves historical UNKNOWN");
 need(q.task_id===a.native_task_id&&q.fence===3&&q.native_owner_agent_number===181&&q.executor_agent_number===181&&q.native_allocation_event===7425&&q.current_scope_event===7425&&q.priority_order_event===7425&&q.actual_predecessor_release_event===7168&&q.schema==="manager85-hosted-uniform-fresh-census-v1"&&hash(canon(q))===r.fresh_census_sha256&&q.conflicting_native_processes===0&&q.conflicting_service_allocations.length===0&&q.actual_local_observation.conflicts.length===0&&q.actual_local_observation.errors.length===0,"actual fresh census hash and no scoped conflict");
 const event=coord.latest_coordination_event;
 need(/^[0-9a-f]{64}$/.test(coord.source_record_sha256)&&Number.isInteger(coord.inspected_through_cursor)&&Number.isFinite(coord.observed_at_unix_seconds)&&now>=coord.observed_at_unix_seconds&&now-coord.observed_at_unix_seconds<=120&&event.actor==="agent:181"&&event.sender.kind==="agent"&&event.sender.number===181&&["message","result"].includes(event.kind)&&Number.isInteger(event.seq)&&event.seq>7425&&event.seq<=coord.inspected_through_cursor&&typeof event.payload.text==="string","fresh genuine root coordination follows allocation and predecessor release");
 need(q.root_public_input_sha256===r.root_public_input_sha256&&canon(q.actual_hosted_run)===canon(id)&&q.bridge_source_sha256===e.bridge_sha256&&q.boot_id===r.boot_id&&q.public_readiness_nonce===r.public_readiness_nonce&&q.global_process_census_available===false&&q.historical6851_outcome==="UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"&&r.native_engine_changed===false&&r.historical6851_acceptance===false,"current host census provenance and explicit historical limits");
 need(q.service_conflict_scope==="ROOT181_UNIFORM_AFTER_ACCEPTED_G1_ONLY"&&canon(q.actual_root_service_observation)===canon(coord),"exact actual root service observation");
 need(Number.isFinite(now)&&now>=q.observed_at_unix_seconds-1&&now-q.observed_at_unix_seconds<=120&&r.deadline_unix_seconds-now>=15&&r.maximum_wait_seconds===90,"unchanged120 census and90 grant deadlines");
 const prefix="research/checkpoints/manager85-wide-b-core-verification/hosted-uniform-v2-f1/";
 const name=compact.run_id+"-"+compact.run_attempt+".json";
 need(r.coordination_repository_path===prefix+"coordination/"+name&&r.readiness_repository_path===prefix+"readiness/"+name&&r.grant_repository_path===prefix+"grants/"+name&&r.grant_ref===branch,"exact same-branch run-specific handshake paths");
 need(typeof r.public_readiness_nonce==="string"&&/^[0-9a-f]{32}$/.test(r.public_readiness_nonce)&&r.attempt_id==="uniformv2_gh"+compact.run_id+"_a"+compact.run_attempt+"_"+r.public_readiness_nonce.slice(0,8)&&id.GITHUB_JOB==="recover-data","exact current run and nonce Uniform attempt label");
 return {compactRun:compact,seed,census:q,claim};
}

function uniformSourceReviews(r,K,H,need) {
 const hash=s=>H.sha256(H.utf8(s));
 function read(record,expected,label) {
  need(record&&typeof record.body==="string"&&H.utf8(record.body).length===record.bytes&&hash(record.body)===record.sha256&&record.sha256===expected,"complete immutable "+label);
  return JSON.parse(record.body);
 }
 const source=read(r.independent_source_review,K.SOURCE_REVIEW_SHA,"Uniform source review");
 const delta=read(r.independent_status_delta_review,K.SOURCE_DELTA_REVIEW_SHA,"genuine status delta review");
 need(source.status==="PASS_STATIC_NEW_UNIFORM_INACTIVE_CONTROL_EXECUTOR_CHECKS_PENDING"&&source.blockers.length===0&&source.failed_checks===0&&source.executable_guard_checks_completed===false&&source.activation_authorized_by_this_review===false,"historical source-only verdict remains unchanged");
 need(delta.status==="PASS_SOURCE_ONLY_EXACT_STATUS_DELTA_PYTHON_VALIDATION_PENDING"&&delta.blockers.length===0&&delta.failed_checks===0&&delta.actual_results.check_count===20&&delta.actual_results.Python_execution===false&&delta.actual_results.native_calls===0,"genuine narrow source delta remains source-only");
 need(source.controller_sha256===delta.original.gate.sha256&&source.manifest_sha256===delta.original.manifest.sha256&&delta.corrected.gate.sha256==="01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971"&&delta.corrected.assembler.sha256==="f4e716e51a71a3bf8854b4b4894707865ed1b3ee2ab3cbca7762aa6f02121c27"&&delta.preserved.authority_sha256==="4462e59603a29c119d5ffea482076d337dd9ad6f364a38a12f8fd7c4fd0ad1cf","exact historical source and status-review lineage");
 const carrier=read(r.independent_carrier_status_delta_review,K.CARRIER_STATUS_REVIEW_SHA,"actual carrier status correction review");
 need(carrier.schema==="manager85-uniform-actual-carrier-status-delta-review-v1"&&carrier.status==="PASS_SOURCE_ONLY_ACTUAL_CARRIER_STATUS_DELTA_EXECUTOR_PENDING"&&carrier.failed_checks===0&&carrier.blockers.length===0&&carrier.executable_guard_checks_completed===false,"carrier correction remains source-only");
 need(carrier.prior_status_delta_review_sha256===K.SOURCE_DELTA_REVIEW_SHA&&carrier.original.assembler.sha256===delta.corrected.assembler.sha256&&carrier.corrected.assembler.sha256===K.ASSEMBLER_SHA&&carrier.preserved.gate_sha256===delta.corrected.gate.sha256&&carrier.preserved.adapter_sha256==="f32584e4fd947115ed6856d34df57e133651de03de8ba9a2ac961e58e657cba3"&&carrier.preserved.authority_sha256===delta.preserved.authority_sha256,"exact current assembler correction preserves historical native authority");
 const successor=read(r.independent_successor_authority_review,K.SUCCESSOR_AUTHORITY_REVIEW_SHA,"actual181 successor authority review");
 need(successor.schema==="manager85-uniform-successor-authority-delta-review-v1"&&successor.status==="PASS_SOURCE_ONLY_EXACT_SUCCESSOR_AUTHORITY_DELTA_EXECUTOR_PENDING"&&successor.blockers.length===0&&successor.failed_checks===0&&successor.executable_guard_checks_completed===false&&successor.activation_authorized===false&&successor.native_calls===0,"successor authority review remains source-only and inactive");
 need(successor.prior_carrier_status_delta_review_sha256===K.CARRIER_STATUS_REVIEW_SHA&&successor.original.gate.sha256===carrier.preserved.gate_sha256&&successor.original.authority.sha256===carrier.preserved.authority_sha256&&successor.corrected.gate.sha256===K.CONTROLLER_SHA&&successor.corrected.authority.sha256===K.AUTHORITY_SHA&&successor.corrected.inactive_manifest.sha256===K.INACTIVE_MANIFEST_SHA&&successor.corrected.Boolean_only_active_manifest.sha256===K.ACTIVE_MANIFEST_SHA,"exact separate historical-to-current control and manifest review");
 const a=successor.actual_successor_authority;
 need(successor.actual_allocation.sha256===K.ALLOCATION_RECEIPT_SHA&&successor.actual_allocation.bytes===16382&&a.native_task_id==="p196-c4-uniform-v2-native-2-6-r85"&&a.native_owner_agent_number===181&&a.executor_agent_number===181&&a.native_fence===3&&a.native_allocation_event===7425&&a.current_scope_event===7425&&a.priority_order_event===7425&&successor.native_scope_sha256===K.NATIVE_SCOPE_SHA,"genuine successor181 fence3 allocation7425 and unchanged mathematical scope");
 return {sourceReview:source,statusDeltaReview:delta,carrierStatusDeltaReview:carrier,successorAuthorityReview:successor};
}

function uniformOriginalData(r,e,ic,rc,H,canon,need) {
 const hash=s=>H.sha256(H.utf8(s));
 const fs=r.selected_complete_data_evidence.files,v={};
 need(fs.length===8&&new Set(fs.map(f=>f.path)).size===8,"eight full DATA bodies");
 for(const f of fs){need(H.utf8(f.content).length===f.bytes&&hash(f.content)===f.sha256,"evidence "+f.path);v[f.path]=f.path.endsWith(".jsonl")?f.content.trim().split("\n").map(x=>JSON.parse(x)):JSON.parse(f.content);}
 const result=v["final_result.json"],old=v["old95_evidence/receipt.json"],runtime=v["runtime_evidence/materialization-result.json"];
 need(result.status==="PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF"&&result.actual_runner_exit_code===0&&result.Lean_checker_invocations===0&&result.new_proof_acceptance===false,"actual DATA pass/zero native");
 need(result.source_context.commit===e.source_commit&&String(result.source_context.run_id)===String(e.run_id),"actual DATA source/run");
 const inv=v["source_inventory.json"];
 need(inv.length===2&&inv.some(x=>x.path.endsWith("/runner.py")&&x.sha256==="cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed")&&inv.some(x=>x.path===".github/workflows/manager85-isolated-data-recovery.yml"&&x.sha256===e.workflow_sha256),"reviewed actual two-file inventory");
 need(old.status==="COMPLETE"&&old.errors.length===0&&old.native_calls===0&&old.new_acceptance===false&&old.original_rows_sha256===ic.original_rows_sha256,"actual old95 recovery");
 const scopes={accepted95:ic.targets,packet87:ic.packet.inventory.map(x=>({...x,path:x.path.slice(7)})),pending804:ic.pending804.files};
 for(const [name,targets] of Object.entries(scopes)){
  const f=old.scopes[name];need(f.expected_files===targets.length&&f.present_files===targets.length&&f.missing.length===0&&f.byte_complete===true&&f.files.length===targets.length,"scope "+name);
  const m=new Map(f.files.map(x=>[x.path,x]));need(m.size===targets.length,"unique scope "+name);
  for(const t of targets){const z=m.get(t.path);need(z&&z.bytes===t.bytes&&z.sha256===t.sha256,"recovered "+name+"/"+t.path);}
 }
 const carrier=old.restore_map.required_carrier_archive,installed=v["compatible_restore_map.json"].original_gate5;
 need(carrier.acquired_record.status==="VERIFIED_SCANNED"&&installed.destination===ic.restore_map.required_carrier_archive.absolute_destination&&installed.bytes===24217736&&installed.sha256==="700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a"&&installed.original_host_survival_claimed===false,"actual Gate5 installation");
 need(runtime.status==="PASS_EXACT_TOOL_BYTES_MATERIALIZED"&&runtime.verified_regular_files===1492&&runtime.verified_symlinks===12&&runtime.native_invocations===0&&runtime.mathematical_acceptance===false,"actual runtime completion");
 need(Object.keys(runtime.files_by_path).length===1492&&Object.keys(runtime.links_by_path).length===12,"runtime inventory");
 for(const t of rc.selection.files){const f=runtime.files_by_path[t.path];need(f&&f.status==="VERIFIED_AT_COMPLETION"&&f.expected.bytes===t.bytes&&f.expected.sha256===t.sha256&&f.copied_sha256===t.sha256,"runtime "+t.path);}
 for(const t of rc.selection.symlinks){const f=runtime.links_by_path[t.path];need(f&&f.status==="VERIFIED_AT_COMPLETION"&&f.target===t.target,"runtime link "+t.path);}
 const rp=fs.find(x=>x.path==="runtime_evidence/materialization-result.json"),jp=fs.find(x=>x.path==="runtime_evidence/materialization-journal.jsonl"),journal=v[jp.path];
 need(journal.at(-1).event==="COMMITTED"&&journal.at(-1).receipt_sha256===rp.sha256&&result.runtime_stage.receipt_sha256===rp.sha256&&result.runtime_stage.journal_sha256===jp.sha256,"runtime committed receipt");

 return {values:v,files:fs,result,old,runtime};
}

function uniformReadinessBindingTemplate(r,seed,c,K,H,canon,need) {
 const hash=s=>H.sha256(H.utf8(s));
 const want=uniformFinalGrantBinding(c,{
  attempt_id:r.attempt_id,controller_sha256:K.CONTROLLER_SHA,
  manifest_sha256:K.ACTIVE_MANIFEST_SHA,reviewed_inactive_manifest_sha256:K.INACTIVE_MANIFEST_SHA,
  independent_review_sha256:null,claim_sha256:hash(canon(seed.task_claim)),
  fresh_census_sha256:r.fresh_census_sha256,
  serialized_handoff_sha256:r.fresh_census.serialized_handoff_sha256
 },H,canon);
 need(canon(want)===canon(r.final_grant_binding_template)&&hash(canon(want))===r.final_grant_binding_template_sha256,"all33 exact Uniform binding-template fields");
 need(want.independent_review_sha256===null&&Object.entries(want).every(([key,value])=>key==="independent_review_sha256"||value!==null),"only executable-review binding slot remains null");
 need(r.activation_granted===false&&r.native_calls===0,"template has not granted native activation");
 return want;
}

function collectUniformStaging(r,need,H) {
 const hash=s=>H.sha256(H.utf8(s)),se=r.actual_staging_evidence;
 const specs=[{"path":"workflow/source-acquisition-result.json","purpose":"Original complete exact source acquisition receipt; workflow metadata only."},{"path":"workflow/uniform-materialization-result.json","schema":"manager85-hosted-uniform-materialization-v1","status":"INACTIVE_EXACT_UNIFORM_PACKET_PREPARED"},{"path":"materialization/assembly-receipt.json","schema":"manager85-new-uniform-inactive-assembly-result-v1","status":"INACTIVE_COMPLETE_CONTROL_PACKET_G1_ACCEPTANCE97_BOUND"},{"path":"materialization/successor-authority-overlay.json","schema":"manager85-uniform-successor-authority-overlay-v1","status":"EXACT_INACTIVE_SUCCESSOR181_AUTHORITY_BOUND_NO_NATIVE"},{"path":"execution/preflight/guard-result.json","schema":"manager85-uniform-hosted-data-guards-v1","status":"PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET","checks":11},{"path":"workflow/uniform-preflight-result.json","schema":"manager85-hosted-uniform-preflight-v1","status":"PASS_EXACT_INACTIVE_GUARDS_AND_BOOLEAN_ONLY_ACTIVE_COPY"}];
 need(se&&se.schema==="manager85-uniform-hosted-staging-evidence-v1","actual Uniform staging schema");
 const names=specs.map(s=>s.path),files=se.files,byPath=new Map(),values={};
 need(Array.isArray(files)&&files.length===6&&new Set(files.map(f=>f.path)).size===6&&files.every(f=>names.includes(f.path)),"six exact complete Uniform staging bodies");
 for(const f of files){
  need(f.encoding==="utf-8"&&typeof f.content==="string"&&H.utf8(f.content).length===f.bytes&&hash(f.content)===f.sha256,"complete Uniform staging body "+f.path);
  byPath.set(f.path,f);values[f.path]=JSON.parse(f.content);
 }
 for(const s of specs)if(s.schema)need(values[s.path].schema===s.schema&&values[s.path].status===s.status,"actual Uniform staging schema and status "+s.path);
 return {evidence:se,files,byPath,values,guardNames:["inactive_authorization","missing_genuine_companion","missing_distinct_uniform_allocation","historical_task_rejected:p196-c4-second-ancestry-and-full-g1-native-2-3-r85","historical_task_rejected:p196-r57-c4-existing-four-consumer-native-verification-r85","historical_task_rejected:p196-r57-wide-b-middle-four-core-verification-r85","historical_task_rejected:p196-r57-wide-b-middle-four-repaired-core-verification-r85","historical_task_rejected:p196-r88-empty-marker-one-joint-and-actual-native-2-2","allocation_scope_mutation:endpoint_count","allocation_scope_mutation:expected_accepted_input_count","allocation_scope_mutation:modules"]};
}

function uniformSuccessorOverlay(c,K,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b);
 const overlayPath="materialization/successor-authority-overlay.json",assemblyPath="materialization/assembly-receipt.json";
 const o=s.values[overlayPath],assembly=s.values[assemblyPath],assemblyFile=s.byPath.get(assemblyPath);
 need(o&&o.schema==="manager85-uniform-successor-authority-overlay-v1"&&o.status==="EXACT_INACTIVE_SUCCESSOR181_AUTHORITY_BOUND_NO_NATIVE","actual distinct successor authority overlay");
 const priorRecord=o.original_preallocation_manifest;
 need(priorRecord&&typeof priorRecord.body==="string"&&H.utf8(priorRecord.body).length===priorRecord.bytes&&priorRecord.bytes===302459&&hash(priorRecord.body)===priorRecord.sha256&&priorRecord.sha256==="2db9828b26361b62ddcdcfe86b8d08a259909b27a1ad87abe1b07b48b903bb15","complete original unallocated97 manifest");
 const before=JSON.parse(priorRecord.body);
 need(canon(before)===priorRecord.body&&before.activation_enabled===false&&Object.values(before.execution_authority).every(v=>v===null)&&before.native_allocation_receipt===null,"original assembly authority remains unallocated");
 need(eq(o.original_assembly_receipt,{bytes:assemblyFile.bytes,sha256:assemblyFile.sha256})&&assembly.controller_sha256==="01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971"&&assembly.manifest_sha256===priorRecord.sha256,"original assembly receipt and original gate remain distinct");
 need(o.original_controller_sha256==="01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971"&&o.original_authority_sha256==="4462e59603a29c119d5ffea482076d337dd9ad6f364a38a12f8fd7c4fd0ad1cf"&&o.controller_sha256===K.CONTROLLER_SHA&&o.authority_sha256===K.AUTHORITY_SHA,"exact historical and current control identities");
 const oldRows=new Map(before.files.map(x=>[x.path,x])),newRows=new Map(c.files.map(x=>[x.path,x]));
 need(oldRows.size===before.files.length&&oldRows.size===183&&newRows.size===c.files.length&&newRows.size===187,"closed original184 and successor188 member inventories");
 const replacementNames=["gate.py","native_authority_adapter.py"];
 const additionNames=["evidence/actual_uniform_allocation.json","history/successor181/allocation7239.json","history/successor181/gate85.py","history/successor181/native_authority_adapter85.py"];
 const preimages={"gate.py":"history/successor181/gate85.py","native_authority_adapter.py":"history/successor181/native_authority_adapter85.py"};
 const expectedReplacements=replacementNames.map(path=>({path,before:oldRows.get(path),after:newRows.get(path),preimage_path:preimages[path]}));
 const expectedAdditions=additionNames.map(path=>newRows.get(path));
 need(eq(o.exact_replacements,expectedReplacements)&&eq(o.exact_additions,expectedAdditions)&&additionNames.every(path=>!oldRows.has(path)&&newRows.has(path)),"exact two control replacements and four recorded additions");
 for(const path of replacementNames){
  const original=oldRows.get(path),saved=newRows.get(preimages[path]);
  need(saved&&saved.bytes===original.bytes&&saved.sha256===original.sha256,"full original control preimage retained "+path);
 }
 const identityFields=["native_task_id","native_owner_agent_number","executor_agent_number","native_fence","native_allocation_event","current_scope_event","priority_order_event"];
 const actualAuthority=Object.fromEntries(identityFields.map(key=>[key,c.execution_authority[key]]));
 need(Object.keys(c.execution_authority).length===11&&["current_claim","final_grant","fresh_census","serialized_handoff"].every(key=>c.execution_authority[key]===null),"four manifest live-authority fields remain explicitly null");
 const historical=newRows.get("history/successor181/allocation7239.json"),actual=newRows.get("evidence/actual_uniform_allocation.json");
 need(historical.bytes===6402&&historical.sha256==="2c52cf51e7fd99754ab5c6f206df93e8d820593068cf35f3c43cb6ea999fedf4"&&o.historical_allocation_sha256===historical.sha256,"historical85 fence1 allocation preserved unchanged");
 need(actual.bytes===16382&&actual.sha256==="1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2"&&eq(o.allocation_record,actual)&&eq(c.native_allocation_receipt,actual)&&eq(o.actual_execution_authority,actualAuthority),"genuine current181 fence3 allocation7425 record");
 const inverse=JSON.parse(canon(c)),inverseRows=new Map(inverse.files.map(x=>[x.path,x]));
 for(const path of additionNames)inverseRows.delete(path);
 for(const path of replacementNames)inverseRows.set(path,oldRows.get(path));
 inverse.files=[...inverseRows.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 inverse.execution_authority=JSON.parse(canon(before.execution_authority));
 inverse.native_allocation_receipt=null;inverse.status=before.status;
 need(canon(inverse)===priorRecord.body,"full current manifest inverse restores exact original assembly manifest");
 const postRaw=canon(c);
 need(eq(o.post_manifest,{bytes:H.utf8(postRaw).length,sha256:hash(postRaw)})&&hash(postRaw)===K.INACTIVE_MANIFEST_SHA&&o.original_closed_member_count===before.files.length+1&&o.new_closed_member_count===c.files.length+1,"actual overlay output manifest and derived member counts");
 need(o.native_calls===0&&o.activation_enabled===false&&o.original_assembly_relabelled===false&&o.full_manifest_inverse_passed===true&&o.changed_member_readbacks_passed===true&&o.unchanged_member_records_preserved===true&&o.all_copy_writes_completed===true&&o.subsequent_current_packet_reader_completed===false,"completed data-only overlay with subsequent reader boundary explicit");
 need(o.native_scope_sha256===K.NATIVE_SCOPE_SHA&&o.accepted_input_count===97&&o.new_module_count===2&&o.endpoint_count===6&&o.accepted_dependencies_rebuilt_or_replayed===false&&o.new_canonical_keys===0&&o.new_proof_acceptance===false&&o.actual_root_grant===null,"overlay preserves mathematical scope and grants no native work");
 return {originalManifest:before,originalManifestBody:priorRecord.body,overlay:o,originalMemberCount:before.files.length+1,currentMemberCount:c.files.length+1};
}

function uniformStagingSemantics(r,e,c,K,identity,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),sha=/^[0-9a-f]{64}$/,eq=(a,b)=>canon(a)===canon(b);
 const names=["workflow/source-acquisition-result.json","workflow/uniform-materialization-result.json","materialization/assembly-receipt.json","execution/preflight/guard-result.json","workflow/uniform-preflight-result.json"];
 const [acq,material,assembly,guard,pre]=names.map(n=>s.values[n]);
 const file=n=>s.byPath.get(n);
 const suffix="/manager85-hosted-uniform-"+String(e.run_id)+"-"+String(e.run_attempt);
 need(typeof r.state_directory==="string"&&r.state_directory.startsWith("/")&&r.state_directory.endsWith(suffix+"/state"),"actual isolated Uniform root");
 const root=r.state_directory.slice(0,-6);
 need(r.packet===root+"/execution/packet"&&material.packet===root+"/materialization/bound/packet"&&pre.active_packet===r.packet&&pre.inactive_packet===material.packet,"actual fresh assembly and active-copy paths");
 const cfg=deriveUniformOperationalConfig(e.source_commit,H,canon);
 need(cfg.sha256===K.TRANSPORT_CONFIG_SHA&&r.transport_config_sha256===cfg.sha256,"exact two-field operational configuration");
 const envelope=(v,expected,label)=>{
  need(v&&typeof v.body==="string"&&H.utf8(v.body).length===v.bytes&&hash(v.body)===v.sha256&&eq(JSON.parse(v.body),expected),label);
 };
 envelope(acq.configuration_template,cfg.template,"complete unchanged disabled configuration template");
 envelope(acq.operational_configuration,cfg.operational,"complete actual operational configuration");
 need(acq.configuration_template.sha256===cfg.template_sha256&&acq.operational_configuration.sha256===cfg.sha256&&eq(acq.configuration_delta,["transport_enabled","future.workflow_source_head"]),"configuration inverse changes only two operational fields");
 const sources=[{"path":"uniform_transport_common.py","git_blob":"aab260985695155d547e87d01940e51bf02a2978","bytes":26964,"sha256":"2b1d326d71a8b945d849e7e02417867d8518c8d47fc586434d3c4a6efbec50f1"},{"path":"uniform_materializer.py","git_blob":"4ff1fb4dd2b0de18025b063e8707c7588a02a6d8","bytes":9817,"sha256":"5b59ed83831b6e9c52288b67d66853a775eea51916a9cf24c6c797a068f1105a"},{"path":"uniform_guard_checks.py","git_blob":"3b388c9a31738ad080e46afcea817802e3ad7be8","bytes":6839,"sha256":"b4180106c2c054724cd7c72d70f38e735f9faf2e71eef28478824d7cef34c1b1"},{"path":"uniform_preflight.py","git_blob":"7ebd3fee9f14b67873f69298fd02066b34f5e798","bytes":7773,"sha256":"d490a5e567e43759ecdff9138c1854007e026be16854d47f846cdef75897a6ba"},{"path":"uniform_grant_bridge.py","git_blob":"0db299c353bb8375eb04a2db6543bba649d62fce","bytes":34756,"sha256":"2d8b3e614eaa3a2dd0d2f98f8038c8067d2944d4b40d52f9ff716df48fe36cea"},{"path":"uniform_terminal_export.py","git_blob":"2de6b70f72246974bc1f039d49960bc5af82658e","bytes":11456,"sha256":"4d8ea49c47e978872aa7bfb4aa0fb1f6a2316457b582f5e0beb171d742abcc9c"},{"path":"uniform_native_outer.py","git_blob":"8489e27751f7c67052198b0f7afa3aeccd768537","bytes":8475,"sha256":"dda3bbf6c87e15f7d6b49160a1642049590fecc8fe3a2bbb0ee6dc22d37def1a"},{"path":"uniform_config.template.json","git_blob":"d64a2481638fe3f9aaaa3fc9f3f032c059262838","bytes":2805,"sha256":"8ed93222bcbe74bd7f2c23cc9c9335d89f16a60e559437e09d0fe0354a6cead4"},{"path":"uniform_protocol.json","git_blob":"44a5d15a8e2a3b49a2e78814b4fda21f141f2c9b","bytes":13717,"sha256":"c95f54e18a17a28317cc965c110bc61b101948e335175a2a5b7f5970c9782e98"},{"path":"assemble_uniform_successor.py","git_blob":"01000788458d97af263bcfce5d3d729236ebf256","bytes":15761,"sha256":"3655ac4bb062c8d5910874705d3aa3f4307d556cc733fcba9aa4d6793d21f859"},{"path":"assembly_bundle.json","git_blob":"c9bf07f6652c928991587057ede195ef0074dcd4","bytes":1634199,"sha256":"89ce19bd6345952d0709879586767319c72dc8b81b27a06eaf993278716adb9c"},{"path":"companion_carrier.json","git_blob":"105a2dff95b535b9a80d7cfcce8dbfd9a6ee70d0","bytes":3955249,"sha256":"a92f731b200a5f64d576df32732032206a5d992c9f7e5cc4aaedac2114e335b3"},{"path":"allocation7239.json","git_blob":"9b963aece76afca39b1eaa5cc16684804d4fb8ce","bytes":6402,"sha256":"2c52cf51e7fd99754ab5c6f206df93e8d820593068cf35f3c43cb6ea999fedf4"},{"path":"independent_source_review.json","git_blob":"d7cfb310b008247d65740e13dbb1cb006414673d","bytes":20569,"sha256":"59368eb660ea25256ab09b8110122a7a84aa0859622e5fe37f544173c52a87aa"},{"path":"independent_status_delta_review.json","git_blob":"b36b6f9a56d4bb891061871449ce7800d4f83754","bytes":12220,"sha256":"9079e08951239df53f463d5b1a0ce696c46cb70790718bbd5c7960da2b3de024"},{"path":"independent_carrier_status_delta_review.json","git_blob":"4069e8499ee35d807f4cd4792d5df5228bcb6cbf","bytes":12586,"sha256":"15def571f2b7883a7f974a8425d5e67ce4dfed88e77f90e9295d7586b4d65f13"},{"path":"uniform_gate181.py","git_blob":"b38a0175088740aec98f390e3e0a096611736800","bytes":30691,"sha256":"b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6"},{"path":"native_authority_adapter181.py","git_blob":"7490d68397cb3f235f3f7469355b3ff0e7996767","bytes":10992,"sha256":"a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67"},{"path":"uniform_successor_authority_overlay.py","git_blob":"6119121007a63570eb6fef3cb91a5d7edce22a30","bytes":11171,"sha256":"a9c97608fbe5e4b17884055b54ac9da165d8f7dc927ff9f4ee07b65a11194ae4"},{"path":"allocation_current.json","git_blob":"3ada10353335c53ca3c171085b92c4274e242caa","bytes":16382,"sha256":"1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2"},{"path":"independent_successor_authority_review.json","git_blob":"4bfe3d522b2216d14348c230cd36ed1785daeb1f","bytes":37384,"sha256":"336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8"}];
 need(acq.schema==="manager85-hosted-uniform-source-acquisition-v1"&&acq.status==="PASS_EXACT_SOURCE_PARSED_NOT_EXECUTED"&&eq(acq.source_expected,sources)&&Array.isArray(acq.requests)&&acq.requests.length===21,"actual exact21 source acquisition");
 need(acq.repository==="taco-jpg/p196-algorithm"&&acq.branch==="research/manager85-isolated-data-recovery"&&acq.run_id===String(e.run_id)&&acq.run_attempt===String(e.run_attempt)&&acq.source_commit===e.source_commit&&acq.bridge_root===root&&acq.native_invocations===0&&acq.native_authorization_granted===false,"source acquisition belongs to this actual run without authorization");
 for(let i=0;i<sources.length;i++){
  const row=acq.requests[i],x=sources[i];
  need(eq(row.expected,x)&&row.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+x.git_blob&&row.status==="EXACT_BYTES_VERIFIED"&&Number.isInteger(row.api_body_bytes)&&row.api_body_bytes>0&&sha.test(row.api_body_sha256),"actual immutable source acquisition "+x.path);
 }
 need(sources.find(x=>x.path==="uniform_grant_bridge.py").sha256===e.bridge_sha256&&sources.find(x=>x.path==="uniform_materializer.py").sha256===K.MATERIALIZER_SHA&&sources.find(x=>x.path==="uniform_preflight.py").sha256===K.PREFLIGHT_SHA&&sources.find(x=>x.path==="uniform_guard_checks.py").sha256===K.GUARD_SHA,"actual reviewed transport source identities");
 need(material.native_calls===0&&material.activation_enabled===false&&material.old_dependency_builds===0&&material.old_dependency_replays===0&&material.original_sources_modified===false&&material.runtime_rehash_calls===0,"materialization invokes no native proof or accepted runtime rebuild");
 need(material.manifest_sha256===K.INACTIVE_MANIFEST_SHA&&material.controller_sha256===K.CONTROLLER_SHA&&material.source_bundle_sha256===K.SOURCE_BUNDLE_SHA&&material.assembly_receipt_sha256===file(names[2]).sha256,"actual materialization exact source and assembly bindings");
 need(material.original95_rows_sha256==="7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4"&&material.accepted_input_count===97&&material.companion_pending===false&&material.accepted_prefix_count===1&&material.separate_allocation_bound===true&&eq(material.actual_uniform_authority,c.execution_authority)&&material.closed_inventory_checked===true,"actual original95 plus genuine G1 pair and distinct allocation");
 need(eq(material.functions_called,["assembler.main(DATA_ONLY)","gate.packet","g1_admission.validate","native_authority.allocation"])&&material.new_module_count===2&&material.endpoint_count===6&&material.new_native_stages_max===6,"only authorized materialization readers and exact2/6 scope");
 need(assembly.activation_enabled===false&&assembly.is_reconstruction_of_missing_original===false&&assembly.uniform_native_task===null&&assembly.uniform_grant===null&&assembly.native_invocations===0&&assembly.runtime_scan===0&&assembly.old_dependency_builds===0&&assembly.old_dependency_replays===0&&assembly.network_calls===0&&assembly.new_uniform_acceptance===false,"original assembly remains inactive DATA only");
 need(assembly.assembled_control_set_complete===true&&assembly.native_ready===false&&assembly.accepted_input_count===97&&assembly.pending_G1_input_count===0&&assembly.expected_total_input_count===97&&assembly.new_module_count===2&&assembly.endpoint_count===6&&assembly.actual_python_data_admission_completed===true&&assembly.missing_original_freeze_reconstructed===false,"actual complete97 assembly and admission");
 const overlay=uniformSuccessorOverlay(c,K,s,H,canon,need);
 const prior=overlay.originalManifest,priorRaw=overlay.originalManifestBody,priorSHA=hash(priorRaw);
 need(material.original_assembly_controller_sha256===assembly.controller_sha256&&material.original_assembly_manifest_sha256===priorSHA&&material.successor_authority_overlay_sha256===file("materialization/successor-authority-overlay.json").sha256&&material.successor_authority_overlay_path===root+"/materialization/successor-authority-overlay.json"&&material.current_packet_data_reader_completed===true,"actual materializer binds unchanged assembly overlay and completed current packet reader");
 const expectedAssembly=[...prior.files,{path:"input-manifest.json",bytes:H.utf8(priorRaw).length,sha256:priorSHA}];
 const sorted=rows=>rows.map(x=>({path:x.path,bytes:x.bytes,sha256:x.sha256})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 need(assembly.manifest_sha256===priorSHA&&assembly.controller_sha256==="01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971"&&assembly.source_bundle_sha256===K.SOURCE_BUNDLE_SHA&&assembly.actual_companion_bundle_sha256===c.future_G1_admission.carrier_sha256,"original preallocation assembly manifest and genuine carrier");
 need(assembly.file_count===overlay.originalMemberCount&&assembly.files.length===overlay.originalMemberCount&&new Set(assembly.files.map(x=>x.path)).size===overlay.originalMemberCount&&eq(sorted(assembly.files),sorted(expectedAssembly)),"complete unchanged original184-member assembly inventory");
 need(guard.guard_program_sha256===K.GUARD_SHA&&guard.controller_sha256===K.CONTROLLER_SHA&&guard.manifest_sha256===K.INACTIVE_MANIFEST_SHA&&guard.config_sha256===cfg.sha256,"actual guard source manifest and operational config");
 need(guard.check_count===11&&guard.failed_checks===0&&Array.isArray(guard.checks)&&guard.checks.length===11&&eq(guard.checks.map(x=>x.name),s.guardNames)&&guard.checks.every(x=>x.passed===true&&typeof x.expected_rejection==="string"&&x.expected_rejection.length>0)&&eq(r.actual_guard_names,s.guardNames),"all11 exact actual negative admission and authority guards passed");
 need(guard.native_calls===0&&eq(guard.native_methods_called,[])&&guard.fake_grant_created===false&&guard.source_files_modified===false&&guard.real_admission_checked===true&&guard.real_allocation_checked===true&&guard.synthetic_mutations_are_only_negative_cases===true&&guard.fresh_public_claim_census_and_grant_still_required===true&&guard.proof_acceptance===null,"actual guards cannot authorize native proof or fabricate acceptance");
 need(pre.native_calls===0&&pre.original_engine_modified===false&&pre.source_edits===false&&pre.activation_granted===false&&pre.fresh_public_grant_still_required===true,"preflight preserves engine and requires future real grant");
 need(pre.controller_sha256===K.CONTROLLER_SHA&&pre.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&pre.active_manifest_sha256===K.ACTIVE_MANIFEST_SHA&&pre.guard_program_sha256===K.GUARD_SHA&&pre.guard_result_sha256===file(names[3]).sha256&&eq(pre.guard_result,guard),"actual standalone and embedded guard receipts agree");
 need(pre.copied_files===overlay.currentMemberCount&&eq(pre.actual_native_task,cfg.operational.future.execution_authority)&&pre.accepted_input_count===97&&pre.new_module_count===2&&pre.endpoint_count===6&&pre.new_native_stages_max===6,"exact successor188-member Boolean-only copy with97/2/6 native scope");
 const child=pre.actual_data_guard_process;
 need(child.kind==="DATA_ONLY_GUARD_PYTHON"&&child.native_calls===0&&child.returncode===0&&child.timeout===false&&child.cleanup==="KILLED_AND_REAPED"&&Number.isFinite(child.started_unix_seconds)&&Number.isFinite(child.finished_unix_seconds)&&child.finished_unix_seconds>=child.started_unix_seconds&&Number.isFinite(child.wall_seconds)&&child.wall_seconds>=0,"actual guard Python exit and cleanup");
 const argv=child.command;
 need(Array.isArray(argv)&&argv.length===14&&typeof argv[0]==="string"&&argv[0].startsWith("/")&&eq(argv,[argv[0],"-I","-B",root+"/uniform_guard_checks.py","--packet",material.packet,"--config",root+"/uniform_config.json","--expected-config",cfg.sha256,"--expected-manifest",K.INACTIVE_MANIFEST_SHA,"--receipt",root+"/execution/preflight/guard-result.json"]),"complete original DATA guard argv without native invocation");
 const selected=r.selected_complete_successor_evidence;
 need(selected.schema==="manager85-hosted-uniform-selected-complete-source-evidence-v1"&&eq(selected.actual_hosted_run,r.actual_hosted_run)&&selected.accepted_input_count===97&&selected.new_module_count===2&&selected.endpoint_count===6&&selected.new_native_stages_max===6&&selected.assembly_bundle_sha256===K.SOURCE_BUNDLE_SHA&&selected.native_engine_changed===false&&selected.accepted_dependencies_rebuilt_or_replayed===false,"complete successor source evidence belongs to this run and scope");
 const rows=selected.files;
 need(Array.isArray(rows)&&rows.length===13&&new Set(rows.map(x=>x.path)).size===13,"thirteen complete selected successor source bodies");
 for(const f of rows)need(f.encoding==="utf-8"&&typeof f.content==="string"&&H.utf8(f.content).length===f.bytes&&hash(f.content)===f.sha256,"literal successor source identity "+f.path);
 const expectedFiles=[
  {path:r.packet+"/gate.py",sha256:K.CONTROLLER_SHA,bytes:c.files.find(x=>x.path==="gate.py").bytes},
  {path:r.packet+"/input-manifest.json",sha256:K.ACTIVE_MANIFEST_SHA,bytes:H.utf8(canon({...c,activation_enabled:true})).length},
  {path:root+"/independent_source_review.json",sha256:K.SOURCE_REVIEW_SHA,bytes:r.independent_source_review.bytes},
  {path:root+"/independent_status_delta_review.json",sha256:K.SOURCE_DELTA_REVIEW_SHA,bytes:r.independent_status_delta_review.bytes},
  {path:root+"/independent_carrier_status_delta_review.json",sha256:K.CARRIER_STATUS_REVIEW_SHA,bytes:r.independent_carrier_status_delta_review.bytes},
  {path:root+"/independent_successor_authority_review.json",sha256:K.SUCCESSOR_AUTHORITY_REVIEW_SHA,bytes:r.independent_successor_authority_review.bytes},
  {path:root+"/workflow/uniform-preflight-result.json",sha256:file(names[4]).sha256,bytes:file(names[4]).bytes}
 ];
 for(const t of c.targets)expectedFiles.push({path:r.packet+"/"+t.packet_source_path,sha256:t.source_sha256,bytes:t.source_bytes},{path:r.packet+"/"+t.audit_path,sha256:t.audit_sha256,bytes:t.audit_bytes});
 for(const role of ["handoff","independent_review"]){const x=c.future_G1_admission[role];expectedFiles.push({path:r.packet+"/"+c.future_G1_admission.directory+"/"+x.path,sha256:x.sha256,bytes:x.bytes});}
 need(eq(sorted(rows),sorted(expectedFiles)),"full target source/audit and genuine companion evidence byte bindings");
 const body=path=>rows.find(x=>x.path===path).content;
 need(body(r.packet+"/input-manifest.json")===canon({...c,activation_enabled:true})&&body(root+"/independent_source_review.json")===r.independent_source_review.body&&body(root+"/independent_status_delta_review.json")===r.independent_status_delta_review.body&&body(root+"/independent_carrier_status_delta_review.json")===r.independent_carrier_status_delta_review.body&&body(root+"/independent_successor_authority_review.json")===r.independent_successor_authority_review.body&&body(root+"/workflow/uniform-preflight-result.json")===file(names[4]).content,"same active manifest original reviews and preflight bodies");
}

function finishUniformReadiness(raw,r,c,K,views,checks,H,canon,now,need) {
 const hash=s=>H.sha256(H.utf8(s));
 const readinessSHA=hash(raw);
 need(views.validated===true&&views.sourceReview.blockers.length===0&&views.sourceReview.executable_guard_checks_completed===false,"actual staging validated and source review unchanged");
 const b=r.final_grant_binding_template;
 const review={
  schema:"manager85-uniform-hosted-executable-guard-review-v1",
  status:"PASS_ACTUAL_UNIFORM_HOSTED_EXECUTABLE_GUARDS",
  controller_sha256:K.CONTROLLER_SHA,manifest_sha256:K.INACTIVE_MANIFEST_SHA,active_manifest_sha256:K.ACTIVE_MANIFEST_SHA,
  source_review_sha256:K.SOURCE_REVIEW_SHA,status_delta_review_sha256:K.SOURCE_DELTA_REVIEW_SHA,
  carrier_status_delta_review_sha256:K.CARRIER_STATUS_REVIEW_SHA,successor_authority_review_sha256:K.SUCCESSOR_AUTHORITY_REVIEW_SHA,
  source_review_status:views.sourceReview.status,source_review_mutated:false,
  executable_guard_checks_completed:true,blockers:[],
  actual_hosted_run:views.compactRun,attempt_id:r.attempt_id,
  readiness_sha256:readinessSHA,fresh_census_sha256:r.fresh_census_sha256,
  observed_at_unix_seconds:now,actual_readiness_check_count:checks.length+1,
  guard_program_sha256:K.GUARD_SHA,guard_names:views.guardNames,
  staging_records:views.stagingFiles.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256})),
  actual_data_evidence:r.selected_complete_data_evidence.files.map(f=>({path:f.path,bytes:f.bytes,sha256:f.sha256})),
  accepted_input_count:97,new_module_count:2,endpoint_count:6,new_native_stages_max:6,
  original95_rows_sha256:"7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4",
  accepted_prefix_handoff_sha256:"c834fb117d5ca8e7ab7e1a42f86d75903d8b9c9b6e378082a822e8d4e66ffee7",
  accepted_companion_handoff_sha256:"abf7a3f7fd492f54c171697b47f1d79b2d6c465039eb803f6ff7a04a98cf560b",
  native_calls:0,new_accepted_modules:0,new_accepted_endpoints:0,
  invocation:"Root JavaScript validation of complete original hosted DATA and executable guard receipts",proof_acceptance:false
 };
 const reviewRaw=canon(review),reviewSHA=hash(reviewRaw);
 const binding={...b,independent_review_sha256:reviewSHA};
 need(Object.keys(binding).length===33&&Object.keys(b).length===33&&Object.keys(b).every(k=>k==="independent_review_sha256"||canon(binding[k])===canon(b[k])),"resolve only independent executable-review slot");
 const bindingSHA=hash(canon(binding));
 return {
  status:"PASS_ACTUAL_UNIFORM_READINESS_METADATA_NO_NEW_PROOF",check_count:checks.length,checks,
  readiness_sha256:readinessSHA,
  independent_executable_review:review,
  independent_executable_review_body:reviewRaw,
  independent_executable_review_sha256:reviewSHA,
  final_grant_binding:binding,final_grant_binding_sha256:bindingSHA,
  attempt_id:r.attempt_id,deadline_unix_seconds:r.deadline_unix_seconds,seconds_remaining:r.deadline_unix_seconds-now,
  native_calls:0,new_accepted_modules:0,new_accepted_endpoints:0,
  data_values:views.dataValues,successor_values:views.stagingValues
 };
}

function validateUniformHostedReadiness(raw,e,seedRaw,c,K,ic,rc,H,canon,now) {
 const checks=[];
 function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw Error("Uniform readiness rejected: "+name);}
 uniformExpectedConfiguration(e,K,need);
 const r=JSON.parse(raw);
 uniformManifestScope(c,K,H,canon,need);
 const identity=uniformReadinessIdentity(r,e,seedRaw,c,K,H,canon,now,need);
 const reviews=uniformSourceReviews(r,K,H,need);
 const data=uniformOriginalData(r,e,ic,rc,H,canon,need);
 need(String(data.result.source_context.run_attempt)===String(e.run_attempt),"actual DATA source attempt");
 need(data.result.unchanged_gate_data_checks.status==="PASS_ORIGINAL_PACKET_AND_RUNTIME_READERS_ONLY"&&data.result.unchanged_gate_data_checks.accepted_import_count===95&&canon(data.result.unchanged_gate_data_checks.functions_called)===canon(["packet","runtime"]),"DATA retains exact original95 reader semantics");
 const expectedScope={accepted_original_inputs:95,accepted_prefix_inputs:1,required_companion_inputs:1,accepted_input_count:97,new_module_count:2,endpoint_count:6,new_native_stages_max:6,old_dependency_builds:0,old_dependency_replays:0};
 need(canon(r.remaining_native_scope)===canon(expectedScope),"exact97 Uniform scope and no old native repetition");
 uniformReadinessBindingTemplate(r,identity.seed,c,K,H,canon,need);
 const staging=collectUniformStaging(r,need,H);
 uniformStagingSemantics(r,e,c,K,identity,staging,H,canon,need);
 const views={validated:true,...reviews,compactRun:identity.compactRun,guardNames:staging.guardNames,stagingFiles:staging.files,dataValues:data.values,stagingValues:staging.values};
 return finishUniformReadiness(raw,r,c,K,views,checks,H,canon,now,need);
}
