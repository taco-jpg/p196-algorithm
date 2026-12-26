function verifyActual623Admission(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),key="Prefix623StreamRecovery",r=load(key+"Receipt"),b=load(key+"RecoveredMetadataBodies"),pins=load(key+"RecoveredMetadataPins"),plan=JSON.parse(b["prefix_intake/source_pins.json"]),outer=JSON.parse(b["prefix_intake/outer_files.json"]),pack=JSON.parse(b["packed/PACK_RECEIPT.json"]),started=JSON.parse(b["packed/PACK_STARTED.json"]),rec=load("Prefix623ObservedIntakeReceipt"),map=load("Prefix623ObservedMap"),root=load("AcceptedPhase8Root"),prior=load("Prefix623PartialRecordAudit"),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(name,ok){checks.push({name,ok:!!ok});if(!ok)throw Error(name);}
 function originalMember(name,pin){const f=r.files.find(x=>x.path.endsWith("/original_output/"+name));ck("Exact recovered original member "+name,!!f&&f.git_blob_sha===pin.git_blob&&f.sha256===pin.sha256&&f.bytes===pin.bytes);}
 ck("Successful exact first recovery",r.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&r.publisher_commit===load(key+"ExecutionCommit")&&r.publisher_run===52004339335&&r.original_api_calls===0&&r.proof_calls===0&&r.intake_calls===0);
 ck("Full305 output unchanged outside reviewed scope",load(key+"OutputWholeOverlayVerification").files===305&&load(key+"OutputWholeOverlayVerification").checks.length===1343);
 ck("Prior635-check complete original-map comparison reused",prior.checks.length===635&&prior.checks.every(x=>x.ok===true||x.pass===true)&&prior.new_mathematical_acceptance===0);
 originalMember("prefix_intake/modules.json",load("Prefix623ObservedMapPin"));originalMember("prefix_intake/intake_receipt.json",load("Prefix623ObservedIntakeReceiptPin"));
 for(const name of Object.keys(pins))originalMember(name,pins[name]);
 ck("Whole map actual623",Object.keys(map).length===623&&G.textPin(load("Prefix623ObservedMapText")).git_blob===load("Prefix623ObservedMapPin").git_blob);
 ck("Actual source plan exactly original receipt artifact",eq(plan.transport_artifact,rec.artifact));
 ck("Actual source plan digest",pins["prefix_intake/source_pins.json"].sha256===rec.source_plan_sha256);
 ck("Actual outer ledger digest",pins["prefix_intake/outer_files.json"].sha256===rec.outer_files_sha256);
 ck("Actual unchanged intake engine",plan.intake_sha256==="ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2");
 ck("Exact metadata-only intake status",rec.status==="EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"&&rec.compilers_invoked===0&&rec.checkers_invoked===0&&rec.graph_queries_invoked===0&&rec.new_mathematical_results_in_this_intake===0);
 ck("Exactly one target plus622 originals",rec.pairs===623&&rec.accepted_target_count===1&&rec.reused_existing_pair_count===622&&rec.all_original_bytes_unchanged===true);
 const mod="P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",newRecord=map[mod],t=plan.transport_artifact;
 ck("Only previously accepted Phase8 added",eq(t.accepted_target_order,[mod])&&Object.keys(t.accepted_targets).length===1&&t.accepted_pair_count===623);
 ck("Previous actual Phase8 strict acceptance reused",root.status==="ORIGINAL_PHASE8_ONE_MODULE_FOUR_ENDPOINTS_ACCEPTED_BATCH_REMAINS_FAILED"&&root.accepted.module===mod&&root.accepted.source_and_object_unchanged&&root.accepted.strict_and_replayed_object_identical);
 ck("Exact source and object hashes",newRecord.source_sha256===root.accepted.source.sha256&&newRecord.object_sha256===root.accepted.original_object_sha256);
 ck("All four accepted endpoint names",eq(newRecord.endpoints,root.accepted.endpoints));
 ck("Native source commit/tree exact",t.source_commit===root.original_native.source_commit&&t.source_tree===root.original_native.source_tree);
 ck("Actual original master and target receipt",t.execution_sha256===root.accepted.original_master.sha256&&t.accepted_targets[mod].receipt_sha256===root.accepted.original_target_receipt.sha256);
 ck("Original failed batch classification retained",t.master_status==="failed"&&rec.parent_master_status==="failed");
 ck("Exact baseline622 map",t.baseline_pair_count===622&&t.baseline_modules_sha256===load("Actual622MapPin").sha256&&t.baseline_modules_sha256===root.reused_input.modules_sha256);
 ck("Exact baseline622 receipts",t.baseline_intake_receipt_sha256===root.reused_input.intake_receipt_sha256&&t.baseline_source_plan_sha256===root.reused_input.source_plan_sha256);
 ck("Pinned runtime exactly prior strict acceptance",plan.runtime.compiler_sha256===root.verification.compiler_sha256&&plan.runtime.checker_sha256===root.verification.checker_sha256&&plan.runtime.lean_release==="leanprover/lean4:v4.19.0");
 ck("Native resource caps unchanged",plan.limits.address_space_bytes===8589934592&&plan.limits.proof_action_cpu_seconds===1200&&plan.limits.proof_action_wall_seconds===1210&&plan.limits.cpu_affinity_count===1&&plan.limits.threads===1);
 for(const[path,hash,bytes]of[
 ["gate/execution.json",root.accepted.original_master.sha256,root.accepted.original_master.bytes],
 ["gate/accepted_input_modules.json",load("Actual622MapPin").sha256,load("Actual622MapPin").bytes],
 ["gate/payload/sources/P196/NeutralNineCap/EightBulkPhaseEightSuffixRestriction.lean",root.accepted.source.sha256,root.accepted.source.bytes],
 ["gate/payload/lib/P196/NeutralNineCap/EightBulkPhaseEightSuffixRestriction.olean",root.accepted.original_object_sha256,root.accepted.original_object_bytes]
 ])ck("Closed outer original binding "+path,outer[path]?.sha256===hash&&outer[path]?.bytes===bytes);
 const accepted={intake_receipt_sha256:load("Prefix623ObservedIntakeReceiptPin").sha256,modules_sha256:load("Prefix623ObservedMapPin").sha256,pairs:623,source_plan_sha256:pins["prefix_intake/source_pins.json"].sha256};
 ck("Pack actual accepted contract",eq(pack.accepted_input,accepted)&&eq(started.input_contract,accepted));
 ck("Unchanged exact packer",pack.status==="EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS"&&pack.producer_sha256==="3079023f6bcc93b49dab83477d1e39ad0f3c7675d427db71e58653a9494f12b8"&&pack.proof_or_intake_invocations===0&&pack.original_source_unchanged&&pack.original_receipts_rewritten===false&&pack.base_archive_modified===false);
 const large=r.large_original_members;
 for(const[name,hash,bytes,count]of[
 ["packed/INVENTORY.json",pack.inventory_sha256,41999213,11],
 ["packed/MANIFEST.json",pack.delta_manifest_sha256,pack.delta_manifest_bytes,11],
 ["packed/intake_delta_content.zip",pack.delta_archive_sha256,pack.delta_archive_bytes,58]
 ]){const m=large.find(x=>x.original_member===name);ck("Complete opaque original member "+name,!!m&&m.original_member_sha256===hash&&m.original_member_bytes===bytes&&m.parts.length===count&&m.parts.reduce((a,p)=>a+p.bytes,0)===bytes&&m.inner_archive_expanded===false&&m.recompression===false);let off=0;for(const part of m.parts){const f=r.files.find(x=>x.path===part.path);ck("Rooted opaque member slice "+part.path,!!f&&part.offset===off&&f.bytes===part.bytes&&f.sha256===part.sha256&&f.git_blob_sha===part.git_blob_sha);off+=part.bytes;}}
 ck("Large metadata started and completed identity",started.inventory_sha256===pack.inventory_sha256&&started.manifest_sha256===pack.delta_manifest_sha256);
 return {schema:"e8-root-actual623-original-intake-admission-verification-v1",status:"ACTUAL623_ORIGINAL622_PLUS_PREVIOUSLY_ACCEPTED_PHASE8_ADMITTED",checks,original622_record_checks_reused:635,full_output_checks:1343,source_plan:pins["prefix_intake/source_pins.json"],modules:load("Prefix623ObservedMapPin"),intake_receipt:load("Prefix623ObservedIntakeReceiptPin"),outer_files:pins["prefix_intake/outer_files.json"],pack_receipt:pins["packed/PACK_RECEIPT.json"],old_record_mutations:0,new_record_count:1,new_theorems:0,new_compiler_calls:0,new_replays:0,new_intake_calls:0,available_input_pairs:623,frozen_pending_consumers_remain_on_their_reviewed622_plans:true,P196:"UNDECIDED"};
}
