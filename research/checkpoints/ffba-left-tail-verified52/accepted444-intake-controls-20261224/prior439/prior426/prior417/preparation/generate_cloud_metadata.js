
const lib=Function(load("environmentRecoverySha256Source")+";return {sha256,utf8};")();
const pin=s=>({bytes:lib.utf8(s).length,sha256:lib.sha256(s)});
const sorted=x=>Array.isArray(x)?x.map(sorted):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x);
const E=x=>JSON.stringify(sorted(x),null,2)+"\n";
const manifest=JSON.parse(load("accepted417Fetched_completion27-source-20261224/manifest.json").structuredContent.content);
const gate=load("completion27OriginalGate"),receipts=load("completion27OriginalReceiptMap");
const coreText=load("accepted417CoreText"),core=JSON.parse(coreText);
const member=p=>{const mark="/p196_exact394_completion27/";if(!p.includes(mark))throw Error("unexpected actual path");return p.split(mark)[1];};
const additions=[];
for(let i=0;i<manifest.targets.length;i++){
 const row=manifest.targets[i],r=gate.targets[i];if(row.module!==r.module||row.source_sha256!==r.source_sha256||E(row.endpoints)!==E(r.endpoints))throw Error("actual target mismatch");
 if(r.status!=="PASSED")continue;
 const rp=member(r.builder_receipt),rr=receipts[rp];if(pin(rr.raw).sha256!==r.builder_receipt_sha256||rr.json.passed!==true||rr.json.olean_sha256!==r.object_sha256||rr.json.steps.some(s=>s.exit_code!==0))throw Error("original acceptance mismatch");
 const a=r.imported_endpoint_audit;if(a.exit_code!==0)throw Error("audit failed");
 additions.push({...Object.fromEntries(["module","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,row[k]])),object_sha256:r.object_sha256,receipt_member:rp,receipt_sha256:r.builder_receipt_sha256,imported_audit_source_member:member(a.command[a.command.length-1]),imported_audit_log_member:member(a.log),imported_audit_log_sha256:a.log_sha256});
}
if(additions.length!==23||additions.reduce((n,r)=>n+r.endpoints.length,0)!==48)throw Error("acceptance partition differs");
const fields=["module","source_sha256","object_sha256","imports"];
if(E(core.pairs.slice(394))!==E(additions.map(r=>Object.fromEntries(fields.map(k=>[k,r[k]])))))throw Error("core additions differ");
const prefix="research/checkpoints/ffba-left-tail-verified52/";
const priorPrefix=prefix+"accepted394-intake-controls-20261224/";
const prior=Object.fromEntries(load("accepted417Prior394PublicationRows").map(r=>[r.path.slice(priorPrefix.length),{bytes:r.bytes,sha256:r.sha256}]));
if(Object.keys(prior).length!==515||prior["intake_reuse394.py"].sha256!=="e93d59dfdbf9fc3c283cd80262fd15ad84f08dcfae3a054d2ba19df36252daa7")throw Error("prior inputs differ");
const supp={},records=[];
for(const r of load("completion27Supplemental42Packet").records){
 if(r.exact!==true||E(pin(r.text))!==E({bytes:r.bytes,sha256:r.sha256}))throw Error("supplemental byte mismatch");
 const rel=r.path.slice(prefix.length);supp["supplemental_git_evidence/"+rel]={bytes:r.bytes,sha256:r.sha256};
 records.push({...Object.fromEntries(["path","sha256","bytes","git_blob_sha","commit","evidence_origin"].map(k=>[k,r[k]])),relative_path:rel,byte_binding:"EXACT_IMMUTABLE_GIT_READBACK_SEPARATE_FROM_ORIGINAL_ZIP"});
}
const origin={schema:"p196-completion27-supplemental-git-activation-evidence/v1",status:"EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT",original_artifact_id:17825720970,original_artifact_sha256:"23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4",records_count:42,records,original_artifact_members_modified:false};
store("accepted417SupplementalOriginText",E(origin));supp["supplemental_git_evidence/origin.json"]=pin(E(origin));
const staticPin=load("completion27RecoveredHostedStaticLogPin");
const bindings={schema:"p196-completion27-original-byte-bindings/v1",status:"VERIFIED_ORIGINAL_INDIVIDUAL_PASSES_ONLY",accepted394_core_sha256:prior["accepted394_core.json"].sha256,accepted417_core_sha256:pin(coreText).sha256,artifact_id:17825720970,artifact_bytes:302139741,artifact_sha256:origin.original_artifact_sha256,run:51725989712,job:159903643805,source_commit:"3fb694b56e9be4da66997ac0101216a537a6b74a",gate_sha256:"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020",plan_sha256:"4a655a5810f3379e0cc54696e7650835fdba11efc162989e58e3a89eef6e6409",intake_sha256:receipts["intake.json"].sha256,prepare_sha256:receipts["prepare_status.json"].sha256,hosted_static_validation_sha256:receipts["static_review_validation.json"].sha256,hosted_static_validation_log_sha256:staticPin.sha256,prior_accepted_pairs_verified:394,accepted_new_modules:additions,failed_modules:gate.failed_modules,blocked_modules:gate.blocked_modules,original_controls_file_count:18,published_source_file_count:129,published_peer_review_files:42,supplemental_peer_review_files:36,supplemental_other_git_files:6,native_intake_executed:false,proof_invocations:0,queries:0,root_original_review_sha256:"cf0f6585a9b1e4035550d8b9d039f901b2e625c551c1ce125df30bcb669e0472",metadata_transport:{current_context:"CLOUD_TEXT_METADATA_NATIVE_WORKSPACE_OFFLINE",original_acceptance:"ROOT_INDEPENDENT_SAME_ORIGINAL_ZIP_VALIDATION_ALREADY_PASSED",current_static_log:"EXACT_SINGLE_TEE_STDOUT_LINE_RECOVERED_FROM_ORIGINAL_JOB_LOG; ZIP_READBACK_PENDING",plan_and_accepted_manifest:"RECORDED_EXACT_SHA256_AND_LENGTH_ONLY; BYTES_MUST_BE_READ_FROM_ORIGINAL_ARCHIVE",native_metadata_fixture_execution:"NOT_EXECUTED"}};
store("accepted417OriginalBindingsText",E(bindings));
const files={};
const alias=(name,mem,p)=>{if(name in files)throw Error("duplicate alias");files[name]={member:mem,bytes:p.bytes,sha256:p.sha256};};
alias("plan.json","plan.json",{bytes:622137,sha256:bindings.plan_sha256});
alias("gate_receipt.json","new_target_gate/receipt.json",pin(receipts["new_target_gate/receipt.json"].raw));
for(const name of ["intake.json","prepare_status.json","reuse_prepare_status.json"])alias(name,name,pin(receipts[name].raw));
alias("accepted394.json","accepted394.json",{bytes:542345,sha256:receipts["intake.json"].json.accepted_manifest_sha256});
for(const [name,key,mem] of [["target_manifest.json","completion27-source-20261224/manifest.json","evidence/target_manifest.json"],["registry.json","new_registry","evidence/registry.json"]])alias(name,mem,pin(load("accepted417Fetched_"+key).structuredContent.content));
alias("actual_hosted_static_validation.json","static_review_validation.json",pin(receipts["static_review_validation.json"].raw));
alias("actual_hosted_static_validation.log","static_review_validation.log",staticPin);
alias("original_trusted_build.py","trusted_build.py",{bytes:4435,sha256:"28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"});
const cmap={"completion27_runner.py":"original_controller.py","workflow.yml.txt":"original_workflow.yml","control_manifest.json":"original_control_manifest.json","validate_static.py":"original_hosted_validator.py","source_interface_review.json":"source_interface_review.json","source_tree_binding.json":"source_tree_binding.json","intake_independent_review.json":"intake_independent_review.json","baseline_completion13_runner.py":"original_baseline_controller.py","static_validation.json":"original_client_static_validation.json"};
const current=load("completion27PeerActualTree").files,hosted=prefix+"completion27-hosted-20261224/";
for(const r of current){let rel;if(r.path.startsWith(hosted))rel=r.path.slice(hosted.length);else if(r.path===".github/workflows/ffba-completion27.yml")rel="workflow.yml.txt";else continue;alias(cmap[rel]||"control_publication/"+rel,"published_controls/"+rel,r);}
for(const r of load("completion27SourceBinding").actual_tree_file_readbacks){const rel=r.path.slice((prefix+"completion27-source-20261224/").length);alias("source_publication/"+rel,"published_sources/"+rel,{bytes:r.utf8_bytes,sha256:r.source_sha256});}
const roots=manifest.targets.map(r=>r.module).filter(m=>!new Set(manifest.targets.flatMap(r=>r.imports)).has(m)).sort();
const cohort={label:"completion27",registry_key:"Completion27",new_modules:28,new_endpoints:56,passed:gate.targets.filter(r=>r.status==="PASSED").map(r=>r.module),passed_endpoints:48,failed:gate.failed_modules,blocked:gate.blocked_modules,files};
const config={schema:"p196-exact417-original-cohort-bindings/v1",artifact:{id:17825720970,bytes:302139741,sha256:origin.original_artifact_sha256},run:51725989712,job:159903643805,source_commit:bindings.source_commit,core417_sha256:pin(coreText).sha256,core394_sha256:prior["accepted394_core.json"].sha256,prior394_adapter_sha256:prior["intake_reuse394.py"].sha256,preserved_original_bindings_sha256:pin(E(bindings)).sha256,prior394_files:prior,prior_history_members:load("accepted417PriorHistoryPins"),cohort,supplemental_git_files:supp,supplemental_origin:"supplemental_git_evidence/origin.json",supplemental_wrapper_review:"supplemental_git_evidence/completion27-peer-review-20261224/review.json",new_registry_roots:roots};
if(Object.keys(files).length!==158||roots.length!==6||Object.keys(supp).length!==43||gate.failed_modules.length!==2||gate.blocked_modules.length!==3)throw Error("new metadata scope differs");
store("accepted417ConfigText",E(config));store("accepted417Config",config);
store("accepted417CloudMetadataPins",{core:pin(coreText),bindings:pin(E(bindings)),config:pin(E(config)),origin:pin(E(origin)),prior_files:515,prior_history:3151,current_aliases:158,supplemental_files:43,actual_original_git_records:42,fixture_files_expected:3151+158+147,proof_calls:0,adapter_imports:0,native_runtime_metadata_validation:"PENDING"});
text(load("accepted417CloudMetadataPins"));
