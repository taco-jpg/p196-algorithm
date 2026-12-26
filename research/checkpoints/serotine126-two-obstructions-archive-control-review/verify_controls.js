
function verify(inputs, H, pythonRegions) {
  const files=inputs.files, checks=[];
  const json=n=>JSON.parse(files[n].text);
  const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const pinOK=(raw,p)=>{const h=H.pin(raw);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
  const basename=p=>p.slice(p.lastIndexOf("/")+1);
  const sorted=x=>[...x].sort();
  const sameSet=(a,b)=>eq(sorted(a),sorted(b));
  const core="fd757d056bef86e42375a2a8eb0ad15167acb0af";
  const final="f9a098f5e699cf4ab61106df5d24e64eafddef7b";
  const prefix="research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-two-obstructions-original";
  const controller=files["archive_original.py"].text, workflow=files["research-serotine95-two-obstructions-original-archive.yml.txt"].text;
  const oldController=files["baseline/archive_original.py"].text;
  const d=json("CONTROL_DELTA.json"), fb=json("FUNCTION_BINDINGS.json"), contract=json("final/CONTROL_REVIEW_CONTRACT.json");
  const request=json("REQUEST.json"), storage=json("STORAGE_CONTRACT.json"), prep=json("PREPARATION.json"), original=json("ORIGINAL_BINDINGS.json"), intake=json("INTAKE_ROUTE.json");
  const authority=json("saved_acceptance"), originalInput=json("saved_transcript_input"), bound=json("MEMBER_BOUND.json"), bindings=json("EXECUTED_BASELINE_BINDINGS.json");

  for(const [name,item] of Object.entries(files)) check("input.bytes."+name,pinOK(item.text,item.pin));
  check("delta.counts",eq(d.delta_counts,{controller:17,hook:1,workflow:5}));
  const expectedCounts={controller:17,hook:1,workflow:5};
  for(const part of d.text_deltas){
    const oldKey="baseline/"+basename(part.baseline_path), newKey=basename(part.current_path);
    let before=files[oldKey].text, current=files[newKey].text, working=before;
    check("delta."+part.role+".pins",pinOK(before,part.before)&&pinOK(current,part.after));
    check("delta."+part.role+".substitution_count",part.substitutions.length===expectedCounts[part.role]);
    for(const s of part.substitutions){
      const n=working.split(s.before).length-1;
      check("delta."+part.role+".forward."+s.label,n===s.count&&s.before!==s.after);
      working=working.split(s.before).join(s.after);
    }
    check("delta."+part.role+".complete_forward",working===current);
    for(const s of [...part.substitutions].reverse()){
      const n=working.split(s.after).length-1;
      check("delta."+part.role+".inverse."+s.label,n===s.count);
      working=working.split(s.after).join(s.before);
    }
    check("delta."+part.role+".complete_inverse",working===before);
  }
  check("delta.metadata_frame_count",d.metadata_frames.length===4);
  for(const f of d.metadata_frames){
    check("delta.metadata."+f.path+".baseline",f.before===files["baseline/"+f.path].text&&pinOK(f.before,f.before_pin));
    check("delta.metadata."+f.path+".current",f.after===files[f.path].text&&pinOK(f.after,f.after_pin));
    check("delta.metadata."+f.path+".complete_inverse",f.complete_raw_forward_inverse===true&&f.after.replace(f.after,f.before)===files["baseline/"+f.path].text);
  }

  const oldRegions=pythonRegions(oldController),newRegions=pythonRegions(controller),oldMap=Object.fromEntries(oldRegions.map(x=>[x.name,x])),newMap=Object.fromEntries(newRegions.map(x=>[x.name,x]));
  check("regions.inventory",oldRegions.length===35&&newRegions.length===35&&sameSet(oldRegions.map(x=>x.name),newRegions.map(x=>x.name)));
  check("regions.callables",newRegions.filter(x=>x.kind==="def").length===32&&fb.callable_count===32);
  const changed=[];
  for(const b of fb.regions){
    const old=oldMap[b.name],cur=newMap[b.name],identical=old.body===cur.body;
    check("region."+b.name+".whole_body_pins",pinOK(old.body,b.before)&&pinOK(cur.body,b.after));
    check("region."+b.name+".identity_flag",identical===b.byte_identical&&old.kind===b.kind&&cur.kind===b.kind);
    if(cur.kind==="def"&&!identical)changed.push(b.name);
  }
  check("regions.25_unchanged",newRegions.filter(x=>x.kind==="def"&&x.body===oldMap[x.name].body).length===25);
  check("regions.seven_literal_changed",sameSet(changed,["validate_request","Export.__init__","Export.original_metadata","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"])&&sameSet(changed,fb.changed_callable_names));
  const oldHook=Object.fromEntries(pythonRegions(files["baseline/expected_head_hook.py"].text).map(x=>[x.name,x]));
  const newHook=Object.fromEntries(pythonRegions(files["expected_head_hook.py"].text).map(x=>[x.name,x]));
  for(const b of fb.hook_functions)check("hook."+b.name+".exact",oldHook[b.name].body===newHook[b.name].body&&pinOK(newHook[b.name].body,b.after)&&pinOK(oldHook[b.name].body,b.before));

  check("contract.schema_and_status",contract.required_report_schema==="p196-independent-original-archive-control-review-v1"&&contract.required_report_status==="PASS");
  check("contract.current_core",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_report_reviewed_commit===core);
  check("contract.eight_roles",Object.keys(contract.input_roles).length===8);
  for(const [name,role]of Object.entries(contract.input_roles))check("contract.role."+name,role.commit===core&&role.path===prefix+"/"+name&&pinOK(files[name].text,role)&&role.git_blob===role.git_blob_sha1);
  const binding=json("final/CORE_BINDING_DELTA.json"),beforeContract=json("CONTROL_REVIEW_CONTRACT.json");
  const reduced=JSON.parse(JSON.stringify(contract));reduced.reviewed_commit=null;reduced.source_snapshot=null;reduced.required_report_reviewed_commit=null;for(const r of Object.values(reduced.input_roles))r.commit=null;
  check("contract.exact_eleven_field_binding",binding.changes.length===11&&binding.changes.every(x=>x.before===null&&x.after===core)&&eq(reduced,beforeContract));
  check("contract.complete_raw_binding_inverse",binding.frames.length===1&&binding.frames[0].before===files["CONTROL_REVIEW_CONTRACT.json"].text&&binding.frames[0].after===files["final/CONTROL_REVIEW_CONTRACT.json"].text&&pinOK(binding.frames[0].before,binding.frames[0].before_pin)&&pinOK(binding.frames[0].after,binding.frames[0].after_pin));
  check("publication.core_to_binding_only_three_documents",eq(inputs.coreToBinding.files.map(x=>({path:x.filename,status:x.status})),[
    {path:prefix+"/CONTROL_REVIEW_CONTRACT.json",status:"modified"},
    {path:prefix+"/CORE_BINDING_DELTA.json",status:"added"},
    {path:prefix+"/CORE_READBACK_RECEIPT.json",status:"added"}]));
  check("publication.final_receipt_only",inputs.bindingToFinal.files.length===1&&inputs.bindingToFinal.files[0].filename===prefix+"/PUBLICATION_READBACK.json"&&inputs.bindingToFinal.files[0].status==="added");
  check("publication.one_commit_each",inputs.coreToBinding.total_commits===1&&inputs.bindingToFinal.total_commits===1);

  check("request.unfrozen_and_null_approval",request.status==="UNFROZEN"&&request.root_control_review===null&&request.root_control_review_evidence===null&&request.expected_activation_parent_sha===null);
  check("request.single_owned_branch",request.branch==="research/serotine95-two-obstructions-archive-20261224"&&request.repository==="taco-jpg/p196-algorithm"&&request.publish_mode==="expected-head-nonforce-single-ref");
  check("request.control_digests",request.controller_sha256===H.pin(controller).sha256&&request.hook_sha256===H.pin(files["expected_head_hook.py"].text).sha256&&request.workflow_sha256===H.pin(workflow).sha256);
  check("request.zero_proofs_one_fixed_attempt",request.proof_native_commands===0&&request.artifact_download_attempts===1&&eq(request.original_artifact_acquisitions,{prior:0,current:1,total:1}));
  check("request.provenance_bound",eq(request.storage_provenance,storage.storage_provenance)&&eq(request.original,storage.original)&&eq(request.original,contract.original)&&eq(request.original,prep.original));
  check("preparation.inactive",prep.root_control_review===null&&prep.independent_control_review===null&&prep.activation_parent===null&&prep.actual_carrier===null&&prep.actual_intake_report===null&&prep.actual_descriptors===null);
  check("storage.caps",eq(storage.caps,{archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:196,carrier_files:210,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30}));
  check("storage.no_fabricated_zip_object",storage.shared_storage_fields.original_zip_git_blob===null&&storage.shared_storage_fields.original_zip_path===null&&storage.shared_storage_fields.computed_original_zip_git_blob===null);
  check("intake.pending",intake.readiness===false&&intake.actual_report===null&&intake.actual_descriptors===null&&storage.actual_carrier===null&&storage.actual_intake===null);
  check("current.no_original_or_native_action",prep.actual_requests.original_terminal===0&&prep.actual_requests.original_artifact===0&&prep.actual_requests.native===0&&prep.actual_requests.refs===0&&original.actual_artifact_requests===0);

  const expectedOriginal={run_id:51943046501,run_attempt:1,job_id:160597754089,head_sha:"b61d2ed5b640d162a9cd94a95bb00d66e0aa04ad",conclusion:"failure",artifact_id:17910345882,artifact_bytes:7183847,artifact_sha256:"5c0577763aff945f7fe67b6e8856726fa1c21f23db3498df69e4b5f7ae47ff74",metadata_checkpoint:"bed5fa3541c9077535d6841d997b2c330572b6f0"};
  check("original.fixed_identity",eq(request.original,expectedOriginal)&&eq(original.original,expectedOriginal));
  const origLiteral=controller.match(/ORIGINAL = (\{[\s\S]*?\n\})/);
  check("controller.fixed_original_literal",!!origLiteral&&eq(JSON.parse(origLiteral[1]),expectedOriginal));
  check("saved.identity",eq(authority.identity,{head:expectedOriginal.head_sha,run_id:expectedOriginal.run_id,job_id:expectedOriginal.job_id,run_attempt:1}));
  check("saved.failed_run_and_job",originalInput.originalMetadata.run.conclusion==="failure"&&originalInput.originalMetadata.job.conclusion==="failure"&&originalInput.originalMetadata.run.id===expectedOriginal.run_id&&originalInput.originalMetadata.job.id===expectedOriginal.job_id);
  check("saved.exact_native_branch",originalInput.originalMetadata.run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&originalInput.originalMetadata.run.head_sha===expectedOriginal.head_sha);
  const art=originalInput.native_artifacts.artifacts.find(x=>x.id===expectedOriginal.artifact_id);
  check("saved.artifact_metadata_exact",!!art&&eq(art,original.artifact)&&art.size_in_bytes===expectedOriginal.artifact_bytes&&art.digest==="sha256:"+expectedOriginal.artifact_sha256&&art.workflow_run.id===expectedOriginal.run_id&&art.workflow_run.head_sha===expectedOriginal.head_sha&&!art.expired);
  check("saved.full_terminal_identity",authority.terminal_log_bytes===files.saved_terminal.pin.bytes&&authority.terminal_log_sha256===files.saved_terminal.pin.sha256&&pinOK(files.saved_terminal.text,original.saved_terminal));
  check("saved.authority_pin",pinOK(files.saved_acceptance.text,original.acceptance_report)&&pinOK(files.saved_transcript_input.text,original.saved_transcript_input));
  check("saved.partial_acceptance",authority.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&authority.transcript_valid&&authority.partial_acceptance_verified&&authority.full_cohort_native_acceptance===false&&authority.checks_failed===0&&authority.blockers.length===0);
  check("saved.accepted_partition",authority.accepted_module_count===2&&authority.accepted_endpoint_count===4&&authority.native_stage_count===7&&eq(authority.partition,original.partition)&&eq(authority.accepted,original.accepted_modules));
  check("saved.six_sources_preserved",eq(original.source_pairs,originalInput.scope.targets)&&original.source_pairs.length===6);
  check("saved.all_seven_stage_receipts_preserved",eq(authority.stages,original.expected_stages));
  const stageNames=["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit","03-compile"];
  check("saved.exact_stage_order",eq(authority.stages.map(x=>x.name),stageNames)&&eq(authority.stages.map(x=>x.status),["PASS","PASS","PASS","PASS","PASS","PASS","FAILED"]));
  check("saved.no_whole_cohort_acceptance",original.whole_cohort_native_acceptance===false&&original.cohort_receipt_member===null&&original.partition.unattempted.length===3&&original.partition.incomplete_unaccepted.length===0);
  check("saved.context_five_original_imports",original.contextual_original_import_count===5&&originalInput.scope.old_module_count===5&&originalInput.scope.old_builds===0&&originalInput.scope.old_replays===0);
  const allowed=["Classical.choice","Quot.sound","propext"];
  for(let i=0;i<2;i++){
    const selected=original.selected_modules[i],accepted=authority.accepted[i],target=originalInput.scope.targets[i],types=originalInput.fullTypes.modules.find(x=>x.module===selected.module),tag="accepted."+i;
    check(tag+".identity_and_endpoint_order",selected.module===accepted.module&&eq(selected.endpoints,accepted.endpoints)&&selected.endpoints.length===2&&eq(selected.endpoints,types.endpoints));
    check(tag+".source_pin",selected.source.bytes===accepted.source_bytes&&selected.source.sha256===accepted.source_sha256&&selected.source.bytes===target.source_bytes&&selected.source.sha256===target.source_sha256&&selected.source.git_blob===target.source_git_blob&&selected.source.origin_commit===target.source_origin_commit&&selected.source.origin_path===target.source_origin_path);
    check(tag+".audit_pin",selected.audit.bytes===target.audit_bytes&&selected.audit.sha256===target.audit_sha256&&selected.audit.git_blob===target.audit_git_blob&&selected.audit.origin_commit===target.audit_origin_commit&&selected.audit.origin_path===target.audit_origin_path);
    check(tag+".object_pin_and_pending_custody",selected.object.bytes===accepted.object.bytes&&selected.object.sha256===accepted.object.sha256&&selected.object.git_blob===null&&selected.object.crc32===null);
    check(tag+".full_type_maps",eq(selected.full_public_types,types.full_public_types)&&eq(selected.full_expanded_types,types.full_expanded_types)&&eq(selected.full_public_types,selected.full_expanded_types));
    check(tag+".axioms",eq(selected.observed_axioms,accepted.observed_axioms)&&Object.values(selected.observed_axioms).every(xs=>xs.length>0&&xs.every(x=>allowed.includes(x))));
    check(tag+".trace_and_replay_keys_null",selected.trace===null&&selected.canonical_replay_key===null&&accepted.trace===null&&accepted.canonical_replay_key===null);
    check(tag+".no_old_builds_or_replays",accepted.old_module_builds===0&&accepted.old_module_replays===0&&!accepted.canonical_verifier_invoked&&!accepted.ledger_written);
    check(tag+".all_three_receipts",eq(selected.stage_receipts,accepted.stage_receipts)&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(r=>r.status==="PASS"&&authority.stage_record_bindings.some(b=>b.name===r.name&&b.receipt_sha256===r.sha256&&b.status==="PASS")));
    check(tag+".same_object_for_replay_audit",authority.stages.slice(i*3+1,i*3+3).every(st=>eq(st.object_hashes_before,st.object_hashes_after)&&eq(st.object_hashes_after[selected.module],{bytes:selected.object.bytes,sha256:selected.object.sha256})));
    check(tag+".source_and_context_stable",authority.stages.slice(i*3,i*3+3).every(st=>eq(st.source_hashes_before,st.source_hashes_after)&&st.dependency_context_sha256===selected.dependency_context_sha256)&&selected.dependency_context_sha256===original.expected_native_dependency_context_sha256);
  }

  const groups=Object.fromEntries(bound.groups.map(g=>[g.name,g]));
  check("bound.group_counts",eq(bound.groups.map(g=>[g.name,g.count]),[["controls",29],["preflight",1],["foundation_evidence",11],["additional_original_evidence",81],["preparation",15],["native_attempt",26],["collector",33]]));
  for(const g of bound.groups)check("bound."+g.name+".count_and_unique",g.paths.length===g.count&&new Set(g.paths).size===g.count);
  const all=bound.groups.flatMap(g=>g.paths);
  check("bound.exact_196_member_partition",all.length===196&&new Set(all).size===196&&sameSet(all,bound.expected_original_member_paths));
  check("bound.195_manifest_pins",bound.expected_original_manifest_pins===195&&all.filter(x=>x!=="artifact-bindings.json").length===195);
  check("bound.fixed_14_transport_files",bound.transport_extra_paths.length===14&&new Set(bound.transport_extra_paths).size===14);
  check("bound.complete_210_carrier_paths",bound.expected_carrier_paths===210&&new Set(all.map(p=>"members/"+p).concat(bound.transport_extra_paths)).size===210&&bound.max_members_proposed===196&&bound.max_carrier_files_proposed===210&&bound.complete_compare_limit===300);
  check("bound.actual_current_custody_pending",bound.actual_original_member_count===null&&bound.actual_original_manifest_pins===null&&bound.current_carrier===null&&bound.current_intake===null&&bound.current_descriptor===null);
  check("bound.saved_upload_count",files.saved_terminal.text.includes("With the provided path, there will be 196 files uploaded"));
  check("bound.only_accepted_objects",sameSet(all.filter(p=>p.startsWith("actual-target-files/")&&p.endsWith(".olean")),original.selected_modules.map(m=>m.object.member)));
  check("bound.failed_stage_retained",all.includes("stages/03-compile.json")&&all.includes("logs/03-compile.log")&&!all.includes("accepted-targets.json")&&!all.some(p=>/^stages\/0[456]-/.test(p)));
  const controlList=files.native_collector.text.match(/CONTROL_FILES=\[([\s\S]*?)\n\]/);
  const controlNames=[...controlList[1].matchAll(/"([^"]+)"/g)].map(m=>"controls/"+m[1]);
  check("bound.exact_collector_controls",controlNames.length===27&&controlNames.every(x=>groups.controls.paths.includes(x))&&groups.controls.paths.filter(p=>!controlNames.includes(p)).length===2);
  const additional=json("native_additional_descriptor");
  const expectedAdditional=["original-four-additional-dependencies.json"];
  for(const spec of additional.modules){
    const mod=spec.expected.module;
    expectedAdditional.push("original-inputs/"+mod+".provenance.json","original-additional/"+mod+"/intake-review.json","original-additional-restoration/"+mod+".json");
    const pins=["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"].map(n=>spec[n]).concat(spec.stage_receipts,spec.stage_logs,spec.stage_started,spec.cohort_receipt?[spec.cohort_receipt]:[]);
    expectedAdditional.push(...pins.map(p=>"original-additional/"+mod+"/"+p.member));
  }
  check("bound.exact_81_additional_original_paths",additional.modules.length===4&&expectedAdditional.length===81&&sameSet(expectedAdditional,groups.additional_original_evidence.paths));
  check("bound.restorer_selection_source",files.native_additional_restorer.text.includes('selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",')&&files.native_additional_restorer.text.includes('selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]'));
  const expectedPreparation=originalInput.scope.targets.map(t=>"target-sources/"+t.module.replaceAll(".","/")+".lean.txt").concat([1,2,3,4,5,6].map(i=>"ImportedAudit"+i+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]);
  check("bound.exact_preparation_paths",sameSet(expectedPreparation,groups.preparation.paths));
  const expectedNative=stageNames.flatMap(n=>["stages/"+n+".started.json","stages/"+n+".json","logs/"+n+".log"]).concat(authority.accepted.map(a=>"accepted-modules/"+a.module+".json"),["native-attempt-started.json","native-attempt-result.json","phase-execute-failure.json"]);
  check("bound.exact_native_attempt_paths",sameSet(expectedNative,groups.native_attempt.paths));
  check("bound.fixed_chunks",bound.chunks.length===4&&bound.chunks.every((c,i)=>c.index===i&&c.offset===i*2097152&&c.bytes===(i===3?892391:2097152)&&c.sha256===null&&c.git_blob===null)&&bound.chunks.reduce((n,c)=>n+c.bytes,0)===7183847);
  check("bound.storage_chunk_alignment",storage.expected_chunks.count===4&&storage.expected_chunks.last_chunk_bytes===892391&&storage.expected_chunks.last_offset===6291456&&storage.expected_chunks.full_coverage_bytes===7183847);

  const basePeer=json("baseline/COMBINED_CONTROL_REVIEW.json"),baseRoot=json("baseline/ROOT_CONTROL_REVIEW.json");
  check("baseline.genuine_own_peer",pinOK(files["baseline/COMBINED_CONTROL_REVIEW.json"].text,contract.baseline_genuine_review)&&basePeer.checks_passed===206&&basePeer.checks_failed===0&&basePeer.blockers.length===0&&basePeer.status==="PASS");
  check("baseline.genuine_root_peer",pinOK(files["baseline/ROOT_CONTROL_REVIEW.json"].text,contract.baseline_root_review)&&baseRoot.checks_failed===0);
  function base64(raw){const bytes=H.utf8(raw),abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2],n=(a<<16)|((b||0)<<8)|(c||0);out+=abc[(n>>>18)&63]+abc[(n>>>12)&63]+(b===undefined?"=":abc[(n>>>6)&63])+(c===undefined?"=":abc[n&63]);}return out;}
  const bundle=json("executed_baseline/transport/CONTROL_BUNDLE.json");
  check("baseline.actual_bundle_has_four_controls",Object.keys(bundle.files).length===4);
  for(const [path,pin]of Object.entries(bundle.files)){
    const n=basename(path),key=n==="REQUEST.json"?"executed_baseline/REQUEST.json":"baseline/"+n;
    check("baseline.actual_encoded_bytes."+n,pin.content===base64(files[key].text)&&pinOK(files[key].text,pin)&&pin.encoding==="base64");
  }
  const baseReceipt=json("executed_baseline/TRANSPORT_RECEIPT.json"),baseReq=json("executed_baseline/REQUEST.json");
  check("baseline.frozen_actual_request",baseReq.status==="FROZEN"&&baseReq.root_control_review==="PASS");
  check("baseline.receipt_acquisition_and_counts",baseReceipt.artifact_download_attempts===1&&eq(baseReceipt.original_artifact_acquisitions,{prior:0,current:1,total:1})&&baseReceipt.original_member_count===185&&baseReceipt.original_manifest_pin_count===184&&baseReceipt.original_zip_chunk_count===4&&baseReceipt.all_original_bytes_preserved&&baseReceipt.all_original_member_crc_and_manifest_pins_verified);
  check("baseline.receipt_is_pre_ref",baseReceipt.ref_update_status==="NOT_ATTEMPTED"&&baseReceipt.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&baseReceipt.stage==="preserve-transport-provenance"&&bindings.immutable_receipt_ref_update_status==="NOT_ATTEMPTED");
  check("baseline.actual_carrier_separately_bound",bindings.carrier_commit==="331ec51375366889d8a8c583fc99c7cc6187af8c"&&bindings.activation==="714d3a291b41473725b13d59d24fc7f57e555947"&&bindings.inactive_child==="1ae2543b7c125c3ea976fa403c841a34febd9f26");
  check("baseline.no_false_whole_zip_blob",baseReceipt.original_zip_git_blob===null&&baseReceipt.original_zip_path===null&&baseReceipt.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
  check("baseline.chunk_metadata_exact",pinOK(files["executed_baseline/archive_parts/CHUNKS.json"].text,baseReceipt.original_zip_chunk_map));
  check("baseline.provenance_in_current_request",request.storage_provenance.method_reference.completed_carrier===bindings.carrier_commit&&request.storage_provenance.method_reference.execution_outcome_at_preparation==="SUCCESS");

  const protectedMethods=["Export.preflight","Export.api","Export.signed_location","Export.download_once","Export.preserve_members","Export.publish_ref","Export.run","validate_infos"];
  for(const name of protectedMethods)check("guard."+name+".unchanged",newMap[name].body===oldMap[name].body);
  check("guard.fail_closed_freeze",newMap.validate_request.body.includes('value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS"')&&newMap.validate_request.body.includes('"MISSING_ACTIVATION_PARENT"'));
  check("guard.one_attempt",newMap.validate_request.body.includes('value.get("artifact_download_attempts")==1')&&newMap.validate_request.body.includes('"expected-head-nonforce-single-ref"'));
  check("guard.r1_original_branch",newMap["Export.original_metadata"].body.includes('research/serotine95-affine-nine-consumers-r1-native-20261224')&&newMap["Export.original_metadata"].body.includes('ORIGINAL["conclusion"]'));
  check("guard.fixed_last_chunk",newMap["Export.preserve_archive"].body.includes("892391")&&newMap["Export.preserve_archive"].body.includes("CHUNK"));
  check("guard.workflow_limits",workflow.includes("timeout-minutes: 30")&&workflow.includes("persist-credentials: false")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("contents: write")&&workflow.includes("actions: read"));
  check("guard.workflow_unarmed_template",files["research-serotine95-two-obstructions-original-archive.yml.txt"].path.endsWith(".yml.txt")&&request.status==="UNFROZEN");
  check("guard.workflow_fixed_branch_path",workflow.includes(request.branch)&&workflow.includes(prefix+"/REQUEST.json")&&!workflow.includes("workflow_dispatch:"));
  check("guard.workflow_no_proof_command",!workflow.split("\n").some(line=>/^\s*run:\s*(?:lean|lake|lean4checker)\b/.test(line)));
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-r126-two-obstructions-archive-static-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,
    executed_scope:"Pure JavaScript over immutable saved text and Git comparison metadata only. Archive programs, self-tests, validators, proof tools, original endpoints and ref operations were not invoked.",
    independently_recomputed_regions:35,callables:32,unchanged_callables:25,delta_counts:{controller:17,hook:1,workflow:5}};
}
return verify;
