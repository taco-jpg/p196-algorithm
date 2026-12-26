function verifySixProfilesArchive(input,H,regions){
 const checks=[],add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
 const eq=(x,y)=>stable(x)===stable(y),P=n=>JSON.parse(input.inputs[n].content),T=n=>input.inputs[n].content;
 const pinOK=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob??p.git_blob_sha1)&&(!p.git_blob_sha1||p.git_blob_sha1===h.git_blob);};
 const original={run_id:51951601528,run_attempt:1,job_id:160624519643,head_sha:"55cbc049f22b30ff17e05409929050b1ca1ec502",conclusion:"success",artifact_id:17913401676,artifact_bytes:8931630,artifact_sha256:"9cb1cad23ffc696f8852bf1934c5e4d510757b18ae997c980574d153bfe789a1",metadata_checkpoint:"65e0f95568d814941f675dc5176766898e3a316a"};
 const core="6ed8474a35853031da605e716a9386caaa5e5d88",final="468ca7b925884fe5b3a41a4730b4a1e06f8c726e",prefix="research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-six-profiles-original";
 const code=T("archive_original.py"),hook=T("expected_head_hook.py"),workflow=T("research-serotine95-six-profiles-original-archive.yml.txt");
 const contract=P("CONTROL_REVIEW_CONTRACT.json"),delta=P("CONTROL_DELTA.json"),fb=P("FUNCTION_BINDINGS.json"),request=P("REQUEST.json"),storage=P("STORAGE_CONTRACT.json"),orig=P("ORIGINAL_BINDINGS.json"),bound=P("MEMBER_BOUND.json"),route=P("INTAKE_ROUTE.json"),prep=P("PREPARATION.json"),baseline=P("BASELINE_BINDINGS.json"),peer=P("baseline_peer"),oldContract=P("baseline_contract");
 const acceptance=P("SAVED_ORIGINAL_ACCEPTANCE.json"),scope=P("original_scope"),types=P("original_full_types"),transcript=P("saved_transcript_input"),additional=P("original_additional_descriptor");
 for(const [name,file] of Object.entries(input.inputs)){
  add("input.pin."+name,pinOK(file.content,file.pin));
  add("input.git_readback."+name,file.reported_git===file.pin.git_blob);
 }
 add("target.immutable_identity",input.identity.core===core&&input.identity.final===final&&input.identity.prefix===prefix);
 add("baseline.genuine_status",peer.schema==="p196-independent-original-archive-control-review-v1"&&peer.status==="PASS"&&peer.checks_failed===0&&peer.blockers.length===0);
 add("baseline.genuine_core",peer.reviewed_commit===baseline.current_reviewed_baseline.core&&peer.reviewed_commit==="38a8f7e964a1f9d3ebbb7879af6fb0ce1972ef45");
 add("baseline.genuine_report_pin",pinOK(T("baseline_peer"),contract.baseline_genuine_review));
 add("baseline.corrected_contract",oldContract.reviewed_commit===peer.reviewed_commit&&oldContract.source_snapshot===peer.reviewed_commit);
 for(const role of ["controller","hook","workflow"]){
  const key="baseline_"+role,declared=baseline.current_reviewed_baseline[role],p=peer[role];
  add("baseline.code."+role,pinOK(T(key),declared)&&pinOK(T(key),p));
 }
 const expectedCounts={controller:18,hook:1,workflow:5},currentKeys={controller:"archive_original.py",hook:"expected_head_hook.py",workflow:"research-serotine95-six-profiles-original-archive.yml.txt"};
 for(const [role,spec] of Object.entries(delta.files)){
  let forward=T("baseline_"+role);const actual=T(currentKeys[role]);
  add("delta.count."+role,spec.replacement_count===expectedCounts[role]&&spec.replacements.length===expectedCounts[role]);
  add("delta.baseline_pin."+role,pinOK(forward,spec.baseline));
  add("delta.current_path."+role,spec.current_path===prefix+"/"+currentKeys[role]);
  for(let i=0;i<spec.replacements.length;i++){
   const f=spec.replacements[i],count=forward.split(f.before).length-1;
   add("delta.forward_unique."+role+"."+i,count===f.occurrences&&count>0);
   forward=forward.split(f.before).join(f.after);
  }
  add("delta.forward_whole."+role,forward===actual&&spec.whole_forward_inverse_exact===true);
  let reverse=actual;
  for(let i=spec.replacements.length-1;i>=0;i--){
   const f=spec.replacements[i],count=reverse.split(f.after).length-1;
   add("delta.reverse_unique."+role+"."+i,count===f.occurrences&&count>0);
   reverse=reverse.split(f.after).join(f.before);
  }
  add("delta.reverse_whole."+role,reverse===T("baseline_"+role));
 }
 const oldRegions=regions(T("baseline_controller")),newRegions=regions(code),expectedChanged=["validate_request","Export.__init__","Export.original_metadata","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"];
 add("regions.all35",oldRegions.length===35&&newRegions.length===35&&fb.controller.length===35);
 add("regions.same_names",eq(oldRegions.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind])));
 for(let i=0;i<newRegions.length;i++){
  const before=oldRegions[i],after=newRegions[i],record=fb.controller[i];
  add("regions.binding."+after.name,record.name===after.name&&record.kind===after.kind&&pinOK(before.body,record.before)&&pinOK(after.body,record.after)&&record.unchanged===(before.body===after.body));
 }
 const callables=newRegions.filter(x=>x.kind==="def"),changed=callables.filter(x=>oldRegions.find(y=>y.name===x.name).body!==x.body).map(x=>x.name);
 add("regions.callables32_changed7",callables.length===32&&eq(changed,expectedChanged)&&fb.controller_callables===32&&fb.unchanged_controller_callables===25&&eq(fb.changed_controller_callables,expectedChanged));
 const oldHook=regions(T("baseline_hook")),newHook=regions(hook);
 add("regions.hook_exact",newHook.length===2&&eq(newHook.map(x=>x.body),oldHook.map(x=>x.body))&&fb.hook_callables_exact===true);
 for(let i=0;i<newHook.length;i++)add("regions.hook_binding."+newHook[i].name,pinOK(oldHook[i].body,fb.hook[i].before)&&pinOK(newHook[i].body,fb.hook[i].after)&&fb.hook[i].unchanged);
 const body=n=>newRegions.find(x=>x.name===n).body;
 for(const n of ["safe_rel","validate_infos","Export.download_once","Export.signed_location","Export.api","Export.blob","Export.preflight","Export.preserve_members","Export.publish_ref"]){
  add("protected.body_exact."+n,body(n)===oldRegions.find(x=>x.name===n).body);
 }
 const metadata=P("METADATA_DELTA.json");
 add("metadata.three_frames",metadata.frames.length===3);
 for(const f of metadata.frames){
  add("metadata.full_frame."+f.path,f.before===T("baseline_"+f.path)&&f.after===T(f.path)&&pinOK(f.before,f.before_pin)&&pinOK(f.after,f.after_pin));
 }
 const binding=P("FINAL_BINDING_DELTA.json"),frame=binding.raw_frame;
 add("final.raw_contract_frame",frame.before===T("core_contract")&&frame.after===T("CONTROL_REVIEW_CONTRACT.json")&&pinOK(frame.before,frame.before_pin)&&pinOK(frame.after,frame.after_pin));
 let obj=JSON.parse(frame.before);
 for(const f of binding.fields){let node=obj;for(const k of f.path.slice(0,-1))node=node[k];const k=f.path[f.path.length-1];add("final.field."+f.path.join("."),eq(node[k],f.before)&&f.before===null&&f.after===core);node[k]=f.after;}
 add("final.forward_json",eq(obj,JSON.parse(frame.after))&&binding.fields.length===11&&binding.complete_forward_inverse_exact===true&&binding.documentary_only===true);
 for(const f of binding.fields.slice().reverse()){let node=obj;for(const k of f.path.slice(0,-1))node=node[k];node[f.path[f.path.length-1]]=f.before;}
 add("final.reverse_json",eq(obj,JSON.parse(frame.before)));
 const paths=input.core_final_compare.files.map(x=>x.filename.slice(prefix.length+1)).sort();
 add("final.only_four_documentary_paths",input.core_final_compare.too_large!==true&&eq(paths,["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PUBLICATION_READBACK.json"].sort()));
 add("final.executable_roles_unchanged",input.core_final_compare.files.filter(x=>x.status==="modified").length===1&&input.core_final_compare.files.find(x=>x.status==="modified").filename===prefix+"/CONTROL_REVIEW_CONTRACT.json");
 add("contract.current_identity",contract.reviewed_commit===core&&contract.source_snapshot===core&&contract.required_report_reviewed_commit===core);
 add("contract.report_format",contract.required_report_schema==="p196-independent-original-archive-control-review-v1"&&contract.required_report_status==="PASS");
 add("contract.eight_roles",Object.keys(contract.input_roles).length===8);
 for(const [name,p] of Object.entries(contract.input_roles))add("contract.role."+name,p.commit===core&&p.path===prefix+"/"+name&&pinOK(T(name),p));
 add("contract.top_roles",eq(contract.top_level_roles,{controller:"archive_original.py",hook:"expected_head_hook.py",workflow:"research-serotine95-six-profiles-original-archive.yml.txt"}));
 add("contract.zero_operation_requirements",Object.entries(contract.required_report_values).every(([k,v])=>k==="blockers"?Array.isArray(v)&&v.length===0:k==="activation_performed"?v===false:k==="actual_carrier"||k==="ready_restoration_descriptor"?v===null:v===0));
 for(const [name,doc] of [["contract",contract],["request",request],["storage",storage],["original",orig],["bound",bound],["route",route],["preparation",prep]])add("original.cross_binding."+name,eq(doc.original,original));
 const originalLiteral=JSON.parse(/^ORIGINAL = (\{[\s\S]*?^\})/m.exec(code)[1]);
 add("original.controller_literal",eq(originalLiteral,original));
 add("original.artifact_metadata",orig.artifact.id===original.artifact_id&&orig.artifact.size_in_bytes===original.artifact_bytes&&orig.artifact.digest==="sha256:"+original.artifact_sha256&&orig.artifact.workflow_run.id===original.run_id&&orig.artifact.workflow_run.head_sha===original.head_sha&&orig.artifact.expired===false);
 add("original.saved_terminal_pin",H(transcript.log).bytes===transcript.terminalPin.bytes&&H(transcript.log).sha256===transcript.terminalPin.sha256&&transcript.terminalPin.bytes===acceptance.terminal_log_bytes&&transcript.terminalPin.sha256===acceptance.terminal_log_sha256);
 add("original.saved_scope_exact",T("original_scope")===T("SAVED_ORIGINAL_SCOPE.json")&&eq(transcript.scope,scope));
 add("original.saved_types_exact",T("original_full_types")===T("SAVED_ORIGINAL_FULL_TYPE_INVENTORY.json")&&eq(transcript.fullTypes,types));
 add("original.saved_acceptance_pin",pinOK(T("SAVED_ORIGINAL_ACCEPTANCE.json"),orig.acceptance_report));
 add("original.saved_transcript_pin",H(T("saved_transcript_input")).bytes===orig.saved_transcript_input.bytes&&H(T("saved_transcript_input")).git_blob===orig.saved_transcript_input.git_blob);
 add("original.saved_run_job",transcript.identity.head===original.head_sha&&transcript.identity.run_id===original.run_id&&transcript.identity.job_id===original.job_id&&transcript.identity.run_attempt===1&&transcript.originalMetadata.run.conclusion==="success"&&transcript.originalMetadata.job.conclusion==="success");
 add("original.real_r1_branch",transcript.originalMetadata.run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&body("Export.original_metadata").includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
 for(const fragment of ["With the provided path, there will be 237 files uploaded","Uploaded bytes 8931630","SHA256 digest of uploaded artifact zip is "+original.artifact_sha256,"Artifact ID 17913401676"])add("original.saved_upload."+fragment.split(" ").slice(0,4).join("_"),transcript.log.includes(fragment));
 add("original.success_guard",body("Export.original_metadata").includes('job.get("conclusion")=="success"')&&body("Export.original_metadata").includes('run.get("conclusion")==ORIGINAL["conclusion"]'));
 add("acceptance.saved_result",acceptance.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&acceptance.checks_failed===0&&acceptance.checks_passed===633&&acceptance.transcript_valid&&acceptance.full_cohort_native_acceptance);
 add("acceptance.six_ten_eighteen",acceptance.accepted_module_count===6&&acceptance.accepted_endpoint_count===10&&acceptance.native_stage_count===18&&acceptance.accepted.length===6&&acceptance.stages.length===18);
 const modules=scope.targets.map(t=>t.module),ends=scope.targets.flatMap(t=>t.endpoints);
 add("acceptance.partition",eq(orig.partition,acceptance.partition)&&eq(orig.partition.accepted,modules)&&orig.partition.failed.length===0&&orig.partition.unattempted.length===0&&orig.partition.incomplete_unaccepted.length===0);
 add("acceptance.selected_complete",eq(orig.selected_modules,modules)&&eq(acceptance.verified_accepted_modules,modules)&&orig.accepted_modules.length===6&&ends.length===10);
 add("acceptance.stages_exact",eq(orig.expected_stages,acceptance.stages)&&eq(orig.expected_stage_record_bindings,acceptance.stage_record_bindings));
 add("acceptance.full_scope",scope.new_module_count===6&&scope.new_endpoint_count===10&&scope.new_native_stages===18&&scope.old_module_count===5&&types.new_module_count===6&&types.new_endpoint_count===10);
 const sourceMap=Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256])),objects=Object.fromEntries(acceptance.accepted.map(t=>[t.module,t.object])),empty=Object.fromEntries(modules.map(m=>[m,null]));
 add("maps.sources",eq(orig.expected_target_source_hashes,sourceMap));
 add("maps.initial_objects",eq(orig.expected_target_objects_before_compile,empty));
 add("maps.final_objects",eq(orig.expected_target_objects_after_full_acceptance,objects));
 const fullPublic={},fullExpanded={};
 for(let i=0;i<6;i++){
  const t=scope.targets[i],m=t.module,p=orig.source_pairs[i],a=acceptance.accepted[i],ty=types.modules[i],projection=orig.accepted_modules[i];
  add("module.identity."+i,p.module===m&&a.module===m&&ty.module===m&&p.original_index===i+1);
  add("module.source_origin."+i,p.source_origin.commit===t.source_origin_commit&&p.source_origin.path===t.source_origin_path&&p.source_origin.bytes===t.source_bytes&&p.source_origin.sha256===t.source_sha256&&p.source_origin.git_blob===t.source_git_blob);
  add("module.audit_origin."+i,p.audit_origin.commit===t.audit_origin_commit&&p.audit_origin.path===t.audit_origin_path&&p.audit_origin.bytes===t.audit_bytes&&p.audit_origin.sha256===t.audit_sha256&&p.audit_origin.git_blob===t.audit_git_blob);
  add("module.compiled_pair."+i,p.compiled_source.commit===original.head_sha&&p.compiled_audit.commit===original.head_sha&&p.compiled_source.path===t.source_path&&p.compiled_audit.path===t.audit_path&&p.compiled_source.sha256===p.source_origin.sha256&&p.compiled_audit.sha256===p.audit_origin.sha256);
  add("module.accepted_receipt."+i,eq(p.accepted_receipt,a)&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_bytes===t.source_bytes&&a.source_sha256===t.source_sha256);
  add("module.object_pending_git."+i,p.object.bytes===a.object.bytes&&p.object.sha256===a.object.sha256&&p.object.git_blob===null&&p.object.original_member==="actual-target-files/"+m.replace(/\./g,"/")+".olean");
  add("module.projection."+i,Object.keys(projection).every(k=>eq(projection[k],a[k])));
  add("module.exact_types."+i,eq(p.full_public_types,ty.full_public_types)&&eq(p.full_expanded_types,ty.full_expanded_types)&&eq(p.endpoints,t.endpoints)&&eq(a.endpoints,t.endpoints));
  add("module.imports."+i,eq(p.imports,t.imports)&&eq(orig.selected_direct_imports[m],t.imports)&&eq(t.imports,["P196.Foundations.LychrelDigitSums"]));
  add("module.no_accepted_reexecution_claim."+i,a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0&&a.canonical_verifier_invoked===false&&a.ledger_written===false&&a.trace===null&&a.canonical_replay_key===null);
  Object.assign(fullPublic,ty.full_public_types);Object.assign(fullExpanded,ty.full_expanded_types);
  for(const e of t.endpoints)add("module.standard_axioms."+e,Array.isArray(a.observed_axioms[e])&&a.observed_axioms[e].every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
  for(let j=0;j<3;j++){
   const stage=acceptance.stages[3*i+j],kind=["compile","replay","audit"][j],name=String(i+1).padStart(2,"0")+"-"+kind,rec=a.stage_receipts[j],bind=acceptance.stage_record_bindings[3*i+j];
   add("stage.identity."+name,stage.name===name&&stage.module===m&&stage.kind===kind&&stage.status==="PASS"&&stage.returncode===0&&!stage.timed_out&&!stage.interrupted&&!stage.warning_seen&&stage.failure===null);
   add("stage.receipt_binding."+name,rec.name===name&&rec.status==="PASS"&&bind.name===name&&bind.status==="PASS"&&bind.checks_passed===true&&rec.sha256===bind.receipt_sha256);
   add("stage.sources."+name,eq(stage.source_hashes_before,sourceMap)&&eq(stage.source_hashes_after,sourceMap));
   const before=Object.fromEntries(modules.map((n,k)=>[n,k<i||(k===i&&j>0)?objects[n]:null])),after=Object.fromEntries(modules.map((n,k)=>[n,k<=i?objects[n]:null]));
   add("stage.objects."+name,eq(stage.object_hashes_before,before)&&eq(stage.object_hashes_after,after));
   add("stage.context."+name,stage.dependency_context_sha256===orig.expected_native_dependency_context_sha256&&stage.dependency_context_sha256===a.dependency_context_sha256&&eq(Object.keys(stage.direct_dependency_bindings),t.imports));
   add("stage.resources."+name,eq(stage.cpu_affinity,[0])&&stage.address_space_limit_bytes===8589934592&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>stage.environment[k]==="1"));
  }
 }
 add("types.full_ten_public",eq(fullPublic,orig.full_public_types)&&Object.keys(fullPublic).length===10);
 add("types.full_ten_expanded",eq(fullExpanded,orig.full_expanded_types)&&Object.keys(fullExpanded).length===10);
 const native=T("original_collector"),addCode=T("original_additional_restorer"),baseBound=P("baseline_MEMBER_BOUND.json"),groups=[],put=(name,paths)=>groups.push({name,paths,count:paths.length}),mp=m=>m.replace(/\./g,"/");
 const controls=JSON.parse(/^CONTROL_FILES=(\[[\s\S]*?\n\])/m.exec(native)[1]);
 put("controls",controls.map(x=>"controls/"+x).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]));
 put("preflight",["preflight.json"]);
 put("foundation_evidence",baseBound.groups.find(x=>x.name==="foundation_evidence").paths.slice());
 const originalPaths=[];
 for(const spec of additional.modules){const m=spec.expected.module,p="original-additional/"+m+"/";originalPaths.push("original-inputs/"+m+".provenance.json",p+"intake-review.json");for(const k of ["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"])originalPaths.push(p+spec[k].member);for(const list of [spec.stage_receipts,spec.stage_logs,spec.stage_started])for(const f of list)originalPaths.push(p+f.member);if(spec.cohort_receipt!==null)originalPaths.push(p+spec.cohort_receipt.member);originalPaths.push("original-additional-restoration/"+m+".json");}
 originalPaths.push("original-four-additional-dependencies.json");put("additional_original_evidence",originalPaths);
 put("preparation",scope.targets.map(t=>"target-sources/"+mp(t.module)+".lean.txt").concat(scope.targets.map((_,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]));
 const attempted=[];for(const stage of acceptance.stages)attempted.push("stages/"+stage.name+".started.json","stages/"+stage.name+".json","logs/"+stage.name+".log");for(const a of acceptance.accepted)attempted.push("accepted-modules/"+a.module+".json");attempted.push("native-attempt-started.json","native-attempt-result.json","accepted-targets.json");put("native_attempt",attempted);
 const collected=[];for(const t of scope.targets)for(const role of ["source","audit"])collected.push("original-target-inputs/"+t.module+"/"+role+".lean.txt");for(const t of scope.targets)collected.push("actual-target-files/"+mp(t.module)+".lean");for(const a of acceptance.accepted)collected.push("actual-target-files/"+mp(a.module)+".olean");for(let i=1;i<=6;i++)collected.push("actual-imported-audits/ImportedAudit"+i+".lean.txt");collected.push("actual-context-inventory.json","actual-provider-files/runtime_manifest.json","workflow-logs/r95-affine-nine-consumers-preflight.log","workflow-logs/r95-affine-nine-consumers-preparation.log","workflow-logs/r95-affine-nine-consumers-native.log","actual-run-identity.json","artifact-bindings.json");put("collector",collected);
 add("inventory.actual_collector_pin",pinOK(native,bound.collector));
 add("inventory.actual_restorer_pin",pinOK(addCode,bound.additional_restorer));
 add("inventory.actual_descriptor_pin",pinOK(T("original_additional_descriptor"),bound.additional_descriptor));
 for(let i=0;i<groups.length;i++)add("inventory.group."+groups[i].name,eq(groups[i],bound.groups[i]));
 const pathsOriginal=groups.flatMap(g=>g.paths).sort();
 add("inventory.exact_237_unique",pathsOriginal.length===237&&new Set(pathsOriginal).size===237&&eq(pathsOriginal,bound.expected_original_member_paths)&&bound.expected_original_members===237);
 add("inventory.manifest236",bound.expected_original_manifest_pins===236&&pathsOriginal.filter(p=>p!=="artifact-bindings.json").length===236);
 const extra=["archive_parts/part-0000.bin","archive_parts/part-0001.bin","archive_parts/part-0002.bin","archive_parts/part-0003.bin","archive_parts/part-0004.bin","archive_parts/CHUNKS.json","ORIGINAL_MEMBERS.json","CRITICAL_MEMBERS.json","transport/activation-commit.json","transport/original-run.json","transport/original-job.json","transport/original-artifact.json","transport/CONTROL_BUNDLE.json","FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"];
 add("inventory.transport15",eq(bound.transport_extra_paths,extra));
 const carrier=pathsOriginal.map(p=>"members/"+p).concat(extra).sort();
 add("inventory.carrier252",carrier.length===252&&new Set(carrier).size===252&&eq(carrier,bound.expected_carrier_paths.slice().sort())&&bound.max_carrier_files_proposed===252);
 add("inventory.compare_bound",bound.complete_compare_limit===300&&252<300&&storage.publication.complete_added_file_limit===300&&storage.publication.proposed_actual_maximum===252);
 add("inventory.unread_qualification",bound.actual_original_member_count===null&&bound.actual_original_manifest_pins===null&&bound.current_carrier===null&&bound.current_intake===null&&bound.current_descriptor===null);
 const chunks=Array.from({length:5},(_,i)=>({index:i,offset:i*2097152,bytes:Math.min(2097152,8931630-i*2097152),path:"archive_parts/part-"+String(i).padStart(4,"0")+".bin"}));
 add("chunks.exact_five",eq(bound.chunks,chunks)&&eq(route.chunk_layout,chunks)&&chunks.reduce((n,x)=>n+x.bytes,0)===8931630&&chunks[4].bytes===543022);
 add("chunks.contract",storage.expected_chunks.count===5&&storage.expected_chunks.full_chunk_bytes===2097152&&storage.expected_chunks.last_chunk_bytes===543022&&storage.expected_chunks.last_offset===8388608&&storage.expected_chunks.full_coverage_bytes===8931630);
 add("caps.resource_values",eq(storage.caps,{archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:237,carrier_files:252,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30}));
 for(const line of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=237","MAX_FILES=252","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])add("caps.literal."+line,code.includes(line));
 add("workflow.fixed_scope",workflow.includes("timeout-minutes: 30")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&workflow.includes("branches:\n      - "+request.branch)&&workflow.includes(prefix+"/REQUEST.json"));
 add("request.unfrozen",request.status==="UNFROZEN"&&request.root_control_review===null&&request.root_control_review_evidence===null&&request.expected_activation_parent_sha===null);
 add("request.executable_pins",request.controller_sha256===H(code).sha256&&request.hook_sha256===H(hook).sha256&&request.workflow_sha256===H(workflow).sha256);
 add("request.first_acquisition_only",request.artifact_download_attempts===1&&eq(request.original_artifact_acquisitions,{prior:0,current:1,total:1})&&request.proof_native_commands===0&&request.publish_mode==="expected-head-nonforce-single-ref");
 add("request.rejects_pending_at_runtime",body("validate_request").includes('value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS"')&&body("validate_request").includes('hex_id(value.get("expected_activation_parent_sha"),40)'));
 for(const [n,fragment] of [
 ["download_once",'"DUPLICATE_ARTIFACT_DOWNLOAD"'],["download_once",'"STORAGE_AUTHORIZATION_FORBIDDEN"'],["download_once",'"ARCHIVE_BYTES_OR_DIGEST_MISMATCH"'],
 ["preserve_archive",'"WHOLE_ZIP_STORAGE_FORBIDDEN"'],["preserve_archive",'len(chunks)==5 and chunks[-1]["bytes"]==543022'],
 ["preserve_members",'"ORIGINAL_MANIFEST_MEMBER_SET_MISMATCH"'],["preserve_members",'"ORIGINAL_MANIFEST_MEMBER_PIN_MISMATCH"'],["preserve_members",'"ZIP_MEMBER_CRC_MISMATCH"'],
 ["preserve_controls",'"ref_update_status":"NOT_ATTEMPTED"'],["preserve_controls",'"mathematical_acceptance":None'],
 ["publish_commit",'"CARRIER_DIFF_NOT_EXACT_ADDITIONS"'],["publish_commit",'"PUBLIC_CARRIER_RECEIPT_BYTES"'],
 ["publish_ref",'"REF_MOVED_OR_RETIRED_BEFORE_PUSH"'],["publish_ref",'"EXACT_EXPECTED_HEAD_NONFORCE_SUCCESS"']
 ])add("guard."+n+"."+fragment,body("Export."+n).includes(fragment));
 add("pending.storage",storage.actual_carrier===null&&storage.actual_intake===null&&storage.proof_native_commands===0&&storage.actual_original_artifact_requests===0);
 add("pending.bindings",orig.actual_carrier===null&&orig.actual_restoration_descriptors===null&&orig.actual_intake_report===null&&orig.trace===null&&orig.canonical_replay_key===null&&orig.actual_artifact_requests===0);
 add("pending.route",route.current_reader===null&&route.current_carrier===null&&route.current_intake_report===null&&route.current_restoration_descriptors===null&&route.restoration_ready===false&&route.new_accepted_proof_runs===0);
 add("pending.preparation",prep.current_root_review===null&&prep.current_independent_review===null&&prep.current_carrier===null&&prep.current_intake===null&&prep.current_restoration_descriptor===null&&prep.activation_performed===false);
 add("review.zero_restricted_operations",Object.values(input.operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-r134-six-profiles-archive-static-review-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,blockers:failures,exact_delta:{controller:18,hook:1,workflow:5},regions:{all:35,callables:32,unchanged:25,changed:7},inventory:{original:237,manifest_pins:236,carrier:252,chunks:5},native_or_original_execution:false};
}
