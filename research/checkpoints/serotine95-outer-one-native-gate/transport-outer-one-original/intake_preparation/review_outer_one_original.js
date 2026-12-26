"use strict";
function outerOneObservedAxioms(raw){
 const result={};
 for(const m of raw.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){
  if(Object.prototype.hasOwnProperty.call(result,m[1]))throw Error("DUPLICATE_AXIOM_OUTPUT");
  result[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
 }
 for(const m of raw.matchAll(/'([^']+)' does not depend on any axioms/g)){
  if(Object.prototype.hasOwnProperty.call(result,m[1]))throw Error("DUPLICATE_AXIOM_OUTPUT");
  result[m[1]]=[];
 }
 if(Object.values(result).some(v=>v.some(x=>!["propext","Classical.choice","Quot.sound"].includes(x))))throw Error("UNAPPROVED_AXIOM");
 return result;
}
function reviewOuterOneOriginal(I,U){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id,status:p===true?"PASS":"FAIL"});
 const DS=makeStreamingDigests(),git=b=>{const h=DS.gitCreate(b.length);DS.update(h,b);return DS.finish(h);};
 const fixed={"run":51904099539,"job":160474104469,"head":"ad3b0a82e235f3117feb6e15bc2cee07360b8d79","artifact":17895121699,"bytes":6785198,"sha256":"0a659abd54663805520237a4ee64fa5a9dae6f5f4b6f59429512474fa5dde77e"};
 const expectedPin={"commit":"c549e0f4ef7d0381b557b47413fcfe9206ea5e12","path":"research/checkpoints/serotine95-outer-one-native-gate/transport-outer-one-original/intake_preparation/EXPECTED.json","bytes":57276,"sha256":"799976892501879f46f4662ec2f24d1b5dbd7c1493da310d6d6ee1c10142116b","git_blob":"d35ca349a85a23c1d1e94221527342840d048cd4"};
 const authenticate=(f,p,label)=>{
  if(!f||typeof f.content!=="string")throw Error("MISSING_IMMUTABLE_FILE_"+label);
  const b=U.utf8encode(f.content);if(b.length>16777216)throw Error("IMMUTABLE_FILE_BOUND_"+label);
  C(label+"_immutable_locator",f.commit===p.commit&&f.path===p.path&&f.api_git_blob===p.git_blob);
  C(label+"_complete_bytes",b.length===p.bytes&&U.sha256(b)===p.sha256&&git(b)===p.git_blob);
  return JSON.parse(f.content);
 };
 const E=authenticate(I.expectedFile,expectedPin,"expected_binding");
 C("expected_input_is_authenticated_file",eq(E,I.expected));
 C("fixed_original_case",E.run===fixed.run&&E.job===fixed.job&&E.head===fixed.head&&E.artifact===fixed.artifact&&E.archiveBytes===fixed.bytes&&E.archiveSHA===fixed.sha256);
 C("fixed_two_module_cohort",E.targets.length===2&&E.targets[0].module==="P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage"&&E.targets[1].module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"&&E.targets[0].endpoints.length===4&&E.targets[1].endpoints.length===2);
 C("fixed_immutable_carrier",I.carrier.commit==="41cec6b853101d066174d6f075309020d51ec64a");
 const original=authenticate(I.originalEvidenceFile,E.original_acceptance_file,"saved_original_acceptance");
 C("original_acceptance_input",eq(original,I.originalAcceptance));
 C("original_acceptance_success",original.schema==="p196-root95-original-native-transcript-review-v1"&&original.full_cohort_native_acceptance===true&&original.identity.run_id===fixed.run&&original.identity.job_id===fixed.job&&original.identity.run_attempt===1&&original.identity.head===fixed.head&&original.original_job_status==="completed"&&original.original_job_conclusion==="success");
 C("original_acceptance_partition",original.accepted_module_count===2&&original.accepted_endpoint_count===6&&original.native_stage_count===6&&original.accepted_dependency_reexecution_count===0&&original.checks_failed===0&&eq(original.accepted,E.targets.map(t=>t.accepted_module))&&eq(original.stages,E.targets.flatMap(t=>t.stage_observations)));
 const storage=reviewOuterOneChunkStorage(I,U);checks.push(...storage.checks);
 C("whole_original_zip",I.zip.bytes===fixed.bytes&&I.zip.sha256===fixed.sha256&&I.carrierZipGit===null&&/^[0-9a-f]{40}$/.test(I.zip.git_blob)&&I.zip.git_blob===I.chunks.computed_original_zip_git_blob);
 C("four_streamed_chunks",I.stream.finished===true&&I.stream.next_index===4&&I.stream.receipts.length===4&&I.stream.bytes===fixed.bytes&&I.range.finished===true&&eq(I.range.central,I.index));
 for(let i=0;i<4;i++){
  const p=I.chunks.chunks[i],r=I.stream.receipts[i];
  C("consecutive_chunk:"+i,p.index===i&&p.offset===i*2097152&&p.bytes===(i===3?493742:2097152)&&r.index===i&&r.offset===p.offset+p.bytes&&["bytes","sha256","git_blob"].every(k=>r[k]===p[k]));
 }
 C("read_ledger_complete",I.chunkReadLedger&&I.chunkReadLedger.schema==="p196-carrier-chunk-acquisition-ledger-v1"&&eq(I.chunkReadLedger.completed_indices,[0,1,2,3])&&Number.isInteger(I.chunkReadLedger.actual_get_min)&&Number.isInteger(I.chunkReadLedger.actual_get_max)&&I.chunkReadLedger.actual_get_min>=4&&I.chunkReadLedger.actual_get_max>=I.chunkReadLedger.actual_get_min);
 C("single_original_data_core_invocation",I.invocation&&I.invocation.schema==="p196-outer-one-intake-invocation-v1"&&I.invocation.core_invocation===1&&I.invocation.original_artifact_endpoint_requests===0&&I.invocation.original_job_log_endpoint_requests===0&&I.invocation.proof_native_commands===0);
 const names=E.required_members.slice().sort(),memberNames=Object.keys(I.members).sort();
 C("exact_selected_members",names.length===40&&eq(names,memberNames)&&I.inflations.length===40&&new Set(I.inflations.map(x=>x.path)).size===40&&eq(I.inflations.map(x=>x.path).sort(),names));
 const parsed={},objectPaths=new Set(E.targets.map(t=>"actual-target-files/"+t.module.replace(/\./g,"/")+".olean"));
 for(const p of names){
  const member=I.members[p],map=I.map.members[p],entry=I.inflations.find(x=>x.path===p);
  if(!(member.bytes_data instanceof Uint8Array)||member.bytes_data.length>2097152)throw Error("MISSING_BOUNDED_ORIGINAL_BYTES_"+p);
  const raw=member.bytes_data,actual={bytes:raw.length,sha256:U.sha256(raw),git_blob:git(raw),crc32:U.crc32(raw).toString(16).padStart(8,"0")};
  C("actual_selected_identity:"+p,!!map&&!!entry&&["bytes","sha256","git_blob","crc32"].every(k=>actual[k]===member[k]&&actual[k]===map[k]&&actual[k]===entry[k]));
  if(!objectPaths.has(p)){
   const content=U.utf8decode(raw);parsed[p]={...actual,content};
   if(p.endsWith(".json"))parsed[p].data=JSON.parse(content);
  }else parsed[p]=actual;
 }
 const M=p=>{if(!parsed[p])throw Error("MISSING_SELECTED_MEMBER_"+p);return parsed[p];},J=p=>M(p).data,T=p=>M(p).content;
 const F=J("artifact-bindings.json"),D=J("dependency-context.json"),S=J("controls/scope.json"),V=J("actual-context-inventory.json"),N=J("native-attempt-result.json"),G=J("accepted-targets.json"),ID=J("actual-run-identity.json"),Z=I.index.entries;
 C("complete_directory_count",Z.length===I.map.member_count&&Z.length===I.transportReceipt.original_member_count&&Z.length===80&&Z.length===E.expected_directory_count&&Z.length<=133&&Object.keys(F.files).length===Z.length-1&&I.map.manifest_pin_count===Z.length-1);
 C("uploader_observation_separate",E.observed_uploader_file_count===80&&E.actual_directory_count===null);
 C("complete_manifest_set",eq(Object.keys(F.files).sort(),Z.map(x=>x.path).filter(x=>x!=="artifact-bindings.json").sort())&&new Set(Z.map(x=>x.path)).size===Z.length);
 C("original_manifest_identity",M("artifact-bindings.json").sha256===I.map.original_manifest_sha256&&F.head===E.head&&F.base===E.original_activation_base&&F.mode==="standalone");
 C("bounded_original_archive",I.index.bytes===fixed.bytes&&I.index.uncompressed_bytes===I.map.uncompressed_bytes&&I.index.uncompressed_bytes<=268435456&&Z.every(z=>z.bytes<=67108864));
 C("failed_or_synthetic_members_absent",E.required_absent_members.every(p=>!Z.some(z=>z.path===p)));
 for(const z of Z){
  const m=I.map.members[z.path],h=I.range.headers[z.path],f=z.path==="artifact-bindings.json"?M("artifact-bindings.json"):F.files[z.path];
  C("directory_local_join:"+z.path,!!m&&!!h&&m.bytes===z.bytes&&m.compressed_bytes===z.compressed_bytes&&m.compression===z.method&&m.crc32===z.crc32&&h.local_offset===z.local_offset&&h.data_offset===z.data_offset);
  C("full_manifest_pin:"+z.path,!!f&&f.bytes===m.bytes&&f.sha256===m.sha256);
 }
 C("actual_run_identity",ID.source_commit===E.head&&ID.github_run_id===String(E.run)&&ID.github_run_attempt==="1"&&ID.github_job==="standalone"&&ID.mode==="standalone"&&ID.full_cohort_acceptance_present===true&&ID.canonical_verifier_invoked===false&&ID.canonical_ledger_written===false);
 C("frozen_original_scope",eq(S,E.scope_expected)&&S.status==="FROZEN"&&S.source_commit===E.original_snapshot&&S.activation_base===E.original_activation_base);
 C("scope_original_bytes",["bytes","sha256","git_blob"].every(k=>M("controls/scope.json")[k]===E.scope_file[k]));
 const acceptedByModule=Object.fromEntries(E.targets.map(t=>[t.module,J("accepted-modules/"+t.module+".json")]));
 const expectedObjects=Object.fromEntries(E.targets.map(t=>[t.module,t.object])),expectedSources=Object.fromEntries(E.targets.map(t=>[t.module,t.source.sha256]));
 C("accepted_cohort_original",G.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&G.source_commit===E.head&&G.original_source_packet_commit===E.original_snapshot&&eq(G.modules,acceptedByModule)&&G.endpoint_count===6&&G.explicit_imported_types===6&&G.strict_compilations===2&&G.official_same_object_replays===2&&G.native_processes===6);
 C("attempt_all_six_pass",N.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&N.native_stage_count===6&&eq(N.completed_modules,E.targets.map(t=>t.module))&&eq(N.receipts,E.targets.flatMap(t=>acceptedByModule[t.module].stage_receipts))&&eq(N.produced_objects,expectedObjects));
 C("old_dependency_reexecution_zero",G.old_module_builds===0&&G.old_module_replays===0&&G.old_mathematical_credit===0&&D.old_builds===0&&D.old_replays===0&&V.original_dependency_native_calls===0);
 C("standalone_trace_boundary",G.new_trace_files===0&&G.new_ledger_entries===0&&G.new_tool_builds===0&&D.lake_trace_synthesized===false&&D.ledger_written===false);
 C("original_context_digest",M("dependency-context.json").sha256===E.context_sha256&&G.dependency_context_sha256===E.context_sha256&&D.head===E.head&&D.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT");
 C("one_original_foundation_context",D.old_module_count===1&&eq(Object.keys(D.dependencies),["P196.Foundations.LychrelDigitSums"])&&D.source_object_files===2&&G.old_source_object_files_unchanged===2&&eq(D.dependencies["P196.Foundations.LychrelDigitSums"].object,E.foundation_object));
 for(const [name,d] of Object.entries(D.dependencies))C("original_context_inventory:"+name,eq(V.files[d.source_relative_path],d.source)&&eq(V.files[d.object_relative_path],d.object));
 C("scope_context_digest",D.scope_sha256===M("controls/scope.json").sha256&&G.scope_sha256===D.scope_sha256);
 const memberPin=p=>({member:p,carrier_commit:I.carrier.commit,carrier_path:I.carrier.prefix+"/members/"+p,...Object.fromEntries(["bytes","sha256","git_blob","crc32"].map(k=>[k,M(p)[k]]))});
 const start=J("native-attempt-started.json");let priorEpoch=start.started_at_epoch,priorAggregate=0,objectState=Object.fromEntries(E.targets.map(t=>[t.module,null]));const modules=[];
 C("original_attempt_start",start.head===E.head&&start.scope_sha256===D.scope_sha256&&Number.isFinite(priorEpoch));
 for(const t of E.targets){
 const TC=(id,p)=>C("target"+t.index+":"+id,p),A=acceptedByModule[t.module],moduleRel=t.module.replace(/\./g,"/"),objectPath="actual-target-files/"+moduleRel+".olean",observed={};
 TC("accepted_module_original_observation",eq(A,t.accepted_module)&&A.status==="STANDALONE_ACCEPTED_MODULE"&&A.source_commit===E.head&&A.original_source_packet_commit===E.original_snapshot&&A.source_sha256===t.source.sha256&&A.source_bytes===t.source.bytes&&eq(A.object,t.object)&&eq(A.endpoints,t.endpoints)&&A.explicit_imported_types===t.endpoints.length);
 TC("accepted_module_no_reexecution_or_trace",A.old_module_builds===0&&A.old_module_replays===0&&A.old_mathematical_credit===0&&A.trace===null&&A.canonical_replay_key===null&&A.canonical_verifier_invoked===false&&A.ledger_written===false&&A.dependency_context_sha256===E.context_sha256);
 const directDependencies={};for(const name of t.imports){const previous=E.targets.find(p=>p.module===name&&p.index<t.index);directDependencies[name]=D.dependencies[name]?.object??previous?.object;}
 TC("direct_dependencies_available_in_order",t.imports.length===Object.keys(directDependencies).length&&Object.values(directDependencies).every(x=>x&&Number.isSafeInteger(x.bytes)&&/^[0-9a-f]{64}$/.test(x.sha256)));
 const srcPath="actual-target-files/"+moduleRel+".lean",auditPath="actual-imported-audits/ImportedAudit"+t.index+".lean.txt",source=T(srcPath),audit=T(auditPath);
 for(const [path,expected]of[[srcPath,t.source],["original-target-inputs/"+t.module+"/source.lean.txt",t.source],[auditPath,t.audit],["original-target-inputs/"+t.module+"/audit.lean.txt",t.audit]])
  TC("immutable_source_or_audit:"+path,["bytes","sha256","git_blob"].every(k=>M(path)[k]===expected[k]));
 TC("actual_object_exact",M(objectPath).bytes===t.object.bytes&&M(objectPath).sha256===t.object.sha256&&eq(t.object,A.object)&&eq(V.files[moduleRel+".olean"],t.object));
 TC("original_source_copies",source===T("original-target-inputs/"+t.module+"/source.lean.txt")&&audit===T("original-target-inputs/"+t.module+"/audit.lean.txt"));
 const review=M(t.review_member),target=S.targets[t.index-1];
 TC("genuine_source_api_review",["bytes","sha256","git_blob"].every(k=>review[k]===t.source_api_review[k])&&review.data.schema==="p196-independent-source-api-review-v1"&&review.data.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.data.checks_failed===0&&review.data.blockers.length===0&&review.data.reviewed_commit===t.source.commit);
 TC("source_origins_and_full_types",target.source_origin_commit===t.source.commit&&target.source_origin_path===t.source.path&&target.audit_origin_commit===t.audit.commit&&target.audit_origin_path===t.audit.path&&eq(review.data.full_public_types,t.full_public_types)&&eq(review.data.full_expanded_types,t.full_expanded_types));
 TC("exact_source_imports",eq(Array.from(source.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),t.imports)&&eq(target.imports,t.imports)&&eq(Array.from(audit.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),[t.module]));
 const publicTypes={},expanded={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const at=m.index+m[0].length;publicTypes[t.module+"."+m[1]]=source.slice(at,source.indexOf(":=",at)).trim();}
 const examples=[...audit.matchAll(/^example\b/gm)];for(let i=0;i<examples.length;i++){const at=examples[i].index+examples[i][0].length;expanded[t.endpoints[i]]=audit.slice(at,audit.indexOf(":=",at)).trim();}
 TC("complete_exact_public_and_imported_types",examples.length===t.endpoints.length&&eq(publicTypes,t.full_public_types)&&eq(expanded,t.full_expanded_types)&&eq(publicTypes,expanded));
 TC("complete_axiom_queries",eq(Array.from(source.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints)&&eq(Array.from(audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints));
 for(let k=0;k<3;k++){
  const kind=["compile","replay","audit"][k],name=String(t.index).padStart(2,"0")+"-"+kind,record=M("stages/"+name+".json"),r=record.data,started=J("stages/"+name+".started.json"),log=M("logs/"+name+".log"),saved={...t.stage_observations[k]};delete saved.name;
  const expectedAfter={...objectState};if(kind==="compile")expectedAfter[t.module]=t.object;
  TC("exact_original_stage_json:"+name,t.stage_observations[k].name===name&&eq(r,saved)&&!Object.prototype.hasOwnProperty.call(r,"name"));
  TC("exact_original_stage_receipt:"+name,record.sha256===A.stage_receipts[k].sha256&&A.stage_receipts[k].name===name&&A.stage_receipts[k].status==="PASS");
  TC("strict_original_stage:"+name,r.module===t.module&&r.kind===kind&&r.status==="PASS"&&r.returncode===0&&r.failure===null&&r.timed_out===false&&r.interrupted===false&&r.warning_seen===false);
  TC("started_matches_original:"+name,["command","cwd","environment","kind","module","source_hashes_before","object_hashes_before","direct_dependency_bindings"].every(key=>eq(started[key],r[key]))&&started.source_sha256===t.source.sha256);
  TC("strict_limits:"+name,eq(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592&&r.elapsed_seconds>=0&&r.elapsed_seconds<1200&&r.aggregate_wall_seconds<1200&&started.timeout_seconds>0&&started.timeout_seconds<=1200);
  TC("strict_serial_environment:"+name,r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&r.environment.LC_ALL==="C"&&r.environment.LEAN_PATH===r.cwd&&started.started_at_epoch>=priorEpoch&&r.aggregate_wall_seconds>=priorAggregate);
  priorEpoch=started.started_at_epoch;priorAggregate=r.aggregate_wall_seconds;
  TC("same_original_source_and_object:"+name,eq(r.source_hashes_before,expectedSources)&&eq(r.source_hashes_after,expectedSources)&&eq(r.object_hashes_before,objectState)&&eq(r.object_hashes_after,expectedAfter));
  TC("same_original_dependency_context:"+name,r.dependency_context_sha256===E.context_sha256&&eq(r.direct_dependency_bindings,directDependencies));
  const command=kind==="replay"?[D.toolchain.checker.path,"-v",t.module]:[D.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true",...(kind==="compile"?["-o",moduleRel+".olean",moduleRel+".lean"]:["ImportedAudit"+t.index+".lean"])];
  TC("exact_original_native_command:"+name,eq(r.command,command)&&eq(A.checker,D.toolchain.checker));
  TC("original_log_exact:"+name,log.sha256===r.log_sha256&&!/\b(?:sorryAx|warning\s*:|error\s*:)/i.test(log.content));
  if(kind==="replay")TC("official_original_replay_log:"+name,log.content==="replaying "+t.module+"\n");
  else{const axes=outerOneObservedAxioms(log.content);TC("all_original_axiom_outputs:"+name,eq(axes,t.observed_axioms)&&eq(axes,A.observed_axioms));Object.assign(observed,axes);}
  objectState=expectedAfter;
 }

 modules.push({module:t.module,target_index:t.index,accepted_endpoint_count:t.endpoints.length,source:memberPin(srcPath),audit:memberPin(auditPath),object:memberPin(objectPath),accepted_module:memberPin("accepted-modules/"+t.module+".json"),stage_receipts:["compile","replay","audit"].map(k=>memberPin("stages/"+String(t.index).padStart(2,"0")+"-"+k+".json")),stage_started:["compile","replay","audit"].map(k=>memberPin("stages/"+String(t.index).padStart(2,"0")+"-"+k+".started.json")),stage_logs:["compile","replay","audit"].map(k=>memberPin("logs/"+String(t.index).padStart(2,"0")+"-"+k+".log")),full_public_types:publicTypes,observed_axioms:observed,trace:null,canonical_replay_key:null});
 }
 C("original_attempt_finished_after_stages",N.aggregate_wall_seconds>=priorAggregate&&N.aggregate_wall_seconds<1200&&G.aggregate_wall_seconds>=priorAggregate&&G.aggregate_wall_seconds<1200);
 const metadataPin=(f,local_file)=>({commit:f.commit,path:f.path,local_file,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 const failed=checks.filter(x=>x.status!=="PASS");
 return {
  schema:"p196-outer-one-original-byte-intake-review-v1",status:failed.length?"FAILED":"ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED",
  original:E.original,accepted_module_count:2,accepted_endpoint_count:6,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.id),
  carrier:I.carrier,archive:{...storage.archive,local_file:"original-outer-one-artifact.zip",local_file_role:"RECONSTRUCTED_EVIDENCE_NAME_ONLY",chunks_manifest:metadataPin(I.chunkMapFile,"original_outer_one_chunks/CHUNKS.json"),file_manifest:metadataPin(I.fileManifestFile,"original-outer-one-file-manifest.json"),transport_receipt:metadataPin(I.transportReceiptFile,"original-outer-one-transport-receipt.json"),transport_controls:metadataPin(I.controlBundleFile,"original-outer-one-transport-controls.json")},chunk_read_ledger:I.chunkReadLedger,core_invocation:I.invocation,
  modules,cohort_receipt:memberPin("accepted-targets.json"),dependency_context:memberPin("dependency-context.json"),run_identity:memberPin("actual-run-identity.json"),native_result:memberPin("native-attempt-result.json"),manifest:memberPin("artifact-bindings.json"),
  original_artifact_acquisitions:{prior:0,current:1,total:1},original_artifact_endpoint_requests_by_intake:0,original_job_log_endpoint_requests_by_intake:0,new_native_calls:0,accepted_proof_reexecutions:0,new_mathematical_credit:0,
  trace:null,canonical_replay_key:null,original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS",P196_status:"UNRESOLVED"
 };
}
