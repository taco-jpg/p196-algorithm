function reviewSavedSixControls(input, hash, parser) {
 const checks=[], findings=[], C=(id,passed)=>checks.push({id,passed:!!passed});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),R=input.records,T=k=>R[k].content,J=k=>JSON.parse(T(k));
 const pin=(text,p)=>{const h=hash(text);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const count=(text,fragment)=>text.split(fragment).length-1;
 const cut=(text,a,b)=>{const i=text.indexOf(a),j=b?text.indexOf(b,i+a.length):text.length;if(i<0||j<i)throw Error("Missing static source span "+a);return text.slice(i,j);};
 const P=J("PREPARATION.json"),K=J("CONTROL_REVIEW_CONTRACT.json"),Delta=J("SOURCE_DELTA.json"),B=J("BASELINE_BINDINGS.json"),Deps=J("DEPENDENCIES.json");
 const I=J("current/INTAKE_INPUTS.json"),E=J("current/EXPECTED.json"),Descriptor=J("current/RESTORATION_DESCRIPTOR_PENDING.json");
 const A=J("saved/originalEvidenceFile"),F=J("saved/fileManifestFile"),M=J("saved/originalMemberMapFile"),Chunks=J("saved/chunkMapFile"),Receipt=J("saved/transportReceiptFile"),Storage=J("saved/storageContractFile");
 const Authority=J("saved/archiveRootControlReviewFile"),Bundle=J("saved/controlBundleFile");
 const modules=["SixteenNineSmallFivePredecessorProfile","TenNineOneIncomingProfile","FiveNineSmallIncomingProfile","SevenSixElevenAffineIncomingProfile","FiveNineUpperSmallIncomingProfile","FourteenFourThreeSelectedPredecessor"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 const expectedScope={accepted_modules:6,accepted_endpoints:10,accepted_receipts:18,failed_receipts:0,old_imports:6,old_source_object_files:12,zip_members:256,manifest_pins:255,carrier_files:272,selected_members:104,chunk_count:6};
 for(const [name,r] of Object.entries(R)) {
  C("actual-complete-text-pin:"+name,pin(r.content,r.pin)&&r.pin.git_blob===r.reported_git);
 }
 const core=input.metadata["metadata/core"].data,binding=input.metadata["metadata/binding"].data,final=input.metadata["metadata/final"].data,dir=input.metadata["metadata/core-directory"].data;
 C("actual-core-commit-tree",core.sha===input.core&&core.tree.sha==="43d04018573b0ce071d60a301adac7edf76ca072");
 C("publication-only-parent",core.parents.length===1&&core.parents[0].sha==="ee2a452e69449b1f39aaa65cf1063e159b0ae76d");
 C("actual-binding-parent",binding.sha===input.binding&&binding.parents.length===1&&binding.parents[0].sha===input.core);
 C("actual-final-tree-parent",final.sha===input.final&&final.tree.sha===input.final_tree&&final.parents.length===1&&final.parents[0].sha===input.binding);
 C("exact-required-current-core",K.required_reviewed_commit===input.core&&K.source_snapshot===input.core&&P.core===input.core&&P.source_snapshot===input.core);
 C("standard-current-contract",K.required_report_schema==="p196-independent-original-intake-control-review-v1"&&K.required_report_status==="PASS"&&K.required_checks_failed===0&&eq(K.required_blockers,[]));
 const roles=["six_width_upper_archive_stream.js","bounded_zip_six_width_upper.js","review_six_width_upper_chunk_storage.js","review_six_width_upper_original.js","six_width_upper_intake_reader.js","INTAKE_INPUTS.json","EXPECTED.json","RESTORATION_DESCRIPTOR_PENDING.json"];
 C("exact-eight-role-set",K.required_role_count===8&&eq(Object.keys(K.required_bindings).sort(),roles.slice().sort()));
 for(const role of roles){
  const p=K.required_bindings[role],r=R["current/"+role],entry=dir.find(x=>x.name===role);
  C("current-role-origin:"+role,p.commit===(role==="EXPECTED.json"?"3f749157d2a64866d5d0e01f54cb1efdd6b8d2e0":input.core)&&r.commit===p.commit&&r.path===p.path);
  C("current-role-whole-hash:"+role,pin(r.content,p)&&p.git_blob_sha1===p.git_blob&&p.git_blob===r.pin.git_blob);
  C("actual-core-role-path:"+role,entry&&entry.type==="file"&&entry.path===p.path&&entry.sha===p.git_blob&&entry.size===p.bytes);
 }
 C("scope-identical-across-documents",eq(K.scope,expectedScope)&&eq(P.scope,expectedScope));
 C("unfrozen-controls-no-approval-inferred",K.status==="UNFROZEN_CURRENT_INTAKE_CONTROLS_PENDING"&&K.root_control_review===null&&K.independent_control_review===null&&K.current_intake_report===null&&K.restoration_ready===false);
 C("prepared-not-invoked",P.status==="PREPARED_NOT_INVOKED"&&P.current_intake_report===null&&P.descriptor_ready===false&&P.trace===null&&P.canonical_replay_key===null);
 C("baseline-exact-source-core",P.baseline.code_core==="4ee1799622b4580fa5ccf17d07059faa68025357"&&P.baseline.code_final==="5d07880669a2c518f4be04837b0eea63c23620e9");
 const priorPeer=J("authority/baseline-genuine"),priorRoot=J("authority/baseline-root");
 C("actual-prior-genuine-control-only",priorPeer.reviewed_commit===P.baseline.code_core&&priorPeer.status==="PASS"&&priorPeer.checks_passed===540&&priorPeer.checks_failed===0&&priorPeer.current_intake_completed===false);
 C("actual-prior-root-controls",priorRoot.reviewed_commit===P.baseline.code_core&&priorRoot.status==="PASS"&&priorRoot.checks_passed===148&&priorRoot.checks_failed===0);
 for(const p of P.baseline.production_components){
  const r=R["baseline/"+p.baseline_name];
  C("actual-baseline-source:"+p.name,r.commit===p.commit&&r.path===p.path&&pin(r.content,p));
  C("prior-peer-source-binding:"+p.name,priorPeer.bindings[p.baseline_name].git_blob===r.pin.git_blob&&priorPeer.bindings[p.baseline_name].sha256===r.pin.sha256);
 }
 C("unknown-prior-production-not-success",P.baseline.prior_production_status==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT_NO_RETRY"&&P.baseline.prior_production_outcome_known===false&&P.baseline.prior_core_reinvocation_forbidden===true&&P.baseline.prior_reader_reinvocation_forbidden===true);
 C("current-code-and-expectation-preserve-no-retry",K.prior_unknown_intake_must_not_be_retried===true&&E.baseline_control_history.production_status==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT_NO_RETRY"&&E.baseline_control_history.prior_unknown_intake_invoked===false);
 const pre=J("authority/baseline-recovery").earlier_six_archive.intake_preparation;
 C("pre-reset-checkpoint-honestly-separated",pre.core===P.baseline.code_core&&pre.current_intake_invocations===0&&input.prior_unknown_qualification.checkpoint_is_pre_invocation===true&&input.prior_unknown_qualification.post_reset_immutable_locator===null);
 for(const [key,v]of Object.entries(I))if(v&&typeof v.content==="string"){
  const r=key==="expectedFile"?R["current/EXPECTED.json"]:R["saved/"+key];
  C("embedded-authority-file:"+key,r&&r.content===v.content&&r.commit===v.commit&&r.path===v.path&&pin(v.content,v)&&v.api_git_blob===v.git_blob);
 }
 for(const[key,v]of Object.entries(I.transportApiFiles)){
  const r=R["saved/api/"+key];C("saved-api-text-only:"+key,r.content===v.content&&r.commit===input.carrier&&r.path===v.path&&pin(v.content,v)&&v.api_git_blob===v.git_blob);
 }
 C("fixed-original-success-identity",eq(E.original,K.original)&&eq(P.original,K.original)&&E.run===51988287411&&E.job===160740357438&&E.head==="69d3144b6272c143248d405166be63b25fd41235"&&E.artifact===17927417126&&E.archiveBytes===10791069&&E.archiveSHA==="549551210c77f1e4ed280ddbc426806f1b892b6cc63d159cf9d6683b322d1910");
 C("exact-633-pass-saved-acceptance",A.schema==="p196-root95-original-native-transcript-review-v1"&&A.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&A.checks_passed===633&&A.checks_failed===0&&A.transcript_valid===true&&A.full_cohort_native_acceptance===true&&A.partial_acceptance_verified===false);
 C("saved-acceptance-original-run",A.identity.run_id===E.run&&A.identity.job_id===E.job&&A.identity.run_attempt===1&&A.identity.head===E.head&&A.original_job_conclusion==="success");
 C("six-ten-eighteen-accepted-partition",A.accepted_module_count===6&&A.accepted_endpoint_count===10&&A.native_stage_count===18&&eq(A.partition,E.original_partition)&&eq(A.partition.accepted,modules)&&eq(A.partition.failed,[])&&eq(A.partition.unattempted,[])&&eq(A.partition.incomplete_unaccepted,[])&&eq(A.failed_stages,[]));
 C("full-target-order-and-count",E.targets.length===6&&eq(E.targets.map(t=>t.module),modules)&&E.targets.every((t,i)=>t.index===i+1)&&E.targets.reduce((n,t)=>n+t.endpoints.length,0)===10);
 C("accepted-records-and-all-stages-exact",eq(E.targets.map(t=>t.accepted_module),A.accepted)&&eq(E.targets.flatMap(t=>t.stage_observations),A.stages));
 C("failed-unattempted-absent",E.failed_module===null&&E.failed_stage_observation===null&&eq(E.unattempted_modules,[]));
 C("saved-flat-archive-authority",Authority.schema==="p196-independent-original-archive-control-review-v1"&&Authority.status==="PASS"&&Authority.reviewed_commit==="81b369c96ade7dc673e9a04f2e891a77fb94aab8"&&Authority.checks_passed===327&&Authority.checks_failed===0&&eq(Authority.blockers,[]));
 C("flat-root-evidence-no-invented-nested-review",E.transport_request_activated.root_control_review_evidence.commit==="8b23e3b6c04a62c13b1bcfdc53004ea03a63d985"&&E.transport_request_activated.root_control_review_evidence.root===undefined&&E.transport_request_activated.root_control_review_evidence.independent===undefined&&["commit","path","bytes","sha256","git_blob"].every(k=>E.transport_request_activated.root_control_review_evidence[k]===E.transport_root_control_review_file[k]));

 const inverses=[],expectedFrames=[6,9,18,26,9],codeNames=roles.slice(0,5);
 C("five-complete-code-inverses",Delta.source_inverses===5&&Delta.substitution_frames===68&&eq(Object.keys(Delta.files),codeNames));
 for(let i=0;i<codeNames.length;i++){
  const name=codeNames[i],d=Delta.files[name],before=T("baseline/"+d.baseline_name),after=T("current/"+name);
  C("whole-delta-input:"+name,d.complete_before===before&&d.complete_after===after&&pin(before,d.baseline_pin)&&pin(after,d.current_pin));
  C("bounded-frame-count:"+name,d.frames.length===expectedFrames[i]);
  let forward=before;
  for(let j=0;j<d.frames.length;j++){const f=d.frames[j];C("forward-frame:"+name+":"+j,count(forward,f.before)===f.occurrences&&f.occurrences>0);forward=forward.split(f.before).join(f.after);}
  let inverse=after;
  for(let j=d.frames.length-1;j>=0;j--){const f=d.frames[j];C("inverse-frame:"+name+":"+j,count(inverse,f.after)===f.occurrences);inverse=inverse.split(f.after).join(f.before);}
  C("complete-forward-and-inverse:"+name,forward===after&&inverse===before);
  C("production-source-no-network-native-or-import:"+name,!/\bfetch\s*\(|https:|execSync|child_process|Deno\.|process\.|require\s*\(|tools\./.test(after));
  inverses.push({name,baseline_name:d.baseline_name,frames:d.frames.length,whole_forward:forward===after,whole_inverse:inverse===before,before:hash(before),after:hash(after)});
 }
 const stream=T("current/six_width_upper_archive_stream.js"),zip=T("current/bounded_zip_six_width_upper.js"),storage=T("current/review_six_width_upper_chunk_storage.js"),coreText=T("current/review_six_width_upper_original.js"),reader=T("current/six_width_upper_intake_reader.js");
 const oldZip=T("baseline/bounded_zip_six_profiles.js"),oldCore=T("baseline/review_six_profiles_original.js"),oldStorage=T("baseline/review_six_profiles_chunk_storage.js"),oldReader=T("baseline/six_profiles_intake_reader.js");
 const regions=[];
 const region=(name,rawBefore,after,normalize)=>{
  const before=normalize?normalize(rawBefore):rawBefore;
  const declared=J("FUNCTION_BINDINGS.json").bindings.find(x=>x.name===name);
  C("independent-retained-region:"+name,before===after);
  C("declared-region-hash:"+name,declared&&pin(before,declared.baseline)&&pin(after,declared.current)&&declared.byte_exact===true);
  regions.push({name,raw_baseline:hash(rawBefore),current:hash(after),raw_byte_identical:rawBefore===after,documented_adaptation_applied:!!normalize,normalized_baseline:hash(before),exact_after_named_adaptation:before===after});
 };
 region("ZIP complete append parser",cut(oldZip," function append("," function finish("),cut(zip," function append("," function finish("));
 region("ZIP complete finish checks",cut(oldZip," function finish("," function inflateSelected("),cut(zip," function finish("," function inflateSelected("));
 region("ZIP complete inflate guard with explicit metadata argument only",cut(oldZip," function inflateSelected(",null),cut(zip," function inflateSelected(",null),t=>t.replaceAll("selectedLimit(path)","selectedLimit(path,e)"));
 region("complete target source audit object and three-stage checks",cut(oldCore," for(const t of E.targets){",' C("original_attempt_finished_after_all_accepted_stages"'),cut(coreText," for(const t of E.targets){",' C("original_attempt_finished_after_all_accepted_stages"'),t=>t.replaceAll("sixProfilesObservedAxioms","sixWidthUpperObservedAxioms"));
 region("complete allowed axiom parser with identifier rename",cut(oldCore,"function sixProfilesObservedAxioms","function reviewSixProfilesOriginal"),cut(coreText,"function sixWidthUpperObservedAxioms","function reviewSixWidthUpperOriginal"),t=>t.replaceAll("sixProfilesObservedAxioms","sixWidthUpperObservedAxioms"));
 region("immutable full-file authentication",cut(oldCore," const authenticate="," const E=authenticate"),cut(coreText," const authenticate="," const E=authenticate"));
 region("canonical transport Base64 decoder",cut(oldStorage," const alphabet="," const request=JSON.parse"),cut(storage," const alphabet="," const request=JSON.parse"));
 region("once-only final verifier state machine with identifiers only",cut(oldReader," function verify(",null),cut(reader," function verify(",null),t=>t.replaceAll("SixProfiles","SixWidthUpper").replaceAll("six-profiles","six-width-upper"));
 C("all-eight-region-bindings-accounted",regions.length===8&&J("FUNCTION_BINDINGS.json").bindings.length===8);
 for(const helper of Deps.unchanged_helpers)C("unchanged-helper:"+helper.name,pin(T("current/"+helper.name),helper)&&helper.current_copy.commit==="4ee1799622b4580fa5ccf17d07059faa68025357"&&helper.current_copy.git_blob===helper.git_blob);
 C("helper-load-order-fixed",eq(Deps.load_order,["evidence_utilities.js","streaming_digests.js","pako_inflate.min.js",...codeNames]));
 const exceptionPath="actual-target-files/P196/Actual196NongrowthAdjacency/SixteenNineSmallFivePredecessorProfile.olean";
 const exception={bytes:4081912,carrier_path:"members/"+exceptionPath,compressed_bytes:1344332,compression:8,crc32:"0d75e5eb",git_blob:"47332c8dd7f7949d8a8c9019c00dbfc9c8a07075",sha256:"4d6b5868704686a91f2a512eac029cfe1610e4bb6fc0a6bac543c97ccf147b99"};
 const readException=text=>{const i=text.indexOf(",EXCEPTION=")+11,j=text.indexOf(";\n",i);return JSON.parse(text.slice(i,j));};
 C("seven-fixed-exception-fields",Object.keys(exception).length===7&&eq(Object.keys(exception).sort(),["bytes","carrier_path","compressed_bytes","compression","crc32","git_blob","sha256"].sort()));
 C("two-code-exception-literals",eq(readException(zip),exception)&&eq(readException(coreText),exception)&&zip.includes('EXCEPTION_PATH="'+exceptionPath+'"')&&coreText.includes('EXCEPTION_PATH="'+exceptionPath+'"'));
 const predicate="path===EXCEPTION_PATH&&entry&&Object.keys(EXCEPTION).every(k=>entry[k]===EXCEPTION[k])?EXCEPTION.bytes:";
 C("exact-path-and-every-field-before-exception",zip.includes(predicate+"PART;")&&coreText.includes(predicate+"2097152;"));
 C("only-one-exception-in-expectations",eq(E.selected_object_exceptions,{[exceptionPath]:exception})&&eq(K.selected_member_rule.exception,exception)&&K.selected_member_rule.exception_path===exceptionPath&&eq(P.selection_cap.exact_exception,exception));
 C("generic-selected-and-compressed-caps-unchanged",E.selected_default_max_bytes===2097152&&E.selected_object_max_bytes===2097152&&E.selected_compressed_max_bytes===2097152&&K.selected_member_rule.default_uncompressed_bytes===2097152&&K.selected_member_rule.compressed_bytes===2097152);
 C("exact-exception-actual-archive-map",eq(M.members[exceptionPath],exception));
 C("exact-exception-original-accepted-object",E.targets[0].object.bytes===exception.bytes&&E.targets[0].object.sha256===exception.sha256&&A.accepted[0].object.bytes===exception.bytes&&A.accepted[0].object.sha256===exception.sha256);
 C("only-one-selected-expanded-member-over-two-MiB",eq(E.required_members.filter(p=>M.members[p].bytes>2097152),[exceptionPath]));
 C("all-selected-members-within-exact-bound",E.required_members.every(p=>M.members[p].bytes<=(p===exceptionPath?4081912:2097152)));
 C("all-selected-compressed-bytes-stay-two-MiB",E.required_members.every(p=>Number.isSafeInteger(M.members[p].compressed_bytes)&&M.members[p].compressed_bytes>=0&&M.members[p].compressed_bytes<=2097152));
 C("zip-and-core-both-use-exact-map-entry",zip.includes("pin.bytes<=selectedLimit(path,map.members[path])")&&zip.includes("map.members[p].bytes<=selectedLimit(p,map.members[p])")&&zip.includes("e.bytes<=selectedLimit(path,e)")&&coreText.includes("map=I.map.members[p]")&&coreText.includes("member.bytes_data.length>selectedLimit(p,map)"));
 C("stream-and-inflate-enforce-byte-limits",zip.includes('need(count<=e.bytes,"SELECTED_INFLATE_BOUND")')&&zip.includes('need(count===e.bytes,"SELECTED_UNCOMPRESSED_SIZE")')&&zip.includes('actual.sha256===e.sha256&&actual.git_blob===e.git_blob&&actual.crc32===e.crc32'));
 C("unchanged-global-resource-limits",zip.includes("MAX_ARCHIVE=64*1024*1024,MAX_MEMBER=64*1024*1024,MAX_TOTAL=256*1024*1024")&&zip.includes("PART=2*1024*1024")&&coreText.includes("b.length>16777216")&&Storage.caps.archive_bytes===67108864&&Storage.caps.member_bytes===67108864&&Storage.caps.total_expanded_bytes===268435456&&Storage.caps.api_response_bytes===16777216&&Storage.caps.chunk_bytes===2097152&&Storage.caps.copier_wall_seconds===1200);
 C("six-consecutive-fixed-chunks",Chunks.bytes===10791069&&Chunks.sha256===E.archiveSHA&&Chunks.chunk_count===6&&Chunks.chunks.length===6&&Chunks.chunks.every((p,i)=>p.index===i&&p.offset===i*2097152&&p.bytes===(i===5?305309:2097152)&&p.path==="archive_parts/part-"+String(i).padStart(4,"0")+".bin"));
 C("chunk-lengths-sum-to-fixed-archive",Chunks.chunks.reduce((n,p)=>n+p.bytes,0)===10791069&&stream.includes("BYTES=10791069,PART=2097152,COUNT=6,LAST=305309"));
 C("source-whole-archive-and-part-digests-retained",stream.includes("sha256===pin.sha256&&git_blob===pin.git_blob")&&stream.includes("actual.sha256===SHA&&actual.git_blob===state.expected_git_blob")&&stream.includes("state.next_index<COUNT"));
 C("reader-fixed-case-and-order",reader.includes('input.carrier.commit==="0aab075511a3063f1fa881e2de0ae178ff12b0ff"')&&reader.includes("I.map.member_count===256&&I.expected.required_members.length===104")&&reader.includes('index===state.input.stream.next_index,"ORDERED_SIX_CHUNKS_ONLY"')&&reader.includes('state.input.stream.next_index===6,"SIX_CHUNKS_REQUIRED"'));
 C("once-only-latch-precedes-production-call",reader.indexOf('state.core_invocations=1;state.phase="verifying";')<reader.indexOf("reviewSixWidthUpperOriginal(I,U)")&&reader.includes('state.phase==="ready"&&state.core_invocations===0')&&reader.includes('state.phase="failed_exception"'));
 C("prior-unknown-guard-is-literal-current-code",coreText.includes('E.baseline_control_history.core==="4ee1799622b4580fa5ccf17d07059faa68025357"')&&coreText.includes('E.baseline_control_history.production_status==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT_NO_RETRY"')&&coreText.includes("E.baseline_control_history.prior_unknown_intake_invoked===false"));

 const originalManifest=J("saved-member/artifact-bindings.json"),cohort=J("saved-member/accepted-targets.json"),attempt=J("saved-member/native-attempt-result.json"),context=J("saved-member/dependency-context.json"),inventory=J("saved-member/actual-context-inventory.json"),runIdentity=J("saved-member/actual-run-identity.json"),attemptStart=J("saved-member/native-attempt-started.json"),scope=J("saved-member/controls/scope.json");
 C("fixed-carrier-all-documents",K.carrier.commit===input.carrier&&P.carrier.commit===input.carrier&&I.carrier.commit===input.carrier&&E.carrier_commit===input.carrier&&input.carrier==="0aab075511a3063f1fa881e2de0ae178ff12b0ff");
 C("complete-256-member-map",M.member_count===256&&Object.keys(M.members).length===256&&M.manifest_pin_count===255&&M.mathematical_acceptance===null);
 C("full-255-original-manifest-pins",Object.keys(originalManifest.files).length===255&&eq(Object.keys(originalManifest.files).sort(),Object.keys(M.members).filter(p=>p!=="artifact-bindings.json").sort()));
 C("original-manifest-head-and-source",originalManifest.head===E.head&&originalManifest.base===E.original_activation_base&&originalManifest.mode==="standalone"&&R["saved-member/artifact-bindings.json"].pin.sha256===M.original_manifest_sha256);
 C("exact-272-carrier-layout",Object.keys(F.files).length===270&&Object.keys(F.files).length+2===272&&eq(F.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]));
 const nonmemberPaths=["ORIGINAL_MEMBERS.json","CRITICAL_MEMBERS.json","archive_parts/CHUNKS.json","transport/CONTROL_BUNDLE.json","transport/activation-commit.json","transport/original-run.json","transport/original-job.json","transport/original-artifact.json",...Array.from({length:6},(_,i)=>"archive_parts/part-"+String(i).padStart(4,"0")+".bin")];
 C("carrier-nonmember-layout-exact",eq(Object.keys(F.files).filter(p=>!p.startsWith("members/")).sort(),nonmemberPaths.sort()));
 C("all-original-member-paths-preserved",eq(Object.keys(F.files).filter(p=>p.startsWith("members/")).sort(),Object.keys(M.members).map(p=>"members/"+p).sort()));
 for(const [path,m]of Object.entries(M.members)){
  const f=F.files["members/"+path],p=originalManifest.files[path];
  C("metadata-complete-original-member:"+path,m.carrier_path==="members/"+path&&f&&f.role==="unchanged-original-zip-member"&&["bytes","sha256","git_blob"].every(k=>m[k]===f[k])&&Number.isSafeInteger(m.bytes)&&m.bytes>=0&&m.bytes<=67108864&&[0,8].includes(m.compression)&&/^[0-9a-f]{8}$/.test(m.crc32));
  if(path!=="artifact-bindings.json")C("original-manifest-member-pin:"+path,p&&p.bytes===m.bytes&&p.sha256===m.sha256);
 }
 C("no-actual-whole-zip-blob-claim",Chunks.original_zip_git_blob===null&&Chunks.original_zip_path===null&&F.original_zip_git_blob===null&&Receipt.original_zip_git_blob===null&&Chunks.computed_original_zip_git_blob===E.archive_computed_git_blob&&F.computed_original_zip_git_blob===E.archive_computed_git_blob&&Receipt.computed_original_zip_git_blob===E.archive_computed_git_blob);
 C("one-original-acquisition-already-completed",eq(Chunks.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(F.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(Receipt.original_artifact_acquisitions,{prior:0,current:1,total:1})&&Receipt.artifact_download_attempts===1);
 C("transport-receipt-retains-pre-ref-state",Receipt.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&Receipt.ref_update_status==="NOT_ATTEMPTED"&&Receipt.all_original_bytes_preserved===true&&Receipt.original_member_count===256&&Receipt.original_manifest_pin_count===255&&Receipt.mathematical_acceptance===null);
 C("actual-map-total-within-unchanged-cap",M.uncompressed_bytes===Object.values(M.members).reduce((n,m)=>n+m.bytes,0)&&M.uncompressed_bytes<=268435456&&E.archive_uncompressed_bytes===M.uncompressed_bytes);
 for(const p of Chunks.chunks){const f=F.files[p.path];C("six-parts-metadata-only:"+p.index,f&&["bytes","sha256","git_blob"].every(k=>f[k]===p[k])&&f.role==="unchanged-consecutive-original-zip-bytes");}
 const archiveRun=J("saved/api/original-run.json"),archiveJob=J("saved/api/original-job.json"),archiveArtifact=J("saved/api/original-artifact.json"),archiveActivation=J("saved/api/activation-commit.json");
 C("four-saved-api-identities",eq(Object.keys(I.transportApiFiles).sort(),["activation-commit.json","original-run.json","original-job.json","original-artifact.json"].sort())&&archiveRun.id===E.run&&archiveRun.head_sha===E.head&&archiveRun.run_attempt===1&&archiveRun.conclusion==="success"&&archiveJob.id===E.job&&archiveJob.run_id===E.run&&archiveJob.head_sha===E.head&&archiveJob.conclusion==="success"&&archiveArtifact.id===E.artifact&&archiveArtifact.size_in_bytes===E.archiveBytes&&archiveArtifact.digest==="sha256:"+E.archiveSHA);
 C("archival-activation-provenance",archiveActivation.sha===E.archive_activation&&archiveActivation.sha===Receipt.archival_activation_head&&archiveActivation.parents.length===1&&archiveActivation.parents[0].sha===E.transport_request_activated.expected_activation_parent_sha&&Receipt.archival_run_id===E.archive_run);
 const normalizedRequest=JSON.parse(JSON.stringify(E.transport_request_activated));
 for(const k of E.transport_request_freeze_fields)normalizedRequest[k]=E.transport_request_template[k];
 C("exact-four-freeze-fields",eq(E.transport_request_freeze_fields,["status","root_control_review","root_control_review_evidence","expected_activation_parent_sha"])&&eq(normalizedRequest,E.transport_request_template)&&E.transport_request_activated.status==="FROZEN"&&E.transport_request_activated.root_control_review==="PASS");
 C("transport-bundle-fixed-control-paths",Bundle.schema==="p196-six-width-upper-exact-transport-controls-v1"&&eq(Object.keys(Bundle.files).sort(),Storage.control_provenance.exact_repository_paths.slice().sort())&&Object.keys(Bundle.files).length===4);
 for(const path of Storage.control_provenance.exact_repository_paths){const b=Bundle.files[path],p=path===Storage.control_provenance.exact_repository_paths[0]?E.transport_request_activated_file:E.transport_controls[path];C("saved-control-bundle-metadata:"+path,b&&p&&["bytes","sha256","git_blob"].every(k=>b[k]===p[k])&&b.encoding==="base64");}
 const needed=new Set(["artifact-bindings.json","dependency-context.json","controls/scope.json","actual-context-inventory.json","native-attempt-result.json","accepted-targets.json","actual-run-identity.json","native-attempt-started.json"]);
 for(const t of E.targets){
  const rel=t.module.replace(/\./g,"/");
  for(const p of ["actual-target-files/"+rel+".lean","actual-target-files/"+rel+".olean","actual-imported-audits/ImportedAudit"+t.index+".lean.txt","original-target-inputs/"+t.module+"/source.lean.txt","original-target-inputs/"+t.module+"/audit.lean.txt",t.review_member,"accepted-modules/"+t.module+".json"])needed.add(p);
  for(const kind of ["compile","replay","audit"]){const n=String(t.index).padStart(2,"0")+"-"+kind;needed.add("stages/"+n+".json");needed.add("stages/"+n+".started.json");needed.add("logs/"+n+".log");}
 }
 C("independently-derived-104-selection",needed.size===104&&eq([...needed].sort(),E.required_members.slice().sort())&&E.required_members.length===new Set(E.required_members).size);
 C("all-selected-map-members-exist",E.required_members.every(p=>Object.prototype.hasOwnProperty.call(M.members,p)));
 C("trace-and-failure-members-absent",E.required_absent_members.length===7&&E.required_absent_members.every(p=>!Object.prototype.hasOwnProperty.call(M.members,p)));
 C("saved-whole-cohort-receipt",eq(cohort,E.cohort_receipt_expected)&&cohort.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&cohort.endpoint_count===10&&cohort.explicit_imported_types===10&&cohort.strict_compilations===6&&cohort.official_same_object_replays===6&&cohort.native_processes===18);
 C("saved-complete-native-attempt",eq(attempt,E.native_attempt_expected)&&attempt.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&attempt.native_stage_count===18&&attempt.receipts.length===18&&eq(attempt.completed_modules,modules));
 C("saved-actual-scope",eq(scope,E.scope_expected)&&scope.status==="FROZEN"&&scope.source_commit===E.original_snapshot&&scope.activation_base===E.original_activation_base&&pin(T("saved-member/controls/scope.json"),E.scope_file));
 C("old-six-context-twelve-files",context.old_module_count===6&&context.source_object_files===12&&E.old_module_count===6&&E.old_source_object_files===12&&Object.keys(context.dependencies).length===6&&eq(context.dependencies,E.original_dependencies));
 C("old-work-trace-ledger-zero",context.old_builds===0&&context.old_replays===0&&inventory.original_dependency_native_calls===0&&context.lake_trace_synthesized===false&&context.ledger_written===false&&cohort.old_module_builds===0&&cohort.old_module_replays===0&&cohort.old_source_object_files_unchanged===12&&cohort.new_trace_files===0&&cohort.new_ledger_entries===0);
 C("context-hash-bound",R["saved-member/dependency-context.json"].pin.sha256===E.context_sha256&&context.head===E.head&&context.scope_sha256===R["saved-member/controls/scope.json"].pin.sha256);
 for(const [name,d]of Object.entries(context.dependencies))C("old-context-object-source:"+name,eq(inventory.files[d.source_relative_path],d.source)&&eq(inventory.files[d.object_relative_path],d.object));
 C("saved-run-identity",runIdentity.source_commit===E.head&&runIdentity.github_run_id===String(E.run)&&runIdentity.github_run_attempt==="1"&&runIdentity.full_cohort_acceptance_present===true&&runIdentity.canonical_verifier_invoked===false&&runIdentity.canonical_ledger_written===false);
 C("original-attempt-start-bound",attemptStart.head===E.head&&attemptStart.scope_sha256===context.scope_sha256&&Number.isFinite(attemptStart.started_at_epoch));

 const allTypes={},allExpanded={},actualSourcePins={},actualAuditPins={};
 for(const t of E.targets){
  const source=T("target/"+t.index+"/source"),audit=T("target/"+t.index+"/audit"),review=J("target/"+t.index+"/source_api_review"),rel=t.module.replace(/\./g,"/");
  C("accepted-source-audit-original:"+t.index,pin(source,t.source)&&pin(audit,t.audit)&&t.source.commit===t.audit.commit);
  C("original-map-source-copies:"+t.index,["actual-target-files/"+rel+".lean","original-target-inputs/"+t.module+"/source.lean.txt"].every(p=>["bytes","sha256","git_blob"].every(k=>M.members[p][k]===t.source[k])));
  C("original-map-audit-copies:"+t.index,["actual-imported-audits/ImportedAudit"+t.index+".lean.txt","original-target-inputs/"+t.module+"/audit.lean.txt"].every(p=>["bytes","sha256","git_blob"].every(k=>M.members[p][k]===t.audit[k])));
  C("accepted-object-fixed-pin:"+t.index,["bytes","sha256"].every(k=>M.members["actual-target-files/"+rel+".olean"][k]===t.object[k])&&eq(t.object,A.accepted[t.index-1].object)&&eq(inventory.files[rel+".olean"],t.object));
  const declarations=parser.declarations(source).filter(d=>!d.private&&d.kind==="theorem"),examples=parser.auditExamples(audit);
  const sourceMap=Object.fromEntries(declarations.map(d=>[t.module+"."+d.name,d.raw_type.trim()]));
  const auditMap=Object.fromEntries(examples.map((e,i)=>[t.endpoints[i],e.raw_type.trim()]));
  C("complete-public-audit-types:"+t.index,eq(sourceMap,t.full_public_types)&&eq(auditMap,t.full_expanded_types)&&eq(sourceMap,auditMap)&&examples.length===t.endpoints.length);
  C("genuine-source-peer-exact:"+t.index,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source.commit&&review.checks_failed===0&&review.blockers.length===0&&eq(review.full_public_types,sourceMap)&&eq(review.full_expanded_types,auditMap)&&pin(T("target/"+t.index+"/source_api_review"),t.source_api_review));
  C("full-original-source-and-audit-query-paths:"+t.index,eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints)&&eq([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints));
  C("literal-imports-and-available-dependencies:"+t.index,eq([...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports)&&eq([...audit.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[t.module])&&t.imports.every(n=>E.original_dependencies[n]||E.targets.some(u=>u.module===n&&u.index<t.index)));
  C("accepted-source-review-and-receipt-map:"+t.index,["bytes","sha256","git_blob"].every(k=>M.members[t.review_member][k]===t.source_api_review[k])&&eq(cohort.modules[t.module],t.accepted_module)&&eq(t.accepted_module.endpoints,t.endpoints)&&t.accepted_module.explicit_imported_types===t.endpoints.length);
  C("all-three-original-accepted-stage-bindings:"+t.index,t.stage_observations.length===3&&["compile","replay","audit"].every((kind,j)=>{const name=String(t.index).padStart(2,"0")+"-"+kind,a=t.accepted_module.stage_receipts[j],r=t.stage_observations[j];return r.name===name&&r.kind===kind&&r.module===t.module&&r.status==="PASS"&&r.returncode===0&&!r.warning_seen&&!r.timed_out&&!r.interrupted&&r.failure===null&&a.name===name&&a.status==="PASS"&&M.members["stages/"+name+".json"].sha256===a.sha256&&M.members["logs/"+name+".log"].sha256===r.log_sha256;}));
  C("strict-original-resources-unchanged:"+t.index,t.stage_observations.every(r=>eq(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592&&r.elapsed_seconds>=0&&r.elapsed_seconds<1200&&r.aggregate_wall_seconds<1200&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1"));
  const descriptor=Descriptor.modules[t.index-1];
  C("pending-descriptor-target-identity:"+t.index,descriptor.module===t.module&&descriptor.target_index===t.index&&descriptor.readiness===false&&descriptor.intake_review===null&&descriptor.trace===null&&descriptor.canonical_replay_key===null&&eq(descriptor.endpoints,t.endpoints)&&eq(descriptor.full_public_types,sourceMap)&&eq(descriptor.full_expanded_types,auditMap));
  C("pending-descriptor-source-object-pins:"+t.index,descriptor.source.origin_commit===t.source.commit&&descriptor.audit.origin_commit===t.audit.commit&&["bytes","sha256","git_blob"].every(k=>descriptor.source[k]===t.source[k]&&descriptor.audit[k]===t.audit[k])&&["bytes","sha256","git_blob"].every(k=>descriptor.object[k]===M.members["actual-target-files/"+rel+".olean"][k]));
  Object.assign(allTypes,sourceMap);Object.assign(allExpanded,auditMap);actualSourcePins[t.module]=R["target/"+t.index+"/source"].pin;actualAuditPins[t.module]=R["target/"+t.index+"/audit"].pin;
 }
 C("ten-types-complete",Object.keys(allTypes).length===10&&eq(allTypes,allExpanded));
 C("descriptor-global-pending",Descriptor.status==="ORIGINAL_CARRIER_BOUND_INTAKE_PENDING"&&Descriptor.readiness===false&&Descriptor.restoration_ready===false&&Descriptor.intake_review===null&&Descriptor.accepted_module_count===6&&Descriptor.accepted_endpoint_count===10&&Descriptor.accepted_stage_count===18&&Descriptor.modules.length===6);
 C("current-expectation-not-intake-credit",E.restoration_ready===false&&E.current_intake_review===null&&E.current_intake_invocations===0&&E.intake_original_endpoint_requests===0&&E.proof_native_commands===0);
 const FinalDelta=J("FINAL_BINDING_DELTA.json"),documentaryFrames=[];
 C("three-complete-documentary-frames",FinalDelta.source_core===input.core&&FinalDelta.full_frames===3&&FinalDelta.changed_json_leaves===13&&FinalDelta.frames.length===3);
 let changedLeaves=0;
 for(const frame of FinalDelta.frames){
  const name=frame.path.slice(input.prefix.length+1),before=T("core/"+name),after=T(name);
  C("actual-documentary-frame:"+name,frame.before===before&&frame.after===after&&pin(before,frame.before_pin)&&pin(after,frame.after_pin));
  const original=JSON.parse(before),changed=JSON.parse(before),inverse=JSON.parse(after);
  for(const change of frame.changes){
   let x=changed,y=inverse;
   for(const key of change.path.slice(0,-1)){x=x[key];y=y[key];}
   const last=change.path.at(-1);
   C("documentary-null-to-core:"+name+":"+change.path.join("/"),x[last]===null&&change.before===null&&y[last]===input.core&&change.after===input.core);
   x[last]=change.after;y[last]=change.before;changedLeaves++;
  }
  C("documentary-full-forward-inverse:"+name,eq(changed,JSON.parse(after))&&eq(inverse,original));
  documentaryFrames.push({path:frame.path,leaf_changes:frame.changes.length,complete_before:hash(before),complete_after:hash(after)});
 }
 C("exact-thirteen-documentary-leaves",changedLeaves===13);
 const cb=input.metadata["core-to-binding"].data,bf=input.metadata["binding-to-final"].data;
 C("actual-five-path-binding-only",cb.total_commits===1&&cb.files.length===5&&eq(cb.files.map(f=>f.filename).sort(),FinalDelta.expected_core_to_binding_paths.slice().sort())&&cb.files.filter(f=>f.status==="modified").length===3&&cb.files.filter(f=>f.status==="added").length===2&&cb.files.every(f=>!roles.some(r=>f.filename===input.prefix+"/"+r)));
 C("actual-sole-receipt-child",bf.total_commits===1&&bf.files.length===1&&bf.files[0].status==="added"&&bf.files[0].filename===input.prefix+"/PUBLICATION_READBACK.json");
 const publication=J("PUBLICATION_READBACK.json");
 C("author-publication-current-core-binding-final",publication.source_core===input.core&&publication.documentary_binding===input.binding&&publication.required_reviewed_commit===input.core&&publication.source_snapshot===input.core&&publication.core_complete_readbacks.length===78&&publication.binding_complete_readbacks.length===5&&publication.complete_file_versions_before_receipt===83);
 C("preserved-author-checker-correction",J("preparation/PACKAGE_AUTHOR_FAILURE_HISTORY.json").failed_pass===168&&J("preparation/PACKAGE_AUTHOR_FAILURE_HISTORY.json").failed_count===1&&J("preparation/PACKAGE_AUTHOR_FAILURE_HISTORY.json").production_code_unchanged===true&&J("AUTHOR_STATIC_CHECKS.json").checks_passed===169&&J("AUTHOR_STATIC_CHECKS.json").checks_failed===0);
 C("independent-of-current-code-author",input.participation.control_author==="R126 /root/earlier_witness_source"&&input.participation.current_code_authored_by_reviewer===false&&input.participation.publication_only_submission.commit===input.core&&input.participation.publication_only_submission.content_changes===0&&input.participation.source_review_not_substituted===true);
 C("no-original-binary-production-native-or-ref",Object.values(input.operations).every(n=>n===0));
 const failures=checks.filter(c=>!c.passed);
 return {schema:"p196-independent-intake-static-control-checks-v1",status:failures.length?"BLOCKED":"PASS",reviewed_commit:input.core,source_snapshot:input.core,documentary_binding:input.binding,final_snapshot:input.final,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,component_inverses:inverses,verification_regions:regions,documentary_frames:documentaryFrames,scope:expectedScope,exact_exception:{path:exceptionPath,...exception},full_public_types:allTypes,full_expanded_types:allExpanded,source_pins:actualSourcePins,audit_pins:actualAuditPins,production_components_invoked:0,chunk_body_reads:0,binary_reads:0,original_endpoint_requests:0,native_actions:0,ref_actions:0,qualification:"Independent source, fixed metadata, preserved verification regions and publication-control inspection only. No reader, storage validator, inflater, production verifier, original endpoint, binary payload or accepted proof was invoked."};
}

