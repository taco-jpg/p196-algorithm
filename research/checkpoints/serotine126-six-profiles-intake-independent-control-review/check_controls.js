(function reviewSixProfilesControls(I,H){
 const checks=[],C=(id,ok,detail=null)=>checks.push({id,status:ok===true?"PASS":"FAIL",detail});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),J=x=>JSON.parse(x.content);
 const git=p=>p.git_blob_sha1??p.git_blob??p.api_git_blob??p.sha;
 function pin(text,p,id){const got=H.pin(text);C(id,got.bytes===p.bytes&&got.sha256===p.sha256&&got.git_blob_sha1===git(p),{expected:{bytes:p.bytes,sha256:p.sha256,git_blob:git(p)},actual:got});return got;}
 function record(r,id){pin(r.content,r,id+".content");if(r.api_git_blob!==undefined)C(id+".api_blob",r.api_git_blob===H.pin(r.content).git_blob_sha1);}
 function span(s,a,b){const start=s.indexOf(a);if(start<0)throw Error("MISSING_REGION_START "+a);const end=b===null?s.length:s.indexOf(b,start+a.length);if(end<0)throw Error("MISSING_REGION_END "+b);return s.slice(start,end);}
 const K=J(I.contract),D=J(I.delta),F=J(I.functions),B=J(I.baseline_bindings),E=J(I.roles["EXPECTED.json"]),A=J(I.roles["INTAKE_INPUTS.json"]),R=J(I.roles["RESTORATION_DESCRIPTOR_PENDING.json"]);
 const core="4ee1799622b4580fa5ccf17d07059faa68025357",binding="651bf65cf9794c2f1c712deea8b50d33fbe26847",final="5d07880669a2c518f4be04837b0eea63c23620e9";
 C("candidate.immutable_snapshots",I.candidate.core===core&&I.candidate.binding===binding&&I.candidate.final===final);
 record(I.contract,"contract");record(I.delta,"delta");record(I.functions,"function_bindings");record(I.baseline_bindings,"baseline_bindings");
 C("contract.schema_and_status",K.schema==="p196-current-original-intake-control-contract-v1"&&K.status==="UNFROZEN_CURRENT_INTAKE_CONTROLS_PENDING");
 C("contract.required_report",K.required_report_schema==="p196-independent-original-intake-control-review-v1"&&K.required_report_status==="PASS");
 C("contract.current_core",K.required_reviewed_commit===core&&K.source_snapshot===core);
 C("contract.exact_eight_roles",K.required_role_count===8&&Object.keys(K.required_bindings).length===8&&eq(Object.keys(K.required_bindings).sort(),Object.keys(I.roles).sort()));
 C("contract.fixed_scope",eq(K.scope,{accepted_modules:6,accepted_endpoints:10,accepted_receipts:18,failed_receipts:0,old_imports:5,zip_members:237,manifest_pins:236,carrier_files:252,selected_members:104,chunk_count:5}));
 C("contract.fail_closed_pending",K.current_intake_report===null&&K.restoration_ready===false&&K.root_control_review===null&&K.independent_control_review===null&&K.required_checks_failed===0&&eq(K.required_blockers,[]));
 for(const [name,r]of Object.entries(I.roles)){
  record(r,"role."+name);const expected=K.required_bindings[name];pin(r.content,expected,"role."+name+".contract_pin");
  C("role."+name+".immutable_locator",r.commit===expected.commit&&r.path===expected.path&&r.path===I.candidate.prefix+"/"+name);
  C("role."+name+".origin_case",expected.commit===(name==="EXPECTED.json"?"855b4f21bf8dbc5ba84b55a4af037b8ded6e40f2":core));
  const dir=I.final_directory.find(x=>x.name===name);C("role."+name+".final_blob",!!dir&&dir.git_blob===git(expected)&&dir.bytes===expected.bytes);
 }
 C("expected.separate_precode_binding",eq(K.expected_binding,{commit:"855b4f21bf8dbc5ba84b55a4af037b8ded6e40f2",path:I.candidate.prefix+"/EXPECTED.json",bytes:232813,sha256:"2beaf9720b8b8c83c4e440101830739c9bb1f322fc8c17cc84afa7883b8fd52e",git_blob:"7219a3e45febbd08db328ab06953a19d1701c13b"}));
 const basecore="f6b1a66f12e1f27c81d2a0378295230e48dff25d",basefinal="d98ee6ca1cec8469b156d78e536cfd52429dd418";
 C("baseline.exact_successful_NineFour",B.code_core===basecore&&B.code_final===basefinal);
 for(const [key,r]of Object.entries({peer:I.baseline.peer,root:I.baseline.root,success:I.baseline.success}))record(r,"baseline."+key);
 const BP=J(I.baseline.peer),BR=J(I.baseline.root),BS=J(I.baseline.success);
 C("baseline.genuine_peer_PASS",I.baseline.peer.commit==="8bcb55d98671aa5e248744d51447445a399fbb7f"&&BP.reviewed_commit===basecore&&BP.status==="PASS"&&BP.checks_failed===0);
 C("baseline.root_control_retained",I.baseline.root.commit==="2463704f6373ee2b530fb1225657490032eba463"&&BR.status==="CONTROL_SOURCE_PASS_INTAKE_PENDING");
 C("baseline.saved_actual_intake_retained",I.baseline.success.commit==="fa6773b24ef4ad44223c7feafdf7c65daa1f6dac"&&BS.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"&&BS.checks_passed===739&&BS.checks_failed===0);
 C("baseline.older_case_is_not_current_case",BS.original.run_id!==E.run&&BS.accepted_module_count===1&&E.targets.length===6);
 C("delta.exact_five_files",D.files.length===5);
 C("delta.exact_frame_counts",eq(D.files.map(x=>x.substitutions.length),[4,5,21,32,11]));
 const currentCode=[],baselineCode=[];
 for(const [i,f]of D.files.entries()){
  const old=I.baseline.files[i],now=I.roles[f.current_name];record(old,"baseline.code."+i);
  C("delta."+i+".actual_baseline_bytes",old.content===f.baseline_text&&old.path===f.baseline_origin.path&&old.commit===basecore);
  pin(old.content,f.baseline_origin,"delta."+i+".baseline_pin");pin(now.content,f.current_pin,"delta."+i+".current_pin");
  let forward=old.content;
  for(const [j,s]of f.substitutions.entries()){
   C("delta."+i+"."+j+".recorded_occurrences",forward.split(s.before).length-1===s.occurrences);
   forward=forward.split(s.before).join(s.after);
  }
  C("delta."+i+".complete_forward",forward===now.content);
  let inverse=now.content;for(const s of [...f.substitutions].reverse())inverse=inverse.split(s.after).join(s.before);
  C("delta."+i+".complete_inverse",inverse===old.content);
  let parsed=true;try{new Function(now.content);}catch{parsed=false;}C("current_code."+i+".parse_only",parsed);
  C("current_code."+i+".no_external_effect_primitives",!/\b(?:fetch|XMLHttpRequest|WebSocket|execSync|spawn|child_process|writeFile|readFile)\s*\(/.test(now.content));
  currentCode.push(now.content);baselineCode.push(old.content);
 }
 const [stream,zip,storage,review,reader]=currentCode;
 const [oldstream,oldzip,oldstorage,oldreview,oldreader]=baselineCode;
 const normalize=s=>s.replaceAll("nineFourteenObservedAxioms","sixProfilesObservedAxioms");
 const regions=[
  [span(oldzip," function append("," function finish("),span(zip," function append("," function finish("),"literal"],
  [span(oldzip," function finish("," function inflateSelected("),span(zip," function finish("," function inflateSelected("),"literal"],
  [span(oldzip," function inflateSelected(",null),span(zip," function inflateSelected(",null),"literal"],
  [normalize(span(oldreview," for(const t of E.targets){"," const failedSaved=")),span(review," for(const t of E.targets){",' C("original_attempt_finished_after_all_accepted_stages"'),"one_identifier_rename"],
  [normalize(span(oldreview,"function nineFourteenObservedAxioms(","function reviewNineFourteenOriginal(")),span(review,"function sixProfilesObservedAxioms(","function reviewSixProfilesOriginal("),"one_identifier_rename"],
  [span(oldreview," const authenticate="," const E=authenticate"),span(review," const authenticate="," const E=authenticate"),"literal"],
  [span(oldstorage," const alphabet="," const request=JSON.parse"),span(storage," const alphabet="," const request=JSON.parse"),"literal"]
 ];
 for(const [i,[before,after,normalization]]of regions.entries()){
  C("region."+i+".unchanged_after_declared_normalization",before===after,{normalization});
  pin(before,F.bindings[i].baseline,"region."+i+".baseline_pin");pin(after,F.bindings[i].current,"region."+i+".current_pin");
 }
 for(const [j,name]of ["evidence_utilities.js","streaming_digests.js","pako_inflate.min.js"].entries()){
  const r=I.helpers[name],p=B.unchanged_helpers.find(x=>x.name===name);record(r,"helper."+name);
  pin(r.content,p,"helper."+name+".baseline_pin");pin(r.content,F.bindings[j+7].current,"helper."+name+".region_pin");
 }
 C("regions.exact_ten",F.bindings.length===10);


 const O=J(A.originalEvidenceFile),M=J(A.originalMemberMapFile),CM=J(A.chunkMapFile),FM=J(A.fileManifestFile),TR=J(A.transportReceiptFile);
 C("expected.fixed_original_identity",E.run===51951601528&&E.job===160624519643&&E.head==="55cbc049f22b30ff17e05409929050b1ca1ec502"&&E.artifact===17913401676&&E.archiveBytes===8931630&&E.archiveSHA==="9cb1cad23ffc696f8852bf1934c5e4d510757b18ae997c980574d153bfe789a1");
 C("expected.contract_original_exact",eq(E.original,K.original));
 C("input.expected_copy_exact",A.expectedFile.content===I.roles["EXPECTED.json"].content&&A.expectedFile.commit===K.expected_binding.commit&&A.expectedFile.path===K.expected_binding.path);
 for(const name of ["expectedFile","originalEvidenceFile","storageContractFile","chunkMapFile","fileManifestFile","transportReceiptFile","originalMemberMapFile","controlBundleFile"])record(A[name],"saved_input."+name);
 for(const [name,r]of Object.entries(A.transportApiFiles))record(r,"saved_API_text."+name);
 record(I.saved_original_independent_copy,"saved_original_independent_copy");
 C("original.independent_saved_copy_exact",A.originalEvidenceFile.content===I.saved_original_independent_copy.content);
 C("original.saved_origin",A.originalEvidenceFile.commit==="65e0f95568d814941f675dc5176766898e3a316a");
 C("original.full_success_identity",O.schema==="p196-root95-original-native-transcript-review-v1"&&O.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&O.transcript_valid===true&&O.full_cohort_native_acceptance===true&&O.partial_acceptance_verified===false&&O.original_job_conclusion==="success"&&eq(O.identity,{head:E.head,run_id:E.run,job_id:E.job,run_attempt:1}));
 C("original.full_six_ten_eighteen",O.accepted_module_count===6&&O.accepted_endpoint_count===10&&O.native_stage_count===18&&O.checks_passed===633&&O.checks_failed===0);
 C("original.partition_exact",eq(O.partition,E.original_partition)&&eq(E.original_partition.failed,[])&&eq(E.original_partition.unattempted,[])&&eq(E.original_partition.incomplete_unaccepted,[]));
 C("original.all_receipt_observations_exact",eq(O.stages,E.targets.flatMap(t=>t.stage_observations)));
 C("original.all_accepted_module_observations_exact",eq(O.accepted,E.targets.map(t=>t.accepted_module)));
 C("carrier.immutable_identity",A.carrier.commit==="a94f74f820dde2862a1069d4cd0b58394ddc7e56"&&eq(A.carrier,K.carrier)&&E.carrier_commit===A.carrier.commit&&E.carrier_prefix===A.carrier.prefix);
 C("carrier.member_manifest_counts",M.member_count===237&&Object.keys(M.members).length===237&&M.manifest_pin_count===236&&E.expected_directory_count===237&&E.actual_directory_count===237&&E.expected_manifest_pins===236);
 C("carrier.directory_is_saved_observation",TR.original_member_count===237&&TR.original_manifest_pin_count===236&&M.uncompressed_bytes===18269978&&E.observed_uploader_file_count===null);
 C("carrier.file_inventory_exact_count",Object.keys(FM.files).length===250&&eq(FM.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"])&&E.expected_carrier_files===252);
 C("carrier.exact_five_chunks",CM.chunk_count===5&&CM.chunks.length===5&&CM.chunk_bytes===2097152&&CM.bytes===E.archiveBytes&&CM.sha256===E.archiveSHA);
 C("carrier.whole_zip_virtual_only",CM.original_zip_git_blob===null&&CM.original_zip_path===null&&CM.computed_original_zip_git_blob==="053771473a7c5076a9410631e3453f187532d219"&&E.archive_computed_git_blob===CM.computed_original_zip_git_blob);
 C("carrier.one_prior_original_acquisition",eq(CM.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(TR.original_artifact_acquisitions,{prior:0,current:1,total:1}));
 C("carrier.pre_ref_receipt_distinguished",TR.ref_update_status==="NOT_ATTEMPTED"&&A.carrier.commit!==TR.archival_activation_head);
 for(const [i,p]of CM.chunks.entries()){
  C("chunk."+i+".ordered_offset_length",p.index===i&&p.offset===i*2097152&&p.bytes===(i===4?543022:2097152)&&p.path==="archive_parts/part-"+String(i).padStart(4,"0")+".bin");
  const fp=FM.files[p.path];C("chunk."+i+".metadata_pin_joins_manifest",!!fp&&fp.bytes===p.bytes&&fp.sha256===p.sha256&&git(fp)===git(p));
 }
 C("selection.exact_104_unique",E.required_members.length===104&&new Set(E.required_members).size===104&&E.selected_member_count===104);
 C("selection.all_under_ordinary_2MiB",E.selected_default_max_bytes===2097152&&E.selected_object_max_bytes===2097152&&E.required_members.every(p=>M.members[p]&&M.members[p].bytes<=2097152&&Number.isSafeInteger(M.members[p].compressed_bytes)&&M.members[p].compressed_bytes<=2097152));
 C("selection.no_old_object_bodies",Object.keys(E.original_dependencies).every(n=>!E.required_members.includes("actual-target-files/"+n.replaceAll(".","/")+".olean")));
 C("selection.required_absences_actual",E.required_absent_members.every(p=>!Object.hasOwn(M.members,p))&&E.required_absent_members.includes("phase-execute-failure.json"));
 C("selection.six_exact_object_paths",E.targets.every(t=>E.required_members.includes("actual-target-files/"+t.module.replaceAll(".","/")+".olean")));
 C("selection.full_cohort_receipt_included",E.required_members.includes("accepted-targets.json"));
 const cohortRecord=I.authority_records["carrier/members/accepted-targets.json"],nativeRecord=I.authority_records["carrier/members/native-attempt-result.json"],scopeRecord=I.authority_records["current/scope.json"],contextRecord=I.authority_records["carrier/members/dependency-context.json"];
 const SC=J(scopeRecord),CTX=J(contextRecord);
 C("scope.actual_original_six_ten_eighteen_old5",SC.new_module_count===6&&SC.new_endpoint_count===10&&SC.new_native_stages===18&&SC.old_module_count===5&&SC.old_builds===0&&SC.old_replays===0);
 C("scope.exact_original_targets",eq(SC.targets.map(t=>t.module),E.targets.map(t=>t.module)));
 C("context.original_old_five_imports_only",CTX.old_module_count===5&&CTX.source_object_files===10&&CTX.old_builds===0&&CTX.old_replays===0&&eq(CTX.dependencies,E.original_dependencies));
 C("context.immutable_saved_hash",H.pin(contextRecord.content).sha256===E.context_sha256);
 C("cohort.expected_is_actual_saved_receipt",eq(J(cohortRecord),E.cohort_receipt_expected)&&H.pin(cohortRecord.content).git_blob_sha1===cohortRecord.sha);
 C("native_attempt.expected_is_actual_saved_receipt",eq(J(nativeRecord),E.native_attempt_expected)&&H.pin(nativeRecord.content).git_blob_sha1===nativeRecord.sha);
 C("cohort.actual_full_success_counts",E.cohort_receipt_expected.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&E.cohort_receipt_expected.endpoint_count===10&&E.cohort_receipt_expected.explicit_imported_types===10&&E.cohort_receipt_expected.strict_compilations===6&&E.cohort_receipt_expected.official_same_object_replays===6&&E.cohort_receipt_expected.native_processes===18);
 C("cohort.actual_zero_old_work",["old_module_builds","old_module_replays","old_mathematical_credit","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>E.cohort_receipt_expected[k]===0));
 const allowed=["Classical.choice","Quot.sound","propext"],expectedSources=Object.fromEntries(E.targets.map(t=>[t.module,t.source.sha256]));
 let objects=Object.fromEntries(E.targets.map(t=>[t.module,null])),lastWall=0;
 C("targets.order_and_endpoint_counts",eq(E.targets.map(t=>t.module.split(".").at(-1)),["NineEighteenAffineIncomingProfile","EighteenEighteenAffineIncomingProfile","NineNineAffineIncomingProfile","FourNineFourteenAffineIncomingProfile","FourteenThreeEightAffineIncomingProfile","TwelveSevenNineAffineIncomingProfile"])&&eq(E.targets.map(t=>t.endpoints.length),[2,2,1,1,2,2]));
 for(const [i,t]of E.targets.entries()){
  const name=t.module.split(".").at(-1),src=I.authority_records["selected/"+name+"/source"],aud=I.authority_records["selected/"+name+"/audit"],peer=I.authority_records["selected/"+name+"/review"];
  pin(src.content,t.source,"target."+name+".actual_source");pin(aud.content,t.audit,"target."+name+".actual_audit");pin(peer.content,t.source_api_review,"target."+name+".genuine_peer");
  C("target."+name+".actual_carrier_locators",src.commit===E.carrier_commit&&aud.commit===E.carrier_commit&&peer.commit===E.carrier_commit&&src.path===E.carrier_prefix+"/members/actual-target-files/"+t.module.replaceAll(".","/")+".lean"&&aud.path===E.carrier_prefix+"/members/actual-imported-audits/ImportedAudit"+t.index+".lean.txt"&&peer.path===E.carrier_prefix+"/members/"+t.review_member);
  const st=SC.targets[i],pp=J(peer);C("target."+name+".original_origin_joins_scope_and_peer",st.source_origin_commit===t.source.commit&&st.source_origin_path===t.source.path&&st.source_sha256===t.source.sha256&&st.source_git_blob===git(t.source)&&st.audit_origin_commit===t.audit.commit&&st.audit_origin_path===t.audit.path&&st.audit_sha256===t.audit.sha256&&st.audit_git_blob===git(t.audit)&&eq(st.original_source_review,t.source_api_review)&&pp.source.commit===t.source.commit&&pp.source.path===t.source.path&&pp.audit.commit===t.audit.commit&&pp.audit.path===t.audit.path);
  const P=J(peer);
  C("target."+name+".genuine_peer_status",P.schema==="p196-independent-source-api-review-v1"&&P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.checks_failed===0&&P.reviewed_commit===t.source.commit);
  C("target."+name+".genuine_peer_full_type_maps",eq(P.full_public_types,t.full_public_types)&&eq(P.full_expanded_types,t.full_expanded_types));
  C("target."+name+".Foundation_import_only",eq(src.content.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(t.imports,["P196.Foundations.LychrelDigitSums"]));
  const declarations=[...src.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...aud.content.matchAll(/^example\b/gm)];
  C("target."+name+".full_endpoint_counts",declarations.length===t.endpoints.length&&examples.length===t.endpoints.length);
  for(const [j,fqn]of t.endpoints.entries()){
   const dec=declarations[j],ex=examples[j],publicType=src.content.slice(dec.index+dec[0].length,src.content.indexOf(":=",dec.index)).trim(),auditType=aud.content.slice(ex.index+7,aud.content.indexOf(":=",ex.index)).trim();
   C("target."+name+".type."+j, t.module+"."+dec[1]===fqn&&publicType===t.full_public_types[fqn]&&auditType===publicType&&auditType===t.full_expanded_types[fqn]);
   C("target."+name+".axioms."+j,Array.isArray(t.observed_axioms[fqn])&&t.observed_axioms[fqn].every(a=>allowed.includes(a))&&new Set(t.observed_axioms[fqn]).size===t.observed_axioms[fqn].length&&eq(t.accepted_module.observed_axioms[fqn],t.observed_axioms[fqn]));
  }
  C("target."+name+".full_FQN_commands",eq(src.content.match(/^#print axioms .+$/gm),t.endpoints.map(n=>"#print axioms "+n))&&eq(aud.content.match(/^#print axioms .+$/gm),t.endpoints.map(n=>"#print axioms "+n)));
  const objectPath="actual-target-files/"+t.module.replaceAll(".","/")+".olean",mp=M.members[objectPath],dr=R.modules[i];
  C("target."+name+".object_metadata_join",mp.bytes===t.object.bytes&&mp.sha256===t.object.sha256&&dr.object.bytes===mp.bytes&&dr.object.sha256===mp.sha256&&dr.object.git_blob===mp.git_blob);
  C("target."+name+".descriptor_same_original",dr.module===t.module&&dr.source.origin_commit===t.source.commit&&dr.audit.origin_commit===t.audit.commit&&dr.source.sha256===t.source.sha256&&dr.audit.sha256===t.audit.sha256&&dr.source.carrier_commit===E.carrier_commit&&dr.object.carrier_commit===E.carrier_commit);
  C("target."+name+".descriptor_full_maps",eq(dr.full_public_types,t.full_public_types)&&eq(dr.full_expanded_types,t.full_expanded_types)&&eq(dr.observed_axioms,t.observed_axioms));
  C("target."+name+".descriptor_pending_not_ready",dr.readiness===false&&dr.intake_review===null&&dr.trace===null&&dr.canonical_replay_key===null);
  C("target."+name+".three_actual_PASS_receipts",t.stage_observations.length===3&&eq(t.stage_observations.map(x=>x.kind),["compile","replay","audit"])&&t.accepted_module.stage_receipts.length===3&&t.accepted_module.stage_receipts.every(x=>x.status==="PASS"));
  for(const [j,s]of t.stage_observations.entries()){
   const after=j===0?{...objects,[t.module]:t.object}:objects;
   C("stage."+s.name+".same_sources_and_cumulative_object",eq(s.source_hashes_before,expectedSources)&&eq(s.source_hashes_after,expectedSources)&&eq(s.object_hashes_before,objects)&&eq(s.object_hashes_after,after));
   C("stage."+s.name+".success_and_limits",s.status==="PASS"&&s.returncode===0&&s.timed_out===false&&s.interrupted===false&&s.warning_seen===false&&eq(s.cpu_affinity,[0])&&s.address_space_limit_bytes===8589934592&&s.aggregate_wall_seconds>=lastWall&&s.aggregate_wall_seconds<1200&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
   C("stage."+s.name+".actual_saved_original_record",eq(s,O.stages[i*3+j]));
   objects=after;lastWall=s.aggregate_wall_seconds;
  }
 }
 C("native_attempt.all18_receipts_and_objects",E.native_attempt_expected.receipts.length===18&&eq(E.native_attempt_expected.produced_objects,objects)&&E.native_attempt_expected.aggregate_wall_seconds>=lastWall&&E.native_attempt_expected.aggregate_wall_seconds<1200);
 C("descriptor.no_synthetic_trace_or_custody",R.status==="ORIGINAL_CARRIER_BOUND_INTAKE_PENDING"&&R.readiness===false&&R.restoration_ready===false&&R.intake_review===null&&R.trace===null&&R.canonical_replay_key===null);
 C("descriptor.exact_six_ten_eighteen",R.accepted_module_count===6&&R.accepted_endpoint_count===10&&R.accepted_stage_count===18&&R.modules.length===6);


 C("stream.fixed_chunk_constants",stream.includes("BYTES=8931630,PART=2097152,COUNT=5,LAST=543022")&&stream.includes('blob 8931630\\0')&&stream.includes(E.archiveSHA));
 C("stream.ordered_hash_and_final_guards",["state.next_index<COUNT","pin.index===i&&pin.offset===i*PART&&pin.bytes===length","sha256===pin.sha256&&git_blob===pin.git_blob","state.bytes===BYTES&&state.next_index===COUNT&&state.receipts.length===COUNT"].every(x=>stream.includes(x)));
 C("zip.fixed_current_case_and_member_cap",zip.includes("MAX_MEMBERS=237")&&zip.includes("expected.bytes===8931630")&&zip.includes(E.archiveSHA));
 C("zip.ordinary_selected_cap_no_exception",zip.includes("const selectedLimit=()=>PART;")&&!zip.includes("2243912")&&!review.includes("2243912")&&review.includes("member.bytes_data.length>2097152"));
 C("zip.all_six_object_pins",E.targets.every(t=>zip.includes('"'+t.object.sha256+'"')&&zip.includes('"bytes":'+t.object.bytes)&&zip.includes("actual-target-files/"+t.module.replaceAll(".","/")+".olean")));
 C("zip.common_resource_limits",zip.includes("MAX_ARCHIVE=64*1024*1024,MAX_MEMBER=64*1024*1024,MAX_TOTAL=256*1024*1024")&&zip.includes("PART=2*1024*1024"));
 C("storage.API_cap_and_fixed_inventory",storage.includes('b.length>16777216')&&storage.includes("S.caps.api_response_bytes===16777216")&&storage.includes("S.caps.zip_members===237")&&storage.includes("S.caps.carrier_files===252")&&storage.includes("S.caps.copier_wall_seconds===1200"));
 C("storage.exact_transport_four_files_not_five_chunks",storage.includes('paths.length===4')&&storage.includes('"exact_four_api_metadata_inputs"'));
 C("storage.actual_original_success_identity",storage.includes('run.id===E.run')&&storage.includes('run.conclusion==="success"')&&storage.includes('job.id===E.job')&&storage.includes('job.conclusion==="success"')&&storage.includes('artifact.id===E.artifact'));
 C("storage.canonical_base64_decoder_kept",regions[6][0]===regions[6][1]);
 C("reader.fixed_carrier_and_counts",reader.includes(E.carrier_commit)&&reader.includes("member_count===237&&I.expected.required_members.length===104"));
 C("reader.five_ordered_parts",reader.includes('state.phase==="receiving"&&index===state.input.stream.next_index')&&reader.includes('state.input.stream.next_index===5'));
 const singleGuard=reader.indexOf('state.phase==="ready"&&state.core_invocations===0'),setOnce=reader.indexOf('state.core_invocations=1;state.phase="verifying"'),invoke=reader.indexOf('const result=reviewSixProfilesOriginal(I,U)');
 C("reader.fail_closed_single_core_invocation",singleGuard>=0&&setOnce>singleGuard&&invoke>setOnce&&reader.includes('state.phase=result.checks_failed===0?"verified":"failed"')&&reader.includes('state.phase="failed_exception"'));
 C("reader.no_original_or_native_operations",reader.includes("original_artifact_endpoint_requests:0,original_job_log_endpoint_requests:0,proof_native_commands:0"));
 const fixedMatch=review.match(/ const fixed=(\{[^\n]+\});/),expectedMatch=review.match(/ const expectedPin=(\{[^\n]+\});/);
 C("core.fixed_original_literal",!!fixedMatch&&eq(JSON.parse(fixedMatch[1]),{run:E.run,job:E.job,head:E.head,artifact:E.artifact,bytes:E.archiveBytes,sha256:E.archiveSHA}));
 C("core.fixed_expected_literal",!!expectedMatch&&eq(JSON.parse(expectedMatch[1]),K.expected_binding));
 C("core.authenticates_saved_full_original",review.includes('prior.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"')&&review.includes("prior.full_cohort_native_acceptance===true")&&review.includes("prior.partial_acceptance_verified===false"));
 C("core.all_six_full_ten_eighteen_guards",review.includes('C("full_cohort_counts_and_zero_old_work"')&&review.includes("COHORT.endpoint_count===10")&&review.includes("COHORT.strict_compilations===6")&&review.includes("COHORT.official_same_object_replays===6")&&review.includes("COHORT.native_processes===18")&&review.includes("N.receipts.length===18"));
 C("core.all_old_work_zero_guards",review.includes("COHORT.old_module_builds===0")&&review.includes("COHORT.old_module_replays===0")&&review.includes("COHORT.new_tool_builds===0")&&review.includes("COHORT.canonical_verifier_invoked===false"));
 C("core.old5_restoration_count_kept",review.includes("D.old_module_count===5&&E.old_module_count===5")&&review.includes("D.source_object_files===10&&E.old_source_object_files===10")&&review.includes("D.old_builds===0&&D.old_replays===0"));
 C("core.same_object_cumulative_success",review.includes('eq(r.object_hashes_before,objectState)&&eq(r.object_hashes_after,expectedAfter)')&&review.includes('eq(objectState,expectedObjects)&&eq(objectState,N.produced_objects)'));
 C("core.complete_type_and_axiom_guard_reused",regions[3][0]===regions[3][1]&&regions[4][0]===regions[4][1]);
 C("core.resource_guard_kept",review.includes("r.address_space_limit_bytes===8589934592")&&review.includes("eq(r.cpu_affinity,[0])")&&review.includes("r.aggregate_wall_seconds<1200")&&review.includes('r.environment.LEAN_NUM_THREADS==="1"'));
 C("core.no_failed_receipt_in_success_partition",!review.includes("const failedSaved=")&&!review.includes('J("stages/02-compile.json")')&&review.includes('failed_stages:[]'));
 C("core.failed_checks_block_restoration",review.includes('status:failed.length?"FAILED":"ORIGINAL_BYTES_AND_EIGHTEEN_ACCEPTED_RECEIPTS_VERIFIED"')&&review.includes("restoration_ready:failed.length===0"));
 C("core.no_new_math_credit",review.includes("new_native_calls:0,accepted_proof_reexecutions:0,new_mathematical_credit:0"));
 for(const [name,r]of Object.entries(I.docs))record(r,"doc."+name);
 for(const [name,r]of Object.entries(I.core_frames))record(r,"core_frame."+name);
 const FD=J(I.docs["FINAL_BINDING_DELTA.json"]);
 C("final.exact_two_documentary_frames",FD.frames.length===2&&FD.semantic_fields.length===10&&eq(FD.changed_existing_paths,["CONTROL_REVIEW_CONTRACT.json","PREPARATION.json"]));
 const actualLeaves=[];
 function leaves(a,b,path=[]){if(eq(a,b))return;if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)||Array.isArray(b)){actualLeaves.push({path,before:a,after:b});return;}for(const k of new Set([...Object.keys(a),...Object.keys(b)]))leaves(a[k],b[k],[...path,k]);}
 for(const f of FD.frames){
  const before=I.core_frames[f.file],after=f.file==="CONTROL_REVIEW_CONTRACT.json"?I.contract:I.docs[f.file];C("final."+f.file+".complete_raw_frames",f.before===before.content&&f.after===after.content);
  pin(f.before,f.before_pin,"final."+f.file+".before_pin");pin(f.after,f.after_pin,"final."+f.file+".after_pin");
  const start=actualLeaves.length;leaves(JSON.parse(f.before),JSON.parse(f.after));for(let i=start;i<actualLeaves.length;i++)actualLeaves[i].file=f.file;
 }
 C("final.exact_recorded_ten_leaves",eq(actualLeaves.map(x=>({file:x.file,path:x.path,before:x.before,after:x.after})),FD.semantic_fields));
 C("final.only_core_null_bindings",FD.semantic_fields.every(x=>x.before===null&&x.after===core));
 C("final.zero_executable_input_descriptor_change",FD.executable_changes===0&&FD.input_changes===0&&FD.expected_changes===0&&FD.pending_descriptor_changes===0&&FD.intake_invocations===0&&FD.raw_chunk_reads===0);
 const bc=I.comparisons.core_to_binding,fc=I.comparisons.binding_to_final;
 C("final.actual_core_binding_diff",eq(bc.files.filter(x=>x.status==="modified").map(x=>x.filename.split("/").at(-1)).sort(),["CONTROL_REVIEW_CONTRACT.json","PREPARATION.json"])&&eq(bc.files.filter(x=>x.status==="added").map(x=>x.filename.split("/").at(-1)).sort(),["CORE_FILE_PINS.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"]));
 C("final.actual_receipt_only_child",fc.files.length===1&&fc.files[0].status==="added"&&fc.files[0].filename===I.candidate.prefix+"/PUBLICATION_READBACK.json"&&eq(fc.commits,[final]));
 C("preparation.not_invoked",J(I.docs["PREPARATION.json"]).status==="PREPARED_NOT_INVOKED");
 C("review.no_production_no_original_no_binary_no_ref",I.production_invocations===0&&I.original_requests===0&&I.binary_body_reads===0&&I.ref_mutations===0);
 for(const [k,v]of Object.entries(K.operations))C("candidate.operations."+k,v===0);
 return {schema:"p196-r126-six-profiles-current-intake-static-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,scope:K.scope,component_substitutions:D.files.map(f=>({name:f.current_name,count:f.substitutions.length})),inspected_regions:regions.map(([before,after,normalization],i)=>({name:F.bindings[i].name,normalization,bytes:H.pin(after).bytes,unchanged:before===after})),production_verifier_invocations:0,storage_validator_invocations:0,reader_invocations:0,chunk_body_reads:0,original_endpoint_requests:0,native_commands:0,ref_mutations:0};
})
