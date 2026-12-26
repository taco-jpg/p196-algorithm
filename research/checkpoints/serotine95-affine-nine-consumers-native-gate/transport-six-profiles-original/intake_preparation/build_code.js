function buildSixProfilesCode(records,config,expectedBinding,expected,H){
 const outputs={},deltas=[],checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const pairs=[["nine_fourteen_archive_stream.js","six_profiles_archive_stream.js"],["bounded_zip_nine_fourteen.js","bounded_zip_six_profiles.js"],["review_nine_fourteen_chunk_storage.js","review_six_profiles_chunk_storage.js"],["review_nine_fourteen_original.js","review_six_profiles_original.js"],["nine_fourteen_intake_reader.js","six_profiles_intake_reader.js"]];
 const oldSHA="3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58",newSHA=expected.archiveSHA;
 const modules=expected.targets.map(t=>t.module),objects=Object.fromEntries(expected.targets.map(t=>["actual-target-files/"+t.module.replace(/\./g,"/")+".olean",t.object]));
 const commonRenames=[["makeNineFourteenArchiveStream","makeSixProfilesArchiveStream"],["makeBoundedNineFourteenZipReader","makeBoundedSixProfilesZipReader"],["reviewNineFourteenChunkStorage","reviewSixProfilesChunkStorage"],["reviewNineFourteenTransportControls","reviewSixProfilesTransportControls"],["reviewNineFourteenOriginal","reviewSixProfilesOriginal"],["nineFourteenObservedAxioms","sixProfilesObservedAxioms"],["makeNineFourteenIntakeReader","makeSixProfilesIntakeReader"],["p196-nine-fourteen-","p196-six-profiles-"],["original-nine-fourteen-","original-six-profiles-"],["original_nine_fourteen_","original_six_profiles_"],["transport-nine-fourteen-original","transport-six-profiles-original"]];
 for(const [oldName,newName] of pairs){
  const baseline=records["baseline/"+oldName].content;let text=baseline;const frames=[];
  const patch=(before,after,label,count=1)=>{const found=text.split(before).length-1;if(found!==count)throw Error(newName+" "+label+" expected "+count+" occurrences, got "+found);if(before===after)throw Error("Identical patch "+label);frames.push({label,before,after,occurrences:count});text=text.split(before).join(after);};
  const line=(prefix,after,label)=>{const xs=text.split("\n").filter(x=>x.startsWith(prefix));if(xs.length!==1)throw Error("Expected unique line "+newName+" "+prefix);patch(xs[0],after,label);};
  if(oldName==="nine_fourteen_archive_stream.js"){
   patch("BYTES=7573863,PART=2097152,COUNT=4,LAST=1282407","BYTES=8931630,PART=2097152,COUNT=5,LAST=543022","exact five chunk fixed constants");
   patch(oldSHA,newSHA,"exact archive SHA");
   patch("blob 7573863","blob 8931630","virtual archive Git prefix");
  }
  if(oldName==="bounded_zip_nine_fourteen.js"){
   patch("MAX_MEMBERS=171","MAX_MEMBERS=237","exact named directory bound");
   patch(' const SELECTED_OBJECT="actual-target-files/P196/Actual196NongrowthAdjacency/NineFourteenTenTwoIncomingProfile.olean",SELECTED_OBJECT_BYTES=2243912;\n const selectedLimit=p=>p===SELECTED_OBJECT?SELECTED_OBJECT_BYTES:PART;'," const SELECTED_OBJECTS="+JSON.stringify(objects)+";\n const selectedLimit=()=>PART;","remove sole oversized exception; exact six ordinary-cap objects");
   patch('expected.bytes===7573863&&expected.sha256==="3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58","FIXED_NINE_FOURTEEN_ARCHIVE"','expected.bytes===8931630&&expected.sha256==="'+newSHA+'","FIXED_SIX_PROFILES_ARCHIVE"',"exact current archive case");
   patch('  need(selected.includes(SELECTED_OBJECT)&&map.members[SELECTED_OBJECT]?.bytes===SELECTED_OBJECT_BYTES&&map.members[SELECTED_OBJECT]?.sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273","FIXED_NINE_FOURTEEN_OBJECT");','  need(Object.keys(SELECTED_OBJECTS).length===6&&Object.entries(SELECTED_OBJECTS).every(([path,pin])=>selected.includes(path)&&pin.bytes<=PART&&map.members[path]?.bytes===pin.bytes&&map.members[path]?.sha256===pin.sha256),"FIXED_SIX_PROFILES_OBJECTS");',"fixed six object pins under common selected cap");
  }
  if(oldName==="review_nine_fourteen_chunk_storage.js"){
   patch("run-51948507121-1","run-51951601528-1","exact carrier evidence path");
   patch(oldSHA,newSHA,"exact archive SHA");
   patch('"ee7618455d10b160b00b829eb29834b5c6854233"','"468ca7b925884fe5b3a41a4730b4a1e06f8c726e"',"current storage contract origin");
   const p=records["current/STORAGE_CONTRACT.json"];
   patch('I.storageContractFile.bytes===9802&&I.storageContractFile.sha256==="a1164af7d5b19b5ce62b9cc31c497e9e01c3eda4604d45811ad801e434dc9d5c"&&I.storageContractFile.git_blob==="a5607d23444044eff7c1a5be3501b6ee248a2cfc"','I.storageContractFile.bytes==='+p.bytes+'&&I.storageContractFile.sha256==="'+p.sha256+'"&&I.storageContractFile.git_blob==="'+p.git_blob+'"',"exact complete current storage contract pin");
   patch("===171","===237","exact member count uses",2);patch("<=171","<=237","named maximum members",1);
   patch("===185","===252","producer carrier limit",1);patch("<=185","<=252","inventory carrier bounds",2);
   patch("7573863","8931630","fixed archive size",6);
   patch("K.chunk_count===4&&Array.isArray(K.chunks)&&K.chunks.length===4","K.chunk_count===5&&Array.isArray(K.chunks)&&K.chunks.length===5","five chunk header fields");
   patch(".original_zip_chunk_count===4",".original_zip_chunk_count===5","inventory and receipt chunk counts",2);
   patch("i<4","i<5","exact five part loop");
   patch("i===3?1282407:2097152","i===4?543022:2097152","exact last fifth chunk");
   patch('run.conclusion==="failure"','run.conclusion==="success"',"original run successful conclusion");
   patch('job.conclusion==="failure"','job.conclusion==="success"',"original job successful conclusion");
   patch("Array.from({length:4}","Array.from({length:5}","all five chunk inventory paths");
   patch("I.map.member_count+12","I.map.member_count+13","fixed thirteen nonmember carrier records");
  }
  if(oldName==="review_nine_fourteen_original.js"){
   line(" const fixed="," const fixed="+JSON.stringify({run:expected.run,job:expected.job,head:expected.head,artifact:expected.artifact,bytes:expected.archiveBytes,sha256:expected.archiveSHA})+";","fixed original six-success case");
   line(" const expectedPin="," const expectedPin="+JSON.stringify(expectedBinding)+";","separate immutable expectation binding");
   line(' C("fixed_partial_acceptance_selection",',' C("fixed_full_acceptance_selection",E.targets.length===6&&eq(E.targets.map(t=>t.module),'+JSON.stringify(modules)+')&&E.targets.every((t,i)=>t.index===i+1)&&E.targets.reduce((n,t)=>n+t.endpoints.length,0)===10&&E.failed_module===null&&E.failed_stage_observation===null&&eq(E.unattempted_modules,[])&&E.scope_expected.targets.length===6);',"full six targets ten endpoints selection");
   patch("a6ba29137887546c808cbf3a32438a953c84978c",config.carrier,"exact immutable current carrier");
   line(' C("original_partial_acceptance_identity",',' C("original_full_acceptance_identity",prior.schema==="p196-root95-original-native-transcript-review-v1"&&prior.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&prior.transcript_valid===true&&prior.partial_acceptance_verified===false&&prior.full_cohort_native_acceptance===true&&prior.original_job_conclusion==="success"&&prior.identity.run_id===fixed.run&&prior.identity.job_id===fixed.job&&prior.identity.run_attempt===1&&prior.identity.head===fixed.head);',"truthful full original success identity");
   line(' C("original_acceptance_partition",',' C("original_acceptance_partition",prior.accepted_module_count===6&&prior.accepted_endpoint_count===10&&prior.native_stage_count===18&&prior.checks_failed===0&&eq(prior.blockers,[])&&eq(prior.partition,E.original_partition)&&eq(prior.accepted,E.targets.map(t=>t.accepted_module))&&eq(prior.stages,E.targets.flatMap(t=>t.stage_observations))&&eq(prior.partition.accepted,E.targets.map(t=>t.module))&&eq(prior.partition.failed,[])&&eq(prior.partition.incomplete_unaccepted,[])&&eq(prior.partition.unattempted,[])&&eq(prior.failed_stages,[]));',"all eighteen original stages and empty failure partition");
   patch('C("four_streamed_chunks",I.stream.finished===true&&I.stream.next_index===4&&I.stream.receipts.length===4','C("five_streamed_chunks",I.stream.finished===true&&I.stream.next_index===5&&I.stream.receipts.length===5',"five stream completion receipts");
   patch("i<4","i<5","all five chunk joins");patch("i===3?1282407:2097152","i===4?543022:2097152","exact fifth final size");
   patch("completed_indices,[0,1,2,3]","completed_indices,[0,1,2,3,4]","exact five completed read indices");
   patch("actual_get_min>=4","actual_get_min>=5","at least one actual saved read per five parts");
   patch("===27","===104","exact selected member count",3);
   line('  if(!(member.bytes_data instanceof Uint8Array)','  if(!(member.bytes_data instanceof Uint8Array)||member.bytes_data.length>2097152)throw Error("MISSING_BOUNDED_ORIGINAL_BYTES_"+p);',"remove oversized selected object exception");
   patch('FR=J("stages/02-compile.json"),FE=J("phase-execute-failure.json"),','COHORT=J("accepted-targets.json"),',"successful cohort receipt replaces failed stage inputs");
   patch("Z.length<=171","Z.length<=237","exact current directory bound");
   line(' C("uploader_observation_not_fabricated",',' C("directory_count_is_actual_saved_transport_metadata",E.observed_uploader_file_count===null&&E.actual_directory_count===237&&I.transportReceipt.original_member_count===E.actual_directory_count);',"use actual saved directory count without uploader fabrication");
   patch('"unaccepted_receipts_objects_and_synthetic_traces_absent"','"failed_execute_receipt_and_synthetic_traces_absent"',"truthful success absence label");
   patch("ID.full_cohort_acceptance_present===false","ID.full_cohort_acceptance_present===true","actual full-cohort identity",2);
   line(' C("full_cohort_acceptance_absent",',' C("full_cohort_acceptance_present",Z.some(z=>z.path==="accepted-targets.json")&&ID.full_cohort_acceptance_present===true&&eq(COHORT,E.cohort_receipt_expected)&&eq(COHORT.modules,acceptedByModule));',"exact all-target accepted receipt");
   line(' C("failed_second_compile_and_phase",',' C("full_cohort_counts_and_zero_old_work",COHORT.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&COHORT.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit"&&COHORT.source_commit===E.head&&COHORT.original_source_packet_commit===E.original_snapshot&&COHORT.scope_sha256===M("controls/scope.json").sha256&&COHORT.dependency_context_sha256===E.context_sha256&&COHORT.endpoint_count===10&&COHORT.explicit_imported_types===10&&COHORT.strict_compilations===6&&COHORT.official_same_object_replays===6&&COHORT.native_processes===18&&COHORT.old_source_object_files_unchanged===10&&COHORT.old_module_builds===0&&COHORT.old_module_replays===0&&COHORT.old_mathematical_credit===0&&COHORT.new_tool_builds===0&&COHORT.new_trace_files===0&&COHORT.new_ledger_entries===0&&COHORT.canonical_verifier_invoked===false&&COHORT.canonical_replay_ledger_used===false);',"six compile/replay audits and zero old work success contract");
   line(' C("attempt_one_accepted_then_failure",',' C("attempt_all_six_accepted",N.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&N.native_stage_count===18&&N.mode==="standalone"&&eq(N,E.native_attempt_expected)&&eq(N.completed_modules,E.targets.map(t=>t.module))&&N.receipts.length===18&&eq(N.receipts,E.targets.flatMap(t=>acceptedByModule[t.module].stage_receipts))&&eq(N.produced_objects,expectedObjects));',"all eighteen original receipts all six objects");
   const start=text.indexOf(" const failedSaved="),end=text.indexOf("\n const metadataPin=",start);if(start<0||end<start)throw Error("Missing failed-tail frame");
   patch(text.slice(start,end),' C("original_attempt_finished_after_all_accepted_stages",eq(objectState,expectedObjects)&&eq(objectState,N.produced_objects)&&N.aggregate_wall_seconds>=priorAggregate&&N.aggregate_wall_seconds<1200&&COHORT.aggregate_wall_seconds>=priorAggregate&&COHORT.aggregate_wall_seconds<=N.aggregate_wall_seconds);\n',"replace failed-only tail with complete cumulative success object and wall checks");
   patch("ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED","ORIGINAL_BYTES_AND_EIGHTEEN_ACCEPTED_RECEIPTS_VERIFIED","full eighteen receipt report status");
   patch("accepted_module_count:1,accepted_endpoint_count:1","accepted_module_count:6,accepted_endpoint_count:10","actual selected report cardinalities");
   patch('modules,cohort_receipt:null,failed_second_compile:{native_acceptance:false,module:E.failed_module,stage_receipt:memberPin("stages/02-compile.json"),stage_started:memberPin("stages/02-compile.started.json"),stage_log:memberPin("logs/02-compile.log"),phase_failure:memberPin("phase-execute-failure.json")},','modules,cohort_receipt:memberPin("accepted-targets.json"),failed_stages:[],',"actual successful cohort receipt; no fabricated failure");
   patch('original_cohort_status:"FAILED_FIRST_MODULE_ACCEPTED"','original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS"',"truthful original full success partition");
  }
  if(oldName==="nine_fourteen_intake_reader.js"){
   patch("a6ba29137887546c808cbf3a32438a953c84978c",config.carrier,"exact saved carrier");
   patch("member_count===171&&I.expected.required_members.length===27","member_count===237&&I.expected.required_members.length===104","named full member and selection counts");
   patch("bytes:7573863","bytes:8931630","exact current archive length");patch(oldSHA,newSHA,"exact current archive SHA");
   patch("ORDERED_FOUR_CHUNKS_ONLY","ORDERED_FIVE_CHUNKS_ONLY","five part order diagnostic");
   patch('next_index===4,"FOUR_CHUNKS_REQUIRED"','next_index===5,"FIVE_CHUNKS_REQUIRED"',"five part finish guard");
  }
  for(const [before,after]of commonRenames){const n=text.split(before).length-1;if(n)patch(before,after,"named case symbol/schema: "+before,n);}
  let inverse=text;for(const f of frames.slice().reverse()){const n=inverse.split(f.after).length-1;if(n!==f.occurrences)throw Error(newName+" inverse occurrence mismatch "+f.label+" got "+n+" expected "+f.occurrences);inverse=inverse.split(f.after).join(f.before);}
  C(newName+" complete inverse",inverse===baseline);C(newName+" expected complete baseline",H(baseline).git_blob===records["baseline/"+oldName].git_blob);
  new Function(text);C(newName+" declaration syntax parses without invocation",true);
  outputs[newName]=text;deltas.push({baseline_name:oldName,current_name:newName,baseline_origin:{commit:records["baseline/"+oldName].commit,path:records["baseline/"+oldName].path,...H(baseline)},baseline_text:baseline,current_pin:H(text),substitutions:frames,complete_forward_and_inverse:true});
 }
 return {outputs,deltas,checks};
}
