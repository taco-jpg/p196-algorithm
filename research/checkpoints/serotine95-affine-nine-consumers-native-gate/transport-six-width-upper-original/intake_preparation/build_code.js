function buildSixWidthUpperIntakeCode(inputs,config,expectedPin,H){
 const files={},deltas={},checks=[],C=(name,p)=>checks.push({name,pass:p===true}),E=config.expected,storage=inputs["current/STORAGE_CONTRACT.json"],storagePin=H(storage.content);
 const names={"six_profiles_archive_stream.js":"six_width_upper_archive_stream.js","bounded_zip_six_profiles.js":"bounded_zip_six_width_upper.js","review_six_profiles_chunk_storage.js":"review_six_width_upper_chunk_storage.js","review_six_profiles_original.js":"review_six_width_upper_original.js","six_profiles_intake_reader.js":"six_width_upper_intake_reader.js"};
 const exceptionPath="actual-target-files/P196/Actual196NongrowthAdjacency/SixteenNineSmallFivePredecessorProfile.olean";
 const exception={bytes:4081912,carrier_path:"members/"+exceptionPath,compressed_bytes:1344332,compression:8,crc32:"0d75e5eb",git_blob:"47332c8dd7f7949d8a8c9019c00dbfc9c8a07075",sha256:"4d6b5868704686a91f2a512eac029cfe1610e4bb6fc0a6bac543c97ccf147b99"};
 for(const [oldName,newName] of Object.entries(names)){
  const before=inputs["baseline/"+oldName].content;let text=before;const frames=[];
  const replace=(a,b,all=false)=>{const n=text.split(a).length-1;if(!n||(!all&&n!==1))throw Error("Nonunique or missing frame "+oldName+" "+n+" "+a.slice(0,100));text=all?text.split(a).join(b):text.replace(a,b);frames.push({before:a,after:b,occurrences:n});};
  const maybe=(a,b)=>{if(text.includes(a))replace(a,b,true);};
  for(const [a,b]of [["SixProfiles","SixWidthUpper"],["sixProfiles","sixWidthUpper"],["six-profiles","six-width-upper"],["six_profiles","six_width_upper"],["SIX_PROFILES","SIX_WIDTH_UPPER"],["51951601528","51988287411"],["160624519643","160740357438"],["55cbc049f22b30ff17e05409929050b1ca1ec502","69d3144b6272c143248d405166be63b25fd41235"],["17913401676","17927417126"],["8931630","10791069"],["9cb1cad23ffc696f8852bf1934c5e4d510757b18ae997c980574d153bfe789a1","549551210c77f1e4ed280ddbc426806f1b892b6cc63d159cf9d6683b322d1910"],["a94f74f820dde2862a1069d4cd0b58394ddc7e56","0aab075511a3063f1fa881e2de0ae178ff12b0ff"]])maybe(a,b);
  if(oldName==="six_profiles_archive_stream.js"){replace("COUNT=5,LAST=543022","COUNT=6,LAST=305309");maybe("NINE_FOURTEEN","SIX_WIDTH_UPPER");maybe("nine-fourteen","six-width-upper");}
  if(oldName==="bounded_zip_six_profiles.js"){
   replace("MAX_MEMBERS=237","MAX_MEMBERS=256");
   const start=text.indexOf(" const SELECTED_OBJECTS="),end=text.indexOf("\n const need=",start),old=text.slice(start,end),objects=Object.fromEntries(E.targets.map(t=>["actual-target-files/"+t.module.replace(/\./g,"/")+".olean",t.object]));
   replace(old," const SELECTED_OBJECTS="+JSON.stringify(objects)+";\n const EXCEPTION_PATH="+JSON.stringify(exceptionPath)+",EXCEPTION="+JSON.stringify(exception)+";\n const selectedLimit=(path,entry)=>path===EXCEPTION_PATH&&entry&&Object.keys(EXCEPTION).every(k=>entry[k]===EXCEPTION[k])?EXCEPTION.bytes:PART;");
   replace("pin.bytes<=PART&&map.members[path]?.bytes===pin.bytes","pin.bytes<=selectedLimit(path,map.members[path])&&map.members[path]?.bytes===pin.bytes");
   replace("map.members[p].bytes<=selectedLimit(p)","map.members[p].bytes<=selectedLimit(p,map.members[p])");replace("e.bytes<=selectedLimit(path)","e.bytes<=selectedLimit(path,e)");
  }
  if(oldName==="review_six_profiles_chunk_storage.js"){
   replace('"468ca7b925884fe5b3a41a4730b4a1e06f8c726e",SP',JSON.stringify(storage.commit)+",SP");
   replace('I.storageContractFile.bytes===12986&&I.storageContractFile.sha256==="7558ba3e2fa1f2ce955a6c4f2921c395051ae251adcd8e5e5f5f0268e3822325"&&I.storageContractFile.git_blob==="205ea813384433741b994db65d2a837bdae6c8a9"',"I.storageContractFile.bytes==="+storagePin.bytes+"&&I.storageContractFile.sha256==="+JSON.stringify(storagePin.sha256)+"&&I.storageContractFile.git_blob==="+JSON.stringify(storagePin.git_blob));
   replace("S.caps.zip_members===237&&S.caps.carrier_files===252","S.caps.zip_members===256&&S.caps.carrier_files===272");
   replace("K.chunk_count===5&&Array.isArray(K.chunks)&&K.chunks.length===5","K.chunk_count===6&&Array.isArray(K.chunks)&&K.chunks.length===6");
   replace("for(let i=0;i<5;i++)","for(let i=0;i<6;i++)");replace("(i===4?543022:2097152)","(i===5?305309:2097152)");
   replace("F.original_zip_chunk_count===5","F.original_zip_chunk_count===6");replace("R.original_zip_chunk_count===5","R.original_zip_chunk_count===6");
   replace("Object.keys(F.files).length+2<=252","Object.keys(F.files).length+2<=272",true);replace("M.member_count===237&&M.member_count<=237","M.member_count===256&&M.member_count<=256");
   replace('C("root_and_independent_reviews_exact",object(root)&&eq(root,E.transport_request_activated.root_control_review_evidence)&&[root.root,root.independent].every(p=>object(p)&&hex(p.commit,40)&&typeof p.path==="string"&&p.path.length>0&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&hex(p.sha256,64)&&hex(p.git_blob,40)));',
    'C("actual_flat_root_archive_review_exact",object(root)&&eq(root,E.transport_request_activated.root_control_review_evidence)&&["commit","path","bytes","sha256","git_blob"].every(k=>root[k]===E.transport_root_control_review_file[k])&&root.commit==="8b23e3b6c04a62c13b1bcfdc53004ea03a63d985"&&root.status==="PASS"&&root.checks_passed===327&&root.checks_failed===0&&root.final_commit==="4f86067e9ed3740931e7930a1ec043d3a5b0a8ee");');
   replace("Array.from({length:5}","Array.from({length:6}");replace("Object.keys(F.files).length===I.map.member_count+13","Object.keys(F.files).length===I.map.member_count+14");
  }
  if(oldName==="review_six_profiles_original.js"){
   const epStart=text.indexOf(" const expectedPin="),epEnd=text.indexOf("\n const authenticate",epStart);
   replace(text.slice(epStart,epEnd)," const expectedPin="+JSON.stringify(expectedPin)+";");
   replace('["P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.NineNineAffineIncomingProfile","P196.Actual196NongrowthAdjacency.FourNineFourteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"]',JSON.stringify(E.targets.map(t=>t.module)));
   replace(' C("fixed_immutable_carrier",',' const EXCEPTION_PATH='+JSON.stringify(exceptionPath)+",EXCEPTION="+JSON.stringify(exception)+';\n const selectedLimit=(path,entry)=>path===EXCEPTION_PATH&&entry&&Object.keys(EXCEPTION).every(k=>entry[k]===EXCEPTION[k])?EXCEPTION.bytes:2097152;\n C("fixed_selected_limit_policy",E.selected_default_max_bytes===2097152&&E.selected_object_max_bytes===2097152&&E.selected_compressed_max_bytes===2097152&&eq(E.selected_object_exceptions,{[EXCEPTION_PATH]:EXCEPTION}));\n const archiveAuthority=authenticate(I.archiveRootControlReviewFile,E.transport_root_control_review_file,"saved_current_archive_control_review");\n C("actual_current_archive_authority",archiveAuthority.schema==="p196-independent-original-archive-control-review-v1"&&archiveAuthority.status==="PASS"&&archiveAuthority.reviewed_commit==="81b369c96ade7dc673e9a04f2e891a77fb94aab8"&&archiveAuthority.checks_passed===327&&archiveAuthority.checks_failed===0&&eq(archiveAuthority.blockers,[]));\n C("prior_unknown_is_not_reexecuted",E.baseline_control_history.core==="4ee1799622b4580fa5ccf17d07059faa68025357"&&E.baseline_control_history.production_status==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT_NO_RETRY"&&E.baseline_control_history.prior_unknown_intake_invoked===false);\n C("fixed_immutable_carrier",');
   replace('"five_streamed_chunks"','"six_streamed_chunks"');replace("I.stream.next_index===5&&I.stream.receipts.length===5","I.stream.next_index===6&&I.stream.receipts.length===6");
   replace("for(let i=0;i<5;i++)","for(let i=0;i<6;i++)");replace("(i===4?543022:2097152)","(i===5?305309:2097152)");
   replace("eq(I.chunkReadLedger.completed_indices,[0,1,2,3,4])","eq(I.chunkReadLedger.completed_indices,[0,1,2,3,4,5])");replace("I.chunkReadLedger.actual_get_min>=5","I.chunkReadLedger.actual_get_min>=6");
   replace("member.bytes_data.length>2097152","member.bytes_data.length>selectedLimit(p,map)");replace("Z.length<=237","Z.length<=256");
   replace("E.observed_uploader_file_count===null&&E.actual_directory_count===237","E.observed_uploader_file_count===256&&E.actual_directory_count===256");
   replace("COHORT.old_source_object_files_unchanged===10","COHORT.old_source_object_files_unchanged===12");
   replace('"five_original_import_context",D.old_module_count===5&&E.old_module_count===5&&D.source_object_files===10&&E.old_source_object_files===10','"six_original_import_context",D.old_module_count===6&&E.old_module_count===6&&D.source_object_files===12&&E.old_source_object_files===12');
   replace('original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS",original_partition:','selected_limit_policy:{generic_uncompressed:2097152,generic_compressed:2097152,exact_object_exceptions:E.selected_object_exceptions},baseline_control_history:E.baseline_control_history,original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS",original_partition:');
  }
  if(oldName==="six_profiles_intake_reader.js"){replace("I.map.member_count===237","I.map.member_count===256");replace("ORDERED_FIVE_CHUNKS_ONLY","ORDERED_SIX_CHUNKS_ONLY");replace("state.input.stream.next_index===5","state.input.stream.next_index===6");replace("FIVE_CHUNKS_REQUIRED","SIX_CHUNKS_REQUIRED");}
  let inverse=text;for(const f of frames.slice().reverse()){const n=inverse.split(f.after).length-1;if(n!==f.occurrences)throw Error("Inverse multiplicity "+newName+" "+f.after.slice(0,80));inverse=inverse.split(f.after).join(f.before);}
  C(newName+" whole inverse",inverse===before);
  C(newName+" syntax",(()=>{try{new Function(text);return true;}catch(e){return false;}})());
  C(newName+" no binary endpoint or native operation",!/\bfetch\s*\(|https:|execSync|spawn\s*\(|child_process|Deno\.|process\.|require\s*\(/.test(text));
  files[newName]=text;deltas[newName]={baseline_name:oldName,baseline_pin:H(before),current_pin:H(text),complete_before:before,complete_after:text,frames};
 }
 C("five production source files",Object.keys(files).length===5);
 C("bounded generic and compressed caps retained",files["bounded_zip_six_width_upper.js"].includes("PART=2*1024*1024")&&files["bounded_zip_six_width_upper.js"].includes("compressed_bytes<=PART")&&files["review_six_width_upper_original.js"].includes("E.selected_default_max_bytes===2097152"));
 C("one exact exception shared by ZIP and full core",["bounded_zip_six_width_upper.js","review_six_width_upper_original.js"].every(n=>files[n].includes("EXCEPTION="+JSON.stringify(exception))&&files[n].includes("Object.keys(EXCEPTION).every(k=>entry[k]===EXCEPTION[k])")));
 C("whole expectation equality",Object.keys(E.selected_object_exceptions).length===1&&JSON.stringify(E.selected_object_exceptions[exceptionPath])===JSON.stringify(exception));
 C("unchanged one-core latch before execution",files["six_width_upper_intake_reader.js"].includes('state.core_invocations=1;state.phase="verifying";')&&files["six_width_upper_intake_reader.js"].includes('catch(error){state.phase="failed_exception";state.exception=String(error);throw error;}'));
 return{files,deltas,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,operations:{production_reader_invocations:0,production_verifier_invocations:0,decompressor_invocations:0,binary_reads:0,original_endpoint_requests:0,native_calls:0,ref_mutations:0}};
}
