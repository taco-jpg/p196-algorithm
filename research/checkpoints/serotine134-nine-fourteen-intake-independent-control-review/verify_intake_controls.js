"use strict";
function makeStreamingDigests(){
 const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298];
 const MAX_INPUT=64*1024*1024+64;
 const rotr=(x,n)=>(x>>>n)|(x<<(32-n)),rol=(x,n)=>(x<<n)|(x>>>(32-n));
 const need=(b,c)=>{if(!b)throw Error(c);};
 function create(kind){
  need(kind==="sha256"||kind==="sha1","DIGEST_KIND");
  return {kind,h:kind==="sha256"?[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]:[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],tail:[],total:0,finished:false};
 }
 function block(s,v,off,w){
  for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4,false);
  if(s.kind==="sha256"){
   for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))>>>0;}
   let[a,b,c,d,e,f,g,h]=s.h;
   for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
   const x=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }else{
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let[a,b,c,d,e]=s.h;
   for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}
   const x=[a,b,c,d,e];for(let i=0;i<5;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }
 }
 function update(s,data){
  need(data instanceof Uint8Array,"DIGEST_BYTES");need(!s.finished,"DIGEST_ALREADY_FINISHED");
  need(Number.isSafeInteger(s.total)&&s.total>=0&&s.total+data.length<=MAX_INPUT,"DIGEST_SIZE");
  need(Array.isArray(s.tail)&&s.tail.length<64,"DIGEST_TAIL");const w=new Uint32Array(80);let p=0;
  if(s.tail.length){const take=Math.min(64-s.tail.length,data.length);for(let i=0;i<take;i++)s.tail.push(data[i]);p=take;if(s.tail.length===64){const b=Uint8Array.from(s.tail);block(s,new DataView(b.buffer),0,w);s.tail=[];}}
  const v=new DataView(data.buffer,data.byteOffset,data.byteLength);
  while(p+64<=data.length){block(s,v,p,w);p+=64;}
  for(;p<data.length;p++)s.tail.push(data[p]);
  s.total+=data.length;return s;
 }
 function finish(s){
  need(!s.finished,"DIGEST_ALREADY_FINISHED");need(s.tail.length<64,"DIGEST_TAIL");
  const b=new Uint8Array(s.tail.length<56?64:128);b.set(s.tail);b[s.tail.length]=128;
  const v=new DataView(b.buffer);v.setUint32(b.length-8,Math.floor(s.total/0x20000000),false);v.setUint32(b.length-4,(s.total*8)>>>0,false);
  const w=new Uint32Array(80);for(let i=0;i<b.length;i+=64)block(s,v,i,w);
  s.finished=true;s.tail=[];return s.h.map(x=>x.toString(16).padStart(8,"0")).join("");
 }
 const table=new Uint32Array(256);for(let i=0;i<256;i++){let x=i;for(let k=0;k<8;k++)x=x&1?0xedb88320^(x>>>1):x>>>1;table[i]=x>>>0;}
 function crcUpdate(state,data){let c=state>>>0;for(let i=0;i<data.length;i++)c=table[(c^data[i])&255]^(c>>>8);return c>>>0;}
 function crcFinish(state){return (state^0xffffffff)>>>0;}
 function ascii(text){need([...text].every(c=>c.charCodeAt(0)<128),"NON_ASCII_PREFIX");return Uint8Array.from(text,c=>c.charCodeAt(0));}
 function gitCreate(size){need(Number.isSafeInteger(size)&&size>=0&&size<=64*1024*1024,"GIT_BLOB_SIZE");const s=create("sha1");update(s,ascii("blob "+size+"\0"));return s;}
 return {create,update,finish,crcUpdate,crcFinish,gitCreate};
}

const D=makeStreamingDigests();
function hashText(s){const bytes=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}const b=Uint8Array.from(bytes),a=D.create("sha256"),g=D.gitCreate(b.length);D.update(a,b);D.update(g,b);return{bytes:b.length,sha256:D.finish(a),git_blob:D.finish(g)};}

function verifyNineFourteenIntakeControls(A){
 const checks=[],C=(id,ok,evidence={})=>checks.push({id,status:ok===true?"PASS":"FAIL",evidence});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const parse=n=>JSON.parse(A.files[n].content),text=n=>A.files[n].content;
 const P=parse("PREPARATION.json"),L=parse("DEPENDENCIES.json"),Q=parse("SOURCE_DELTA.json"),I=parse("INTAKE_INPUTS.json"),E=parse("EXPECTED.json"),R=parse("RESTORATION_DESCRIPTOR_PENDING.json");
 const original=JSON.parse(A.dependencies.current_original_acceptance.content),outer=JSON.parse(A.dependencies.baseline_outer_actual_success.content),readback=parse("PUBLICATION_READBACK.json");
 const maps=Object.entries(A.files).concat(Object.entries(A.dependencies).map(([k,v])=>["dependency/"+k,v]));
 for(const [name,f]of maps){const h=hashText(f.content);C("authenticated_text:"+name,pinEq(h,f.pin)&&h.git_blob===f.reported_git,{commit:f.commit,path:f.path,pin:h});}
 C("current16_files",Object.keys(A.files).length===16);
 C("actual_baseline_success",outer.schema==="p196-outer-one-original-byte-intake-review-v1"&&outer.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&outer.checks_passed===518&&outer.checks_failed===0,{commit:A.dependencies.baseline_outer_actual_success.commit});
 C("fixed_current_core",P.core===A.identity.core&&A.identity.core==="f6b1a66f12e1f27c81d2a0378295230e48dff25d");
 C("fixed_final",A.identity.final==="d98ee6ca1cec8469b156d78e536cfd52429dd418");
 const currentFiles=["nine_fourteen_archive_stream.js","bounded_zip_nine_fourteen.js","review_nine_fourteen_chunk_storage.js","review_nine_fourteen_original.js","nine_fourteen_intake_reader.js"];
 C("five_exact_baselines",eq(Q.changes.map(c=>c.file),currentFiles)&&Q.changes.length===5);
 const operationCounts=[6,9,17,18,6],transforms=[];
 for(let i=0;i<Q.changes.length;i++){
  const q=Q.changes[i],b=A.dependencies["baseline/"+q.file],cur=A.files[q.file];
  C("baseline_complete_text:"+q.file,q.before_text===b.content&&pinEq(hashText(q.before_text),q.baseline)&&b.commit===q.baseline.commit&&b.path===q.baseline.path);
  C("delta_current_pin:"+q.file,pinEq(cur.pin,q.current));
  C("operation_count:"+q.file,q.operations.length===operationCounts[i]);
  let forward=b.content;
  for(const [j,op]of q.operations.entries()){
   const count=forward.split(op.before).length-1;
   C("exact_substitution:"+q.file+":"+j,count===op.count&&op.before.length>0&&op.after.length>0,{id:op.id,count:op.count});
   forward=forward.split(op.before).join(op.after);
  }
  let inverse=cur.content;
  for(const op of q.operations.slice().reverse()){
   const count=inverse.split(op.after).length-1;
   if(count!==op.count)C("inverse_occurrence:"+q.file+":"+op.id,false,{count,expected:op.count});
   inverse=inverse.split(op.after).join(op.before);
  }
  const ok=forward===cur.content&&inverse===b.content;
  C("complete_forward_inverse:"+q.file,ok&&q.inverse_exact===true);
  let syntax=true;try{new Function(cur.content);}catch(_){syntax=false;}
  C("syntax_only_no_invocation:"+q.file,syntax);
  C("no_external_actions:"+q.file,!/\b(?:fetch|require|exec|spawn|writeFile|readFile)\s*\(|^\s*import\s/m.test(cur.content));
  transforms.push({file:q.file,baseline:q.baseline,current:cur.pin,operations:q.operations.length,forward_exact:forward===cur.content,inverse_exact:inverse===b.content,syntax_only:syntax});
 }
 C("all56_substitutions",Q.changes.reduce((n,q)=>n+q.operations.length,0)===56);
 C("same3_helpers",eq(Q.untouched_dependencies,L.unchanged_helpers)&&L.unchanged_helpers.length===3);
 for(const h of L.unchanged_helpers){const d=A.dependencies["helper/"+h.name];C("helper_exact:"+h.name,d.commit===h.commit&&d.path===h.path&&pinEq(d.pin,h));}
 C("load_order_exact",eq(L.load_order,["evidence_utilities.js","streaming_digests.js","pako_inflate.min.js",...currentFiles]));
 for(const name of [...currentFiles,"INTAKE_INPUTS.json"]){
  C("preparation_role:"+name,pinEq(P.files[name],A.files[name].pin)&&pinEq(L.current_files[name],A.files[name].pin));
 }
 const directory=A.publication.directory;
 C("current_directory_exact",directory.length===16&&directory.every(f=>A.files[f.name]&&f.sha===A.files[f.name].pin.git_blob&&f.size===A.files[f.name].pin.bytes));
 const added=["AUTHOR_STATIC_CHECKS.json","DEPENDENCIES.json","PREPARATION.json","PUBLICATION_READBACK.json","README.md","SOURCE_DELTA.json","reproduce_source_delta.js"].map(x=>A.identity.prefix+"/"+x).sort(),comp=A.publication.core_to_final;
 C("core_to_final_documentary_only",comp.too_large!==true&&eq(comp.files.map(x=>x.filename||x.path).sort(),added)&&comp.files.every(x=>x.status==="added"));
 C("15_plus_receipt_readbacks",readback.complete_pre_receipt_readbacks===15&&readback.readbacks.length===15&&readback.readbacks.every(x=>x.equal===true)&&readback.descriptor_ready===false);
 C("author56_static_separate",parse("AUTHOR_STATIC_CHECKS.json").checks_passed===56&&parse("AUTHOR_STATIC_CHECKS.json").checks_failed===0);


 const embedded=Object.entries(I).filter(([,v])=>v&&typeof v.content==="string").concat(Object.entries(I.transportApiFiles).map(([k,v])=>["transportApiFiles/"+k,v]));
 for(const [name,f]of embedded){
  const h=hashText(f.content);
  C("embedded_metadata_identity:"+name,pinEq(h,f)&&h.git_blob===f.api_git_blob&&typeof f.commit==="string"&&/^[0-9a-f]{40}$/.test(f.commit)&&typeof f.path==="string");
 }
 const noExpected={...I};delete noExpected.expectedFile;
 C("input_metadata_assembly",eq(noExpected,parse("INPUT_METADATA.json")));
 C("expected_file_exact_copy",I.expectedFile.content===text("EXPECTED.json")&&I.expectedFile.commit===A.identity.expected_commit&&I.expectedFile.path===A.identity.prefix+"/EXPECTED.json"&&pinEq(I.expectedFile,P.expected_file));
 C("expected_literal_binding",eq(JSON.parse(text("review_nine_fourteen_original.js").match(/ const expectedPin=(.+);\n/)[1]),P.expected_file));
 C("original_evidence_exact_saved_copy",I.originalEvidenceFile.content===A.dependencies.current_original_acceptance.content&&I.originalEvidenceFile.commit==="06781b2d96afd0c0fbb0040da6e1fb9c973c1662"&&pinEq(I.originalEvidenceFile,E.original_acceptance_file));
 C("fixed_original_identity",E.run===51948507121&&E.job===160614847057&&E.head==="acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd"&&E.artifact===17912007860&&E.archiveBytes===7573863&&E.archiveSHA==="3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58");
 C("saved_original_partial_result",original.schema==="p196-root95-original-native-transcript-review-v1"&&original.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&original.partial_acceptance_verified===true&&original.full_cohort_native_acceptance===false&&original.original_job_conclusion==="failure"&&original.checks_failed===0&&original.blockers.length===0);
 C("saved_original_case_binding",original.identity.run_id===E.run&&original.identity.job_id===E.job&&original.identity.head===E.head&&original.identity.run_attempt===1&&original.accepted_module_count===1&&original.accepted_endpoint_count===1&&original.native_stage_count===4);
 const prefix="P196.Actual196NongrowthAdjacency.",N=prefix+"NineFourteenTenTwoIncomingProfile",T=prefix+"TenTwelveElevenNineIncomingProfile",F=prefix+"FourElevenThirteenAffineIncomingProfile",S35=prefix+"Source35FifthColumnConstraint";
 const partition={accepted:[N],failed:[T],incomplete_unaccepted:[],unattempted:[F,S35]};
 C("all_partition_maps_exact",eq(E.original_partition,partition)&&eq(P.partition,partition)&&eq(Q.original_partition,partition)&&eq(R.original_partition,partition)&&eq(original.partition,partition));
 C("four_original_targets_not_collapsed",eq(E.scope_expected.targets.map(t=>t.module),[N,T,F,S35])&&E.scope_expected.new_module_count===4&&E.scope_expected.new_endpoint_count===8);
 C("one_selected_full1",E.targets.length===1&&E.targets[0].module===N&&E.targets[0].index===1&&E.targets[0].endpoints.length===1&&E.failed_module===T&&eq(E.unattempted_modules,[F,S35]));
 C("exact_original_accepted_and_failed_stages",eq(E.targets.map(t=>t.accepted_module),original.accepted)&&eq([...E.targets.flatMap(t=>t.stage_observations),E.failed_stage_observation],original.stages));
 const target=E.targets[0],expectedSources=Object.fromEntries(E.scope_expected.targets.map(t=>[t.module,t.source_sha256]));
 let objectState=Object.fromEntries(E.scope_expected.targets.map(t=>[t.module,null]));
 for(const [i,s]of target.stage_observations.entries()){
  const after={...objectState,[N]:target.object},name=["01-compile","01-replay","01-audit"][i];
  C("original3_stages:"+name,s.name===name&&s.module===N&&s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&!s.warning_seen);
  C("all4_source_object_keys:"+name,eq(s.source_hashes_before,expectedSources)&&eq(s.source_hashes_after,expectedSources)&&eq(s.object_hashes_before,objectState)&&eq(s.object_hashes_after,after));
  C("original_strict_limits:"+name,eq(s.cpu_affinity,[0])&&s.address_space_limit_bytes===8589934592&&s.elapsed_seconds>=0&&s.elapsed_seconds<1200&&s.aggregate_wall_seconds<1200);
  objectState=after;
 }
 const fs=E.failed_stage_observation;
 C("failed_second_keeps_full4_maps",fs.name==="02-compile"&&fs.module===T&&fs.status==="FAILED"&&fs.returncode===1&&eq(fs.source_hashes_before,expectedSources)&&eq(fs.source_hashes_after,expectedSources)&&eq(fs.object_hashes_before,objectState)&&eq(fs.object_hashes_after,objectState));
 C("five_original_dependencies",E.old_module_count===5&&E.old_source_object_files===10&&Object.keys(E.original_dependencies).length===5);
 C("exact_direct_dependency_subset",eq(target.imports,["P196.Foundations.LychrelDigitSums",prefix+"ReturnedNineFourteenIncomingProfile"])&&target.imports.every(m=>eq(R.direct_dependencies[m],E.original_dependencies[m])));
 const K=JSON.parse(I.chunkMapFile.content),M=JSON.parse(I.originalMemberMapFile.content),FM=JSON.parse(I.fileManifestFile.content),TR=JSON.parse(I.transportReceiptFile.content),SC=JSON.parse(I.storageContractFile.content),CB=JSON.parse(I.controlBundleFile.content);
 C("fixed_carrier_crossbinding",I.carrier.commit==="a6ba29137887546c808cbf3a32438a953c84978c"&&eq(P.carrier,I.carrier)&&E.carrier_commit===I.carrier.commit&&E.carrier_prefix===I.carrier.prefix&&eq(R.actual_carrier,I.carrier));
 C("producer_contract_fixed",I.storageContractFile.commit==="ee7618455d10b160b00b829eb29834b5c6854233"&&I.storageContractFile.git_blob==="a5607d23444044eff7c1a5be3501b6ee248a2cfc"&&SC.schema==="p196-nine-fourteen-chunk-only-storage-contract-v1");
 C("producer_caps",SC.caps.archive_bytes===67108864&&SC.caps.member_bytes===67108864&&SC.caps.total_expanded_bytes===268435456&&SC.caps.chunk_bytes===2097152&&SC.caps.zip_members===171&&SC.caps.carrier_files===185&&SC.caps.api_response_bytes===16777216&&SC.caps.copier_wall_seconds===1200);
 C("all_original_metadata_bound",eq(SC.original,E.original)&&eq(K.original,E.original)&&eq(M.original,E.original)&&eq(FM.original,E.original)&&eq(TR.original,E.original)&&eq(R.original,E.original));
 C("fixed_four_chunks",K.bytes===7573863&&K.sha256===E.archiveSHA&&K.chunk_bytes===2097152&&K.chunk_count===4&&K.chunks.length===4&&K.chunks.reduce((n,p)=>n+p.bytes,0)===7573863);
 for(const [i,p]of K.chunks.entries())C("chunk_metadata:"+i,p.index===i&&p.offset===i*2097152&&p.bytes===(i===3?1282407:2097152)&&p.path==="archive_parts/part-"+String(i).padStart(4,"0")+".bin"&&pinEq(p,FM.files[p.path]));
 C("whole_zip_absent_computed_only",[K,FM,TR].every(x=>x.original_zip_git_blob===null&&x.original_zip_path===null&&x.original_zip_git_blob_status==="ABSENT"&&x.computed_original_zip_git_blob===E.archive_computed_git_blob&&x.computed_original_zip_git_blob_status==="COMPUTED_ONLY"));
 C("original_acquisition_exactly_one_metadata",[K,FM,TR].every(x=>eq(x.original_artifact_acquisitions,{prior:0,current:1,total:1}))&&TR.artifact_download_attempts===1&&eq(R.archive.original_artifact_acquisitions,{prior:0,current:1,total:1}));
 C("171_members_170_pins",M.member_count===171&&Object.keys(M.members).length===171&&M.manifest_pin_count===170&&M.uncompressed_bytes===14373098&&M.uncompressed_bytes===E.archive_uncompressed_bytes);
 C("member_names_and_bounds",Object.entries(M.members).every(([p,m])=>!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x==="."||x===".."||x==="")&&Number.isSafeInteger(m.bytes)&&m.bytes>=0&&m.bytes<=67108864&&m.carrier_path==="members/"+p));
 C("185_carrier_files",Object.keys(FM.files).length===183&&Object.keys(FM.files).length+2===185&&eq(FM.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]));
 C("all171_member_metadata_pins",Object.entries(M.members).every(([p,m])=>FM.files["members/"+p]&&pinEq(m,FM.files["members/"+p]))&&Object.keys(FM.files).filter(p=>p.startsWith("members/")).length===171);
 C("transport_preupdate_status_preserved",TR.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&TR.ref_update_status==="NOT_ATTEMPTED"&&TR.all_original_bytes_preserved===true&&TR.archival_activation_head===E.archive_activation&&TR.archival_run_id===E.archive_run);


 const rel=target.module.replace(/\./g,"/"),obj="actual-target-files/"+rel+".olean",src="actual-target-files/"+rel+".lean",aud="actual-imported-audits/ImportedAudit1.lean.txt";
 const selected=["accepted-modules/"+N+".json","actual-context-inventory.json",aud,"actual-run-identity.json",src,obj,"artifact-bindings.json","controls/reviews/NineFourteenTenTwoIncomingProfile.COMBINED_REVIEW.json","controls/scope.json","dependency-context.json","native-attempt-result.json","native-attempt-started.json","original-target-inputs/"+N+"/audit.lean.txt","original-target-inputs/"+N+"/source.lean.txt","phase-execute-failure.json",...["01-compile","01-replay","01-audit","02-compile"].flatMap(n=>["logs/"+n+".log","stages/"+n+".json","stages/"+n+".started.json"])].sort();
 C("exact27_selected",selected.length===27&&new Set(selected).size===27&&eq(E.required_members,selected)&&selected.every(p=>M.members[p]));
 C("selected_object_exception_one_only",E.selected_object_member===obj&&E.selected_object_max_bytes===2243912&&E.selected_default_max_bytes===2097152&&M.members[obj].bytes===2243912&&M.members[obj].sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273");
 C("current_selected_sizes_bounded",selected.every(p=>M.members[p].bytes<=(p===obj?2243912:2097152)&&Number.isSafeInteger(M.members[p].compressed_bytes)&&M.members[p].compressed_bytes>=0&&M.members[p].compressed_bytes<=2097152)&&selected.filter(p=>M.members[p].bytes>2097152).length===1);
 C("exact_object_compression_metadata",M.members[obj].compressed_bytes===750645&&R.object.bytes===2243912&&R.object.sha256===target.object.sha256&&R.object.git_blob===M.members[obj].git_blob);
 const absent=["accepted-targets.json",...[T,F,S35].map(m=>"accepted-modules/"+m+".json"),...[T,F,S35].map(m=>"actual-target-files/"+m.replace(/\./g,"/")+".olean"),...[N,T,F,S35].map(m=>"actual-target-files/"+m.replace(/\./g,"/")+".trace"),...["02-replay","02-audit","03-compile","03-replay","03-audit","04-compile","04-replay","04-audit"].flatMap(n=>["logs/"+n+".log","stages/"+n+".json","stages/"+n+".started.json"])].sort();
 C("exact_unaccepted_absence_contract",eq(E.required_absent_members,absent)&&absent.every(p=>!Object.hasOwn(M.members,p)));
 C("expected_counts_honest",E.expected_directory_count===171&&E.expected_manifest_pins===170&&E.expected_carrier_files===185&&E.selected_member_count===27&&E.observed_uploader_file_count===null&&E.actual_directory_count===null);
 C("source_audit_member_metadata",pinEq(M.members[src],target.source)&&pinEq(M.members[aud],target.audit)&&pinEq(M.members["original-target-inputs/"+N+"/source.lean.txt"],target.source)&&pinEq(M.members["original-target-inputs/"+N+"/audit.lean.txt"],target.audit));
 C("saved_scope_member_metadata",pinEq(M.members["controls/scope.json"],E.scope_file));
 C("actual_source_review_metadata",pinEq(M.members[target.review_member],target.source_api_review)&&target.source_api_review.commit==="99aee8745fc919f606fcaa38737a4e43bd324955");
 C("pending_descriptor_scope",R.schema==="p196-r95-original-standalone-module-intake-v1"&&R.status==="ORIGINAL_CARRIER_BOUND_INTAKE_PENDING"&&R.module===N&&R.readiness===false&&R.intake_review===null);
 C("pending_primitive_status",P.status==="PREPARED_NOT_INVOKED"&&P.descriptor_ready===false&&P.current_intake_report===null&&P.intake_invocations===0&&P.storage_validator_invocations===0&&P.decompressor_invocations===0&&P.original_endpoint_requests===0&&P.chunk_body_reads===0);
 C("no_pending_trace",P.trace===null&&P.canonical_replay_key===null&&R.trace===null&&R.canonical_replay_key===null&&E.trace===null&&E.canonical_replay_key===null);
 for(const [kind,path]of [["source",src],["audit",aud],["object",obj]])C("pending_member_binding:"+kind,pinEq(R[kind],M.members[path])&&R[kind].member===path&&R[kind].carrier_commit===I.carrier.commit&&R[kind].carrier_path===I.carrier.prefix+"/members/"+path);
 C("pending_paired_source_origins",R.source.origin_commit===target.source.commit&&R.source.origin_path===target.source.path&&R.audit.origin_commit===target.audit.commit&&R.audit.origin_path===target.audit.path&&target.source.commit==="3990ebf4e4854bb684aa7bb8d551ddd647334afa");
 C("pending_full1_type_and_axioms",eq(R.endpoints,target.endpoints)&&eq(R.full_public_types,target.full_public_types)&&eq(R.full_expanded_types,target.full_expanded_types)&&eq(R.full_public_types,R.full_expanded_types)&&eq(R.observed_axioms,target.observed_axioms));
 C("pending3_accepted_receipts",R.stage_receipts.length===3&&R.stage_receipts.every((r,i)=>r.member==="stages/"+["01-compile","01-replay","01-audit"][i]+".json"&&pinEq(r,M.members[r.member])&&r.carrier_commit===I.carrier.commit));
 C("pending_archive_metadata_only",R.archive.path===null&&R.archive.git_blob===null&&R.archive.whole_blob_status==="ABSENT"&&R.archive.computed_git_blob===E.archive_computed_git_blob&&R.archive.local_file_role==="FUTURE_RECONSTRUCTION_NAME_ONLY"&&R.archive.commit===I.carrier.commit);
 C("pending_chunks_manifest",pinEq(R.archive.chunks_manifest,I.chunkMapFile)&&R.archive.chunks_manifest.commit===I.carrier.commit&&R.archive.chunks_manifest.path===I.chunkMapFile.path);
 C("pending_context_and_source_peer",pinEq(R.dependency_context,M.members["dependency-context.json"])&&eq(R.source_api_review,target.source_api_review)&&pinEq(R.accepted_module,M.members["accepted-modules/"+N+".json"]));
 const api=Object.fromEntries(Object.entries(I.transportApiFiles).map(([k,v])=>[k,JSON.parse(v.content)]));
 C("four_saved_api_metadata_inputs",eq(Object.keys(api).sort(),["activation-commit.json","original-artifact.json","original-job.json","original-run.json"]));
 C("saved_run_failure_branch",api["original-run.json"].id===E.run&&api["original-run.json"].head_sha===E.head&&api["original-run.json"].run_attempt===1&&api["original-run.json"].head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&api["original-run.json"].conclusion==="failure");
 C("saved_job_failure",api["original-job.json"].id===E.job&&api["original-job.json"].run_id===E.run&&api["original-job.json"].head_sha===E.head&&api["original-job.json"].conclusion==="failure");
 C("saved_artifact_metadata",api["original-artifact.json"].id===E.artifact&&api["original-artifact.json"].size_in_bytes===E.archiveBytes&&api["original-artifact.json"].digest==="sha256:"+E.archiveSHA&&api["original-artifact.json"].workflow_run.id===E.run&&api["original-artifact.json"].workflow_run.head_sha===E.head);
 const controlPaths=SC.control_provenance.exact_repository_paths;
 C("four_control_bundle_paths",controlPaths.length===4&&eq(Object.keys(CB.files).sort(),controlPaths.slice().sort())&&CB.schema==="p196-nine-fourteen-exact-transport-controls-v1");
 C("control_pins_bound_without_decoding",controlPaths.slice(1).every(p=>pinEq(CB.files[p],E.transport_controls[p]))&&pinEq(CB.files[controlPaths[0]],E.transport_request_activated_file));
 C("exact_request_freeze_fields",eq(E.transport_request_freeze_fields,["status","root_control_review","root_control_review_evidence","expected_activation_parent_sha"]));
 const normalized=JSON.parse(JSON.stringify(E.transport_request_activated));
 for(const k of E.transport_request_freeze_fields)normalized[k]=E.transport_request_template[k];
 C("request_only_reviewed_freeze_changes",eq(normalized,E.transport_request_template)&&E.transport_request_activated.status==="FROZEN"&&E.transport_request_activated.root_control_review==="PASS");
 C("archive_activation_single_parent",api["activation-commit.json"].sha===E.archive_activation&&api["activation-commit.json"].parents.length===1&&api["activation-commit.json"].parents[0].sha===E.transport_request_activated.expected_activation_parent_sha);


 const stream=text(currentFiles[0]),zip=text(currentFiles[1]),storage=text(currentFiles[2]),review=text(currentFiles[3]),reader=text(currentFiles[4]);
 const has=(id,s,parts)=>C(id,parts.every(p=>s.includes(p)));
 has("stream_fixed_dimensions",stream,["const BYTES=7573863,PART=2097152,COUNT=4,LAST=1282407;","blob 7573863\\0"]);
 has("stream_chunk_digest_and_position",stream,["pin.index===i&&pin.offset===i*PART&&pin.bytes===length","sha256===pin.sha256&&git_blob===pin.git_blob","state.bytes<=BYTES"]);
 has("stream_complete_whole_identity",stream,["state.bytes===BYTES&&state.next_index===COUNT&&state.receipts.length===COUNT","actual.sha256===SHA&&actual.git_blob===state.expected_git_blob","state.finished=true"]);
 has("zip_original_resource_caps",zip,["MAX_ARCHIVE=64*1024*1024,MAX_MEMBER=64*1024*1024,MAX_TOTAL=256*1024*1024,MAX_MEMBERS=171,PART=2*1024*1024","HEADER=30+65535+65535"]);
 has("zip_only_exact_object_exception",zip,["SELECTED_OBJECT=\""+obj+"\",SELECTED_OBJECT_BYTES=2243912","const selectedLimit=p=>p===SELECTED_OBJECT?SELECTED_OBJECT_BYTES:PART;","selected.includes(SELECTED_OBJECT)&&map.members[SELECTED_OBJECT]?.bytes===SELECTED_OBJECT_BYTES&&map.members[SELECTED_OBJECT]?.sha256===\"4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273\""]);
 has("zip_selected_compressed_and_expanded_guards",zip,["map.members[p].bytes<=selectedLimit(p)","map.members[p].compressed_bytes<=PART","e.bytes<=selectedLimit(path)","count<=e.bytes","count===e.bytes"]);
 has("zip_fixed_archive_guard",zip,["expected.bytes===7573863&&expected.sha256===\"3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58\"","bytes.length<=PART"]);
 has("zip_complete_structure_guards",zip,["DUPLICATE_OUTER_MEMBER","DATA_DESCRIPTOR_BINDING","CENTRAL_LOCAL_JOIN","COMPLETE_DIRECTORY","OVERLAPPING_ZIP_MEMBERS","CENTRAL_DIRECTORY_NOT_IN_FINAL_BOUNDED_PART","INCOMPLETE_SELECTED_MEMBER"]);
 has("zip_hash_crc_exact_after_inflation",zip,["actual.sha256===e.sha256&&actual.git_blob===e.git_blob&&actual.crc32===e.crc32","new Pako.Inflate({raw:true,chunkSize:65536})","need(!inflator.err&&inflator.ended"]);
 has("storage_contract_pin_and_caps",storage,["I.storageContractFile.bytes===9802","I.storageContractFile.sha256===\"a1164af7d5b19b5ce62b9cc31c497e9e01c3eda4604d45811ad801e434dc9d5c\"","S.caps.zip_members===171&&S.caps.carrier_files===185","S.caps.chunk_bytes===2097152"]);
 has("storage_all_members_and_inventory",storage,["M.member_count===171","M.manifest_pin_count===M.member_count-1","exact_member_inventory_set","stored_original_member:","Object.keys(F.files).length===I.map.member_count+12"]);
 has("storage_no_whole_zip_blob",storage,["original_zip_git_blob===null&&v.original_zip_path===null","original_zip_git_blob_status===\"ABSENT\"","computed_original_zip_git_blob_status===\"COMPUTED_ONLY\""]);
 has("transport_metadata_keeps_failure",storage,["run.head_branch===\"research/serotine95-affine-nine-consumers-r1-native-20261224\"","run.conclusion===\"failure\"","job.conclusion===\"failure\""]);
 has("transport_control_freeze_and_pins",storage,["request_only_authorized_freeze_changes","root_and_independent_reviews_exact","complete_fixed_activation_request","decoded_control_identity:","request_control_hashes","original_activation_single_parent"]);
 has("fixed_expected_authentication",review,["E=authenticate(I.expectedFile,expectedPin","b.length>16777216","f.commit===p.commit&&f.path===p.path&&f.api_git_blob===p.git_blob","b.length===p.bytes&&U.sha256(b)===p.sha256&&git(b)===p.git_blob"]);
 has("partial_result_exclusion_guards",review,["prior.full_cohort_native_acceptance===false","prior.original_job_conclusion===\"failure\"","prior.accepted_module_count===1&&prior.accepted_endpoint_count===1&&prior.native_stage_count===4","eq(prior.partition.unattempted,E.unattempted_modules)","unaccepted_receipts_objects_and_synthetic_traces_absent"]);
 has("all4_stage_source_object_state",review,["expectedSources=Object.fromEntries(E.scope_expected.targets.map(t=>[t.module,t.source_sha256]))","objectState=Object.fromEntries(E.scope_expected.targets.map(t=>[t.module,null]))","eq(r.object_hashes_before,objectState)&&eq(r.object_hashes_after,expectedAfter)","eq(FR.object_hashes_before,objectState)&&eq(FR.object_hashes_after,objectState)"]);
 has("raw_selected_object_only_size_guard",review,["member.bytes_data.length>(p===\""+obj+"\"?2243912:2097152)","actual_selected_identity:","[\"bytes\",\"sha256\",\"git_blob\",\"crc32\"].every"]);
 has("strict_stage_command_limits_unchanged",review,["r.returncode===0&&r.failure===null&&r.timed_out===false&&r.interrupted===false&&r.warning_seen===false","r.address_space_limit_bytes===8589934592","r.aggregate_wall_seconds<1200","r.environment.LEAN_NUM_THREADS===\"1\"","r.environment.KERNEL_REPLAY_JOBS===\"1\"","r.environment.KERNEL_REPLAY_BATCH_SIZE===\"1\"","exact_original_native_command:"]);
 has("complete_full_type_and_axiom_verification",review,["complete_exact_public_and_imported_types","eq(publicTypes,t.full_public_types)&&eq(expanded,t.full_expanded_types)&&eq(publicTypes,expanded)","complete_axiom_queries","UNAPPROVED_AXIOM","DUPLICATE_AXIOM_OUTPUT"]);
 has("original5imports_and_no_rerun",review,["D.old_module_count===5&&E.old_module_count===5&&D.source_object_files===10","eq(D.dependencies,E.original_dependencies)","D.old_builds===0&&D.old_replays===0&&V.original_dependency_native_calls===0","A.old_module_builds===0&&A.old_module_replays===0"]);
 has("failed_stage_preserves_accepted_context",review,["second_compile_original_json","second_compile_preserves_accepted_context","second_compile_started_and_log","failed_second_compile:{native_acceptance:false","cohort_receipt:null"]);
 has("output_full_partition_and_pending_native_credit",review,["accepted_module_count:1,accepted_endpoint_count:1","original_partition:E.original_partition,unattempted_modules:E.unattempted_modules,restoration_ready:failed.length===0","original_artifact_endpoint_requests_by_intake:0","accepted_proof_reexecutions:0,new_mathematical_credit:0"]);
 has("single_core_invocation_guard",reader,["state.phase===\"ready\"&&state.core_invocations===0","state.core_invocations=1;state.phase=\"verifying\"","state.phase=\"failed_exception\"","core_invocation:1","original_artifact_endpoint_requests:0,original_job_log_endpoint_requests:0,proof_native_commands:0"]);
 has("reader_fixed_carrier_and_counts",reader,["input.carrier.commit===\"a6ba29137887546c808cbf3a32438a953c84978c\"","I.map.member_count===171&&I.expected.required_members.length===27","state.input.stream.next_index===4","ORDERED_FOUR_CHUNKS_ONLY"]);
 has("reader_original_identity_before_verification",reader,["streamReader.finish(I.stream)","zipReader.finish(I.range)","for(const path of I.expected.required_members)","reviewNineFourteenOriginal(I,U)"]);
 C("pending_no_review_authorization_claim",P.current_intake_report===null&&R.intake_review===null&&P.descriptor_ready===false&&R.readiness===false);
 C("reviewer_operations_all_zero",Object.values(A.operations).every(n=>n===0));
 return {schema:"p196-r134-nine-fourteen-intake-control-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,transforms,source_substitutions:56,source_inverses:5,scope:{core:A.identity.core,final:A.identity.final,carrier:I.carrier,original:E.original,partition,zip_members:171,manifest_pins:170,carrier_files:185,selected_members:27,chunk_count:4,accepted_modules:1,accepted_endpoints:1,accepted_receipts:3,failed_receipts:1,old_imports:5},selected_bound:{object:obj,object_bytes:2243912,other_selected_bytes:2097152,selected_compressed_bytes:2097152,chunk_bytes:2097152},pending_descriptor:{readiness:R.readiness,intake_review:R.intake_review,trace:R.trace,canonical_replay_key:R.canonical_replay_key},operations:{intake_invocations:0,storage_validator_invocations:0,decompressor_invocations:0,original_requests:0,binary_reads:0,native:0,refs:0},production_functions_invoked:false};
}
