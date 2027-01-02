function checkpointDecoderFixture(template,decoderCode,hashCode){
 const env=Function(hashCode+"\n"+decoderCode+"\nreturn {decodeOriginalCheckpoint,binaryIdentity,encode64,utf8Bytes,sha256Bytes};")(),{binaryIdentity:id,encode64:b64,utf8Bytes:u,sha256Bytes:sha}=env;
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const target=clone(template),zip=u("SYNTHETIC_CHECKPOINT_FRAMING_ONLY_NO_ARCHIVE_ACQUIRED");target.outer_archive={bytes:zip.length,sha256:sha(zip)};
 target.selected_targets=target.selected_targets.map((t,j)=>({...t,source:id(u("synthetic source "+j+"\n"))}));
 const frozen={identity:id(u("synthetic frozen manifest")),data:{controller:id(u("synthetic reviewed recovery controller"))}},actual={run:999,job:1000,head:"a".repeat(40)};
 function generate(mutate){
  const recs=target.selected_targets.map((t,j)=>{const tag="target"+String(j+1).padStart(3,"0"),compile={label:tag+"-compile",stdout:j===2?"synthetic compiler rejection\n":"",stderr:"",stdout_identity:id(u(j===2?"synthetic compiler rejection\n":"")),stderr_identity:id([])};return{module:t.module,source:t.source,source_commit:target.original_head,input_manifest:target.original_manifest,invocations:1,status:j===2?"COMPILE_OR_INLINE_AUDIT_REJECTED":"PASS",verification_status:j===2?"COMPILE_OR_INLINE_AUDIT_REJECTED":"PASS",exact_source_utf8:"synthetic source "+j+"\n",original_entry:{binding:{run_id:String(target.original_run),job_id:target.original_job,head:target.original_head,source:t.source,module:t.module,manifest:target.original_manifest}},stages:{compile}};});
  const summary={run_id:String(target.original_run),head:target.original_head,targets:recs.map(r=>({module:r.module,source:r.source,status:r.status,verification_status:r.verification_status,invocations:r.invocations,original_entry:clone(r.original_entry)}))};
  const r={schema:"P196_ORIGINAL_CHECKPOINT_RECOVERY_RECEIPT_V1",status:"EXACT_CHECKPOINT_BYTES_RECOVERED_NO_NATIVE_ADOPTION",current_run:"999",current_head:actual.head,current_attempt:1,manifest:frozen.identity,controller:frozen.data.controller,package:id(u("synthetic package")),package_identity_provenance:"COMPUTED_FROM_UNIQUE_MEMBER_OF_EXACT_HASH_PINNED_ORIGINAL_ZIP",decompressed_tar:id(u("synthetic tar")),summary_snapshot:"BEFORE_RECORDING_THE_COHORT_FINAL_ARTIFACT_ITSELF",all_selected_file_bytes_preserved:true,all_recorded_stream_bytes_match_original_members:true,signed_redirect_authorization_forwarded:false,requests:[200,200,302,200].map((s,j)=>({method:"GET",status:s,authorization_attached:j!==3})),elapsed_seconds:1};
  for(const k of ["original_run","original_job","original_head","original_controller","original_manifest","terminal_metadata","artifact_id","artifact_name","package_member","limits"])r[k]=clone(target[k]);
  for(const k of ["compiler_invocations","checker_invocations","source_entries","original_job_log_endpoint_reads","repository_mutations","provider_rebuilds","archive_extractions_to_filesystem","native_adoptions","request_retries"])r[k]=0;
  if(mutate)mutate({r,recs,summary});
  const payloads=[{name:"original-cohort-final.zip",data:zip},{name:"summary.json",data:u(json(summary))},...recs.map((v,j)=>({name:"target"+String(j+1).padStart(3,"0")+".json",data:u(json(v))}))];
  const files=payloads.map(v=>({name:v.name,identity:id(v.data),chunk_count:Math.ceil(v.data.length/16384)})),count=files.reduce((n,v)=>n+v.chunk_count,0);
  r.outer_archive=files[0].identity;r.recovered_files=files;r.chunk_count=count;r.archive_members=payloads.slice(1).map(v=>({name:v.name,bytes:v.data.length}));r.complete_stream_checks=[];r.original_target_records=[];
  recs.forEach((rec,j)=>{const name=files[j+2].name;r.original_target_records.push({index:j+1,source:rec.source,module:rec.module,receipt:files[j+2].identity,status:rec.status,verification_status:rec.verification_status,invocations:rec.invocations,stage_names:Object.keys(rec.stages)});for(const[stage,s]of Object.entries(rec.stages))for(const channel of ["stdout","stderr"]){const n=s.label+"."+channel+".txt",sid=id(u(s[channel]));r.archive_members.push({name:n,bytes:sid.bytes});r.complete_stream_checks.push({name:n,identity:sid,complete_record:name,stage,channel,exact_embedded_bytes:true});}});
  const schema="P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1",frames=[{schema,kind:"begin",files,chunk_bytes:16384,chunk_count:count,original_run:target.original_run,artifact_id:target.artifact_id,outer_archive:target.outer_archive}];
  for(const p of payloads)for(let n=0;n<p.data.length;n+=16384){const b=p.data.slice(n,n+16384);frames.push({schema,kind:"evidence_chunk",name:p.name,index:n/16384+1,offset:n,bytes:b.length,sha256:sha(b),data_b64:b64(b)});}
  const rb=u(json(r));frames.push({schema,kind:"receipt",identity:id(rb),data_b64:b64(rb)},{schema,kind:"complete",files,receipt:id(rb),chunk_count:count});
  return frames.map(v=>"P196_ORIGINAL_CHECKPOINT_RECOVERY "+JSON.stringify(v)).join("\n");
 }
 const result=env.decodeOriginalCheckpoint(generate(),target,frozen,actual);if(result.files.length!==5||result.reconstruction.stream_count!==6||result.reconstruction.native_outcome_adoption!==false)throw Error("decoder positive fixture");
 const mutations=[
 ["signed redirect authorization forwarded",x=>{x.r.requests[3].authorization_attached=true;}],
 ["wrong original job",x=>{x.r.original_job++;}],
 ["native credit",x=>{x.r.native_adoptions=1;}],
 ["wrong binding head",x=>{x.recs[1].original_entry.binding.head="b".repeat(40);x.summary.targets[1].original_entry=clone(x.recs[1].original_entry);}],
 ["nonmatching complete source",x=>{x.recs[0].exact_source_utf8+="x";}],
 ["wrong complete stream identity",x=>{x.recs[2].stages.compile.stdout_identity=id(u("wrong"));}],
 ["missing invocation",x=>{x.recs[2].invocations=0;x.summary.targets[2].invocations=0;}],
 ["self-carrier summary claim",x=>{x.r.summary_snapshot="FINAL_AFTER_CARRIER";}]
 ];const negatives=[];for(const[name,mutation]of mutations){let rejected=false,reason;try{env.decodeOriginalCheckpoint(generate(mutation),target,frozen,actual);}catch(e){rejected=true;reason=e.message;}if(!rejected)throw Error("decoder accepted mutation "+name);negatives.push({name,rejected,reason});}
 return{schema:"P196_CHECKPOINT_DECODER_SYNTHETIC_FIXTURE_V1",positive:{files:5,streams:6,frames_hashes_verified:true},negative_count:negatives.length,negatives,qualification:"Synthetic framing/record fixtures only; no original ZIP, native execution or actual outcome adoption."};
}