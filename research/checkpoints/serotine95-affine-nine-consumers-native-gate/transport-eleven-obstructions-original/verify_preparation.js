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
function pythonRegions(body){
 const lines=body.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let n=0;for(const line of lines){offsets.push(n);n+=line.length;}
 const declarations=[];
 for(let i=0;i<lines.length;i++){
  const m=/^(\s*)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
  declarations.push({line:i,indent:m[1].length,kind:m[2],short:m[3]});
 }
 return declarations.map((d,idx)=>{
  let endLine=lines.length;
  for(let i=d.line+1;i<lines.length;i++){
   if(!lines[i].trim())continue;
   const indent=/^ */.exec(lines[i])[0].length;
   if(indent<=d.indent){endLine=i;break;}
  }
  let raw=body.slice(offsets[d.line],endLine<lines.length?offsets[endLine]:body.length);
  const parents=declarations.slice(0,idx).filter(p=>p.indent<d.indent&&p.line<d.line).filter((p,j,a)=>!a.slice(j+1).some(q=>q.indent<=p.indent));
  return{name:parents.map(x=>x.short).concat(d.short).join("."),kind:d.kind,body:raw,start:offsets[d.line]};
 });
}


function verifyElevenObstructionsArchive(I,H,regions){
 const checks=[],ck=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinsEqual=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 for(const role of ["controller","hook","workflow"]){
  const d=I.delta.find(x=>x.role===role);let f=I.base[role],r=I.current[role];
  ck(role+" baseline pin",pinsEqual(H(f),d.before),d.before);ck(role+" current pin",pinsEqual(H(r),d.after),d.after);
  for(const p of d.substitutions){ck(role+" unique forward "+p.label,f.split(p.before).length-1===p.count,{count:p.count});f=f.split(p.before).join(p.after);}
  ck(role+" complete forward",f===I.current[role],d.after);
  for(const p of [...d.substitutions].reverse()){ck(role+" complete inverse frame "+p.label,r.split(p.after).length-1===p.count,{count:p.count});r=r.split(p.after).join(p.before);}
  ck(role+" complete inverse",r===I.base[role],d.before);
 }
 ck("16/1/5 whole substitutions",same(I.delta.map(d=>d.substitutions.length),[16,1,5]),[16,1,5]);
 const b=regions(I.base.controller),c=regions(I.current.controller),calls=c.filter(x=>x.kind!=="class"),changed=c.filter((x,i)=>x.kind!=="class"&&x.body!==b[i]?.body).map(x=>x.name);
 ck("35 region identities",c.length===35&&same(c.map(x=>[x.name,x.kind]),b.map(x=>[x.name,x.kind])),c.map(x=>x.name));
 ck("32 callable boundaries",calls.length===32,32);
 ck("six identity-only changed callables",same(changed,["validate_request","Export.__init__","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]),changed);
 for(const x of calls.filter(x=>!changed.includes(x.name)))ck("unchanged callable "+x.name,x.body===b.find(y=>y.name===x.name).body,H(x.body));
 for(const name of ["check_update","main"])ck("hook "+name+" unchanged",regions(I.current.hook).find(x=>x.name===name).body===regions(I.base.hook).find(x=>x.name===name).body,name);
 for(const constant of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])ck("unchanged resource "+constant,I.base.controller.includes(constant)&&I.current.controller.includes(constant),constant);
 ck("182/196 source-derived caps",I.current.controller.includes("MAX_MEMBERS=182\n")&&I.current.controller.includes("MAX_FILES=196\n")&&I.storage.caps.zip_members===182&&I.storage.caps.carrier_files===196&&196<300,{members:182,carrier:196,compare:300});
 ck("full comparison guards retained",I.current.controller.includes('need(len(changed)==len(expected) and {x["filename"] for x in changed}==set(expected),')&&I.current.controller.includes('need(all(x.get("status")=="added" and x.get("sha")==expected[x["filename"]] for x in changed),'),"No truncation/subset allowance");
 ck("original r1 branch unchanged",I.current.controller.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"')&&I.original_metadata.run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224","Actual saved branch");
 ck("original failure guards unchanged",I.current.controller.includes('and job.get("conclusion")=="failure","ORIGINAL_JOB_STATUS")')&&I.original_metadata.run.conclusion==="failure"&&I.original_metadata.job.conclusion==="failure","Two accepted targets do not promote the failed cohort");
 ck("exact original identity",same(I.request.original,I.original)&&same(I.storage.original,I.original)&&same(I.bindings.original,I.original)&&same(I.intake.original,I.original),I.original);
 ck("saved original head/job",I.original_metadata.run.id===I.original.run_id&&I.original_metadata.run.head_sha===I.original.head_sha&&I.original_metadata.job.id===I.original.job_id&&I.original_metadata.job.run_id===I.original.run_id,I.original_metadata.job.id);
 ck("sole future original acquisition",same(I.request.original_artifact_acquisitions,{prior:0,current:1,total:1})&&I.request.artifact_download_attempts===1&&I.request.proof_native_commands===0,I.request.original_artifact_acquisitions);
 ck("current original remains unread",same(I.member_bound.original_artifact_acquisitions,{prior:0,current:0,total:0})&&I.bindings.actual_artifact_requests===0&&I.member_bound.actual_original_member_count===null&&I.member_bound.actual_original_manifest_pins===null,"No original/binary/native request");
 ck("request inactive",I.request.status==="UNFROZEN"&&I.request.root_control_review===null&&I.request.root_control_review_evidence===null&&I.request.expected_activation_parent_sha===null,"No approval or activation");
 for(const role of ["controller","hook","workflow"])ck("request "+role+" pin",I.request[role+"_sha256"]===H(I.current[role]).sha256,H(I.current[role]));
 ck("single-ref publication",I.request.publish_mode==="expected-head-nonforce-single-ref"&&I.current.hook.includes('REF = "refs/heads/'+I.request.branch+'"')&&I.current.controller.includes('BRANCH = "'+I.request.branch+'"'),I.request.branch);
 ck("four consecutive chunks",I.current.controller.includes('need(len(chunks)==4 and chunks[-1]["bytes"]==1091243,"FIXED_CHUNK_LAYOUT_MISMATCH")')&&I.original.artifact_bytes===3*2097152+1091243&&same(I.intake.expected_chunks.map(x=>x.bytes),[2097152,2097152,2097152,1091243])&&I.intake.expected_chunks.every((x,i)=>x.offset===i*2097152&&x.sha256===null&&x.git_blob===null),I.intake.expected_chunks);
 ck("workflow preserved bounds",I.current.workflow.includes("timeout-minutes: 30")&&I.current.workflow.includes("      - "+I.request.branch)&&I.current.workflow.includes(I.packet+"/REQUEST.json")&&I.current.workflow.includes(I.packet+"/archive_original.py --self-test")&&I.current.workflow.includes(I.packet+"/archive_original.py --run")&&I.current.workflow.includes("cancel-in-progress: false")&&I.current.workflow.includes("persist-credentials: false"),"Only five identity substitutions");
 ck("failure bytes retained",I.current.workflow.includes("r95-eleven-obstructions-original-carrier/original.zip")&&I.current.workflow.includes("PARTIAL_BLOBS.json"),"Retain raw original ZIP and partial evidence on transport failure");
 ck("whole ZIP never stored",I.current.controller.includes('need("original-artifact.zip" not in self.entries,"WHOLE_ZIP_STORAGE_FORBIDDEN")')&&I.intake.archive.path===null&&I.intake.archive.git_blob===null&&I.intake.archive.computed_git_blob===null&&I.intake.archive.whole_blob_status==="ABSENT","Computed-only whole archive identity");
 ck("actual saved two/full4 acceptance",same(I.bindings.accepted_modules,I.acceptance.accepted)&&I.bindings.accepted_modules.length===2&&I.bindings.accepted_endpoint_count===4&&I.acceptance.accepted_module_count===2&&I.acceptance.accepted_endpoint_count===4,I.bindings.accepted_modules.map(x=>x.module));
 ck("saved268/0 partial receipt",I.acceptance.checks_passed===268&&I.acceptance.checks_failed===0&&I.acceptance.partial_acceptance_verified===true&&I.acceptance.full_cohort_native_acceptance===false&&same(I.bindings.partition,I.acceptance.partition),I.acceptance.partition);
 ck("third failed/fourth unattempted",I.bindings.failed_stage_name==="03-compile"&&I.bindings.expected_original_stage_count===7&&I.bindings.cohort_receipt_member===null&&I.bindings.whole_cohort_native_acceptance===false&&I.bindings.partition.failed.length===1&&I.bindings.partition.unattempted.length===1,I.bindings.partition);
 ck("six accepted stage receipts",same(I.bindings.successful_accepted_stage_names,["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"])&&I.bindings.accepted_modules.every(a=>a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS")),I.bindings.successful_accepted_stage_names);
 ck("all seven attempted stages exact",same(I.bindings.expected_stages,I.acceptance.stages)&&same(I.bindings.expected_stages.map(s=>s.status),["PASS","PASS","PASS","PASS","PASS","PASS","FAILED"]),I.bindings.expected_stages.map(s=>({name:s.name,status:s.status})));
 ck("four target source maps",same(I.bindings.source_pairs,I.transcript.scope.targets)&&Object.keys(I.bindings.expected_target_source_hashes).length===4&&same(I.bindings.expected_target_source_hashes,I.acceptance.stages[0].source_hashes_before),I.bindings.expected_target_source_hashes);
 const empty=I.bindings.expected_target_objects_before_compile,first=I.bindings.expected_target_objects_after_first_accepted_compile,second=I.bindings.expected_target_objects_after_second_accepted_compile;
 ck("two original object progression",Object.values(empty).every(x=>x===null)&&Object.values(first).filter(Boolean).length===1&&Object.values(second).filter(Boolean).length===2&&same(I.bindings.expected_target_objects_after_failed_third_compile,second),I.bindings.expected_target_objects_after_failed_third_compile);
 for(const [i,s]of I.bindings.expected_stages.entries()){
  const before=i===0?empty:i<=3?first:second,after=i<3?first:second;
  ck("stage"+i+" source maps",same(s.source_hashes_before,I.bindings.expected_target_source_hashes)&&same(s.source_hashes_after,I.bindings.expected_target_source_hashes),s.name);
  ck("stage"+i+" object maps",same(s.object_hashes_before,before)&&same(s.object_hashes_after,after),s.name);
  ck("stage"+i+" original receipt linkage",I.acceptance.stage_record_bindings[i].name===s.name&&I.acceptance.stage_record_bindings[i].status===s.status&&I.acceptance.stage_record_bindings[i].receipt_sha256.length===64,{name:s.name,receipt_sha256:I.acceptance.stage_record_bindings[i].receipt_sha256});
 }
 const control=JSON.parse(I.collector.match(/CONTROL_FILES=(\[[\s\S]*?\])\nEXECUTABLE_INPUT_FILES/)[1]),mods=I.transcript.scope.targets.map(t=>t.module),mp=m=>m.replaceAll(".","/"),groups=Object.fromEntries(I.member_bound.groups.map(g=>[g.name,g.paths]));
 ck("controls derive from collector",same(groups.controls,control.map(x=>"controls/"+x).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]))&&control.length===25,groups.controls.length);
 ck("preparation target paths exact",same(groups.preparation,mods.map(m=>"target-sources/"+mp(m)+".lean.txt").concat(mods.map((m,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"])),11);
 ck("stage paths exact",same(groups.native_attempt,I.acceptance.stages.flatMap(s=>["stages/"+s.name+".started.json","stages/"+s.name+".json","logs/"+s.name+".log"]).concat(I.acceptance.accepted.map(a=>"accepted-modules/"+a.module+".json"),["native-attempt-started.json","native-attempt-result.json","phase-execute-failure.json"])),26);
 ck("actual collector four audits",I.collector.includes('for index in range(1,5):')&&I.collector.includes('if path.is_file(): put(EVIDENCE/"actual-target-files"/rel,path.read_bytes())'),"No absent failed object is inferred");
 ck("unchanged original-restoration groups",same(groups.foundation_evidence,I.baseline_member_groups.foundation_evidence)&&same(groups.additional_original_evidence,I.baseline_member_groups.additional_original_evidence)&&groups.foundation_evidence.length===11&&groups.additional_original_evidence.length===81,{foundation:11,additional:81});
 ck("unchanged restorer descriptor pins",H(I.restorer).sha256===I.member_bound.additional_restorer.sha256&&H(I.additional_descriptor).sha256===I.member_bound.additional_descriptor.sha256&&H(I.restorer).sha256===I.baseline_restorer_sha&&H(I.additional_descriptor).sha256===I.baseline_additional_sha,"Original five imports retained without reexecution");
 const paths=Object.values(groups).flat(),extras=I.member_bound.transport_extra_paths;
 ck("182 exact unique predicted members",paths.length===182&&new Set(paths).size===182&&same(paths,I.member_bound.expected_original_member_paths)&&I.member_bound.expected_original_members===182&&I.member_bound.expected_original_manifest_pins===181,I.member_bound.groups.map(g=>[g.name,g.count]));
 ck("14 extras /196 carrier paths",extras.length===14&&same(I.member_bound.expected_carrier_paths,paths.map(p=>"members/"+p).concat(extras))&&new Set(I.member_bound.expected_carrier_paths).size===196&&I.member_bound.complete_compare_limit===300,{original:182,extra:14,total:196});
 ck("saved upload identity/count",I.saved_log.includes("there will be 182 files uploaded")&&I.saved_log.includes("Artifact ID "+I.original.artifact_id)&&I.saved_log.includes("Final size is "+I.original.artifact_bytes+" bytes.")&&I.saved_log.includes(I.original.artifact_sha256),"Saved terminal only");
 ck("no cohort/failed object in inventory",!paths.includes("accepted-targets.json")&&paths.filter(x=>x.startsWith("actual-target-files/")&&x.endsWith(".olean")).length===2&&!paths.some(x=>x.endsWith(".trace")&&x.startsWith("actual-target-files/")),"No fabricated accepted result");
 ck("reader/report/descriptor pending",I.intake.readiness===false&&I.intake.actual_report===null&&I.intake.actual_descriptors===null&&I.intake.intake_code===null&&I.intake.intake_review===null&&I.intake.archive.commit===null&&I.intake.intake_invocations===0&&I.intake.descriptor_templates.length===2&&I.intake.descriptor_templates.every(d=>d.status==="PENDING_ORIGINAL_BYTE_INTAKE"&&d.readiness===false),"No current runtime approval");
 for(const [i,s]of I.intake.selected_modules.entries()){
 const a=I.acceptance.accepted[i],t=I.transcript.scope.targets[i],f=I.transcript.fullTypes.modules.find(x=>x.module===s.module),d=I.intake.descriptor_templates[i];
 ck("selected"+i+" exact source/audit origins",s.module===a.module&&s.source_commit===I.original.head_sha&&s.original_source_packet_commit===a.original_source_packet_commit&&s.source.origin_commit===t.source_origin_commit&&s.source.origin_path===t.source_origin_path&&s.audit.origin_commit===t.audit_origin_commit&&s.audit.origin_path===t.audit_origin_path,{source:s.source,audit:s.audit});
 ck("selected"+i+" exact source audit object pins",s.source.bytes===a.source_bytes&&s.source.sha256===a.source_sha256&&s.source.git_blob===t.source_git_blob&&s.audit.bytes===t.audit_bytes&&s.audit.sha256===t.audit_sha256&&s.audit.git_blob===t.audit_git_blob&&s.object.bytes===a.object.bytes&&s.object.sha256===a.object.sha256&&s.object.git_blob===null&&s.object.crc32===null,s.object);
 ck("selected"+i+" literal full3/full1 type maps",same(s.endpoints,a.endpoints)&&s.endpoints.length===[3,1][i]&&same(s.full_public_types,f.full_public_types)&&same(s.full_expanded_types,f.full_expanded_types)&&same(s.full_public_types,s.full_expanded_types)&&same(d.full_public_types,s.full_public_types),s.endpoints);
 ck("selected"+i+" original standard axioms and receipts",same(s.stage_receipts,a.stage_receipts)&&same(s.observed_axioms,a.observed_axioms)&&Object.values(s.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&s.trace===null&&s.canonical_replay_key===null,s.stage_receipts);
 for(const role of ["source","audit","object"])ck("selected"+i+" "+role+" original member",paths.includes(s[role].member)&&same(d[role],s[role]),s[role].member);
 ck("selected"+i+" actual module dependencies retained",same(s.imports,t.imports)&&t.imports.every(x=>I.intake.context_interpretation.selected_direct_imports.includes(x))&&I.intake.context_interpretation.contextual_original_imports===5,t.imports);
 }
 ck("failed/unattempted retained in intake",I.intake.context_interpretation.whole_original_member_validation_required&&I.intake.context_interpretation.third_compile_must_remain_failed&&I.intake.context_interpretation.fourth_must_remain_unattempted,"No cohort status promotion");
 for(const [label,r]of Object.entries(I.reviews)){ck(label+" genuine executed baseline",r.schema==="p196-independent-original-archive-control-review-v1"&&r.status==="PASS"&&r.reviewed_commit===I.baseline_core&&r.checks_failed===0&&r.blockers.length===0,r.reviewed_commit);for(const role of ["controller","hook","workflow"])ck(label+" baseline "+role+" exact",pinsEqual(H(I.base[role]),r[role]),r[role]);}
 ck("actual baseline success separate from pre-ref snapshot",I.baseline_observation.job.conclusion==="success"&&I.baseline_observation.carrier===I.baseline_carrier&&I.baseline_observation.transport_receipt.ref_update_status==="NOT_ATTEMPTED"&&I.baseline_observation.original_artifact_latch.requests===1&&I.request.storage_provenance.method_reference.completed_carrier===I.baseline_carrier&&I.request.storage_provenance.method_reference.executed_controller_bytes_match_preparation===true,{carrier:I.baseline_carrier,job:I.baseline_observation.job.id});
 for(const role of ["controller","hook","workflow"])ck("executed baseline "+role+" code equality",I.executed_baseline[role]===I.base[role],H(I.executed_baseline[role]));
 for(const f of I.metadata_frames)ck("whole metadata inverse "+f.path,pinsEqual(H(f.before),f.before_pin)&&pinsEqual(H(f.after),f.after_pin)&&same(JSON.parse(f.after),I.metadata[f.path])&&f.complete_raw_forward_inverse===true,{before:f.before_pin,after:f.after_pin});
 ck("storage publication binds the current branch",I.storage.publication.single_branch===I.request.branch,I.storage.publication.single_branch);
 ck("original objects remain within unchanged member cap",I.bindings.selected_modules.every(s=>s.object.bytes<=I.storage.caps.member_bytes),I.bindings.selected_modules.map(s=>s.object.bytes));
 ck("182 expected paths are regular relative names",paths.every(p=>p&&p[0]!=="/"&&!p.includes("\\")&&!p.split("/").some(x=>!x||x==="."||x==="..")),paths.length);
 ck("branch absent in bounded current ownership check",I.ownership.matching_ref.observed_empty&&I.ownership.issue.exact_proposed_branch_matches.length===0&&I.ownership.proposed_branch===I.request.branch,I.ownership.matching_ref.url);
 ck("ownership remains proposal only",I.ownership.proposal_only===true&&I.ownership.root_must_recheck_before_freeze===true&&I.ownership.ref_mutations===0,I.ownership.proposed_branch);
 return{schema:"p196-eleven-obstructions-archive-author-static-checks-v1",checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,blockers:checks.filter(x=>x.status==="FAIL"),controller_patch_records:16,hook_patch_records:1,workflow_patch_records:5,region_count:c.length,callable_count:calls.length,unchanged_callables:calls.length-changed.length,changed_callables:changed,original_endpoint_requests:0,binary_reads:0,archival_program_invocations:0,self_test_invocations:0,validator_invocations:0,native_calls:0,ref_mutations:0};
}
export function verifyPublishedPreparation(inputParts){return verifyElevenObstructionsArchive(JSON.parse(inputParts.join('')),hashText,pythonRegions);}
