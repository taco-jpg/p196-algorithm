/* Pure source-only reader for one already-admitted ray object's original binary bytes.
   Derived framing primitives: a13a1027d628436e2c24ef7b6be74045f9343b6c.
   No I/O, execution, archive access, UTF8 decoding of the object, or mathematical admission. */
function decodeAccepted399RayOleanOriginal(log,U,expected){
 const checks=[],require=(v,m)=>{if(!v)throw Error("Accepted399 ray original: "+m);checks.push(m);};
 const FIXED={"config":{"schema":"p196-accepted399-ray-olean-original-export-v1","prefix":"ACCEPTED399_RAY_OLEAN","transfer_id":9700000000,"member":"parent399/context-original/P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.olean","record":{"bytes":602216,"computed_git_blob":"c8b6795efb31e5be4b10d73fafafc27c185ab55f","sha256":"cff119123094709c374f006a5255ea666c1781b357fd114863ea7478d89a8253"},"receipt":"receipts/accepted399-ray-olean-export.json","custody_receipt":"receipts/accepted399-context-custody.json","raw_byte_cap":1048576,"console_byte_cap":2097152,"chunk_raw_bytes":12288,"chunk_base64_bytes":16384,"wall_seconds":20,"maximum_files":1,"native_raw_members_added":0,"host_binding_members_added":0,"accepted_dependency_native_runs":0,"provider_requests":0,"original_bytes_rewritten":0,"missing_originals_synthesized":0},"parent_execution":{"source_commit":"d9929153c8755b7ebf2da85e91a6c3e264a50a89","base_commit":"6a4e5c3ad57001520ed104e6cddb06096da78a6a","run_id":52159488051,"job_id":161288815959,"attempt":1,"terminal_outcome":"SUCCESS"},"parent_artifact":{"id":17995883372,"bytes":3680759268,"sha256":"e3ae4dc844acf3591ba5db420e0de51b7f6d0d5c45778ae3fd41a840cf615a37"},"parent_root":{"bytes":19514,"computed_git_blob":"013d2e9b0ca67af8319e961f829375a7b59cd75c","sha256":"2e14221c5fbad8de6f5ba0abab1819ae902196ec8375150c8a3c3137799d7ae8"},"parent_peer":{"bytes":44859,"computed_git_blob":"8d88f90cb7a029a2f31d62de17cb7e817944f13a","sha256":"02b8032c578b85e3b0a2c3542fb55c6b7685b63866cae40d5436cad06bf158e5"}};
 const cfg=FIXED.config,own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const same=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
 const keys=(v,w,m)=>{require(v&&typeof v==="object"&&!Array.isArray(v),m+" object");same(Object.keys(v).sort(),w.slice().sort(),m+" exact fields");};
 const safe=n=>Number.isSafeInteger(n)&&n>=0;
 function norm(r){require(r&&typeof r==="object","whole byte record");const gs=["computed_git_blob","git_blob"].filter(k=>own(r,k)).map(k=>r[k]);require(safe(r.bytes)&&gs.length>0&&gs.every(g=>typeof g==="string"&&/^[0-9a-f]{40}$/.test(g)&&g===gs[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"unambiguous byte identity");return{bytes:r.bytes,computed_git_blob:gs[0],sha256:r.sha256};}
 require(typeof log==="string"&&expected&&typeof expected==="object","whole original LOG and explicit current provenance");
 const ex=expected.current_execution,executionKeys=["source_commit","base_commit","run_id","job_id","attempt"];
 keys(ex,executionKeys,"current execution");
 require(/^[0-9a-f]{40}$/.test(ex.source_commit)&&/^[0-9a-f]{40}$/.test(ex.base_commit)&&safe(ex.run_id)&&ex.run_id>0&&safe(ex.job_id)&&ex.job_id>0&&ex.attempt===1,"bound actual current execution");
 require(ex.source_commit!==FIXED.parent_execution.source_commit&&ex.run_id!==FIXED.parent_execution.run_id&&ex.job_id!==FIXED.parent_execution.job_id,"current and historical parent executions differ");
 require(typeof expected.require_complete==="boolean","explicit complete-delivery or diagnostic mode");
 const logBytes=U.utf8Encode(log,33554432),logRecord=U.rawIdentity(logBytes);
 U.assertIdentity(logRecord,norm(expected.log_record),"whole original job LOG");
 const frames=[],reports=[];let begin=null,complete=null,report=null,reportRecord=null,bytesRead=0,raw=null,exportSeen=false,frameBytes=0;
 const parts=[];
 const clean=l=>l.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
 const headerKeys=["schema","source_commit","run_id","attempt","current_execution","parent399_execution","parent399_artifact","parent399_root_adoption_record","parent399_independent_review_record","custody_receipt_record","transfer_id","member","record","chunks","chunk_raw_bytes","native_raw_members_added","new_native_acceptance"];
 function execution(v,label){require(v.source_commit===ex.source_commit&&v.run_id===String(ex.run_id)&&v.attempt==="1",label+" environment strings");same(v.current_execution,ex,label+" current five-field execution");same(v.parent399_execution,FIXED.parent_execution,label+" genuine accepted parent execution");same(v.parent399_artifact,FIXED.parent_artifact,label+" genuine parent artifact");U.assertIdentity(norm(v.parent399_root_adoption_record),FIXED.parent_root,label+" final parent Root adoption");}
 function header(v){
  keys(v,headerKeys,"binary BEGIN");execution(v,"binary BEGIN");
  require(v.schema===cfg.schema&&v.transfer_id===cfg.transfer_id&&v.member===cfg.member&&v.chunk_raw_bytes===cfg.chunk_raw_bytes&&v.chunks===50&&v.native_raw_members_added===0&&v.new_native_acceptance===false,"exact binary BEGIN protocol");
  U.assertIdentity(norm(v.record),cfg.record,"fixed already-admitted ray object");
  U.assertIdentity(norm(v.parent399_independent_review_record),FIXED.parent_peer,"fixed parent independent admission");
  require(norm(v.custody_receipt_record).bytes>0&&norm(v.custody_receipt_record).bytes<=8388608,"reported authenticated parent custody receipt identity");
 }
 const originalLines=log.split("\n");
 for(let i=0;i<originalLines.length;i++){
  const line=clean(originalLines[i]);if(!line.startsWith(cfg.prefix+"_"))continue;
  const m=/^ACCEPTED399_RAY_OLEAN_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
  require(m!==null,"strict recognized ray frame");require(!exportSeen,"no binary frame after EXPORT");
  const size=U.utf8Encode(line+"\n").length;frameBytes+=size;
  require(frameBytes<=cfg.console_byte_cap&&frames.length<53,"fixed console/frame bounds");
  const v=U.parseLosslessJSON(m[2]).value,kind=m[1];
  frames.push({kind,line_number:i+1,frame_bytes:size});
  if(kind==="BEGIN"){require(begin===null&&parts.length===0&&complete===null,"one initial binary BEGIN");header(v);begin=v;continue;}
  if(kind==="CHUNK"){
   require(begin!==null&&complete===null,"chunk inside begun uncompleted transfer");
   keys(v,["transfer_id","member","index","count","base64"],"binary CHUNK");
   require(v.transfer_id===cfg.transfer_id&&v.member===cfg.member&&v.index===parts.length&&v.count===50&&parts.length<50,"strict serial binary chunk index/count");
   require(typeof v.base64==="string"&&v.base64.length<=cfg.chunk_base64_bytes,"encoded chunk bound");
   const b=U.decodeCanonicalBase64(v.base64),wanted=Math.min(cfg.chunk_raw_bytes,cfg.record.bytes-parts.length*cfg.chunk_raw_bytes);
   require(b.length===wanted,"exact binary chunk extent");parts.push(b);bytesRead+=b.length;
   require(bytesRead<=cfg.record.bytes&&bytesRead<=cfg.raw_byte_cap,"cumulative exact binary raw bound");continue;
  }
  if(kind==="COMPLETE"){
   require(begin!==null&&complete===null&&parts.length===50&&bytesRead===602216,"all original chunks precede COMPLETE");
   keys(v,[...headerKeys,"status"],"binary COMPLETE");
   require(v.status==="COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES","literal binary completion status");
   const bare={...v};delete bare.status;same(bare,begin,"complete original header equals BEGIN");
   raw=new Uint8Array(bytesRead);let offset=0;for(const b of parts){raw.set(b,offset);offset+=b.length;}
   require(offset===cfg.record.bytes,"whole original binary length");U.assertIdentity(U.rawIdentity(raw),cfg.record,"whole original binary Git/SHA/size");
   complete=v;continue;
  }
  exportSeen=true;keys(v,["schema","receipt","record","report"],"binary EXPORT");
  require(v.schema===cfg.schema&&v.receipt===cfg.receipt,"fixed binary report schema/receipt");
  reportRecord=norm(v.record);require(reportRecord.bytes>0&&reportRecord.bytes<=1048576,"reported exporter receipt bound");
  report=v.report;reports.push(v);
  keys(report,["schema","status","source_commit","run_id","attempt","current_execution","parent399_execution","parent399_artifact","parent399_root_adoption_record","custody_receipt_record","files","missing_originals","export_errors","raw_original_bytes_read","chunks_sent","raw_frame_console_bytes","caps","native_raw_members_added","host_binding_members_added","accepted_dependency_native_runs","provider_requests","native_processes","original_bytes_rewritten","missing_originals_synthesized","new_native_acceptance"],"whole binary export report");
  require(report.schema===cfg.schema&&report.source_commit===ex.source_commit&&report.run_id===String(ex.run_id)&&report.attempt==="1","report original current source/run strings");
  same(report.parent399_execution,FIXED.parent_execution,"report exact accepted parent execution");same(report.parent399_artifact,FIXED.parent_artifact,"report parent artifact");U.assertIdentity(norm(report.parent399_root_adoption_record),FIXED.parent_root,"report parent Root adoption");same(report.caps,cfg,"all exact binary export limits");
  require(report.current_execution===null||U.equalLosslessValues(report.current_execution,ex),"partial or exact genuine current nested execution");
  require(report.custody_receipt_record===null||norm(report.custody_receipt_record).bytes>0,"partial or genuine custody record");
  for(const k of ["native_raw_members_added","host_binding_members_added","accepted_dependency_native_runs","provider_requests","native_processes","original_bytes_rewritten","missing_originals_synthesized"])require(report[k]===0,"reported zero operation "+k);
  require(report.new_native_acceptance===false,"delivery adds no new native acceptance");
  require(Array.isArray(report.missing_originals)&&Array.isArray(report.export_errors)&&new Set(report.missing_originals).size===report.missing_originals.length&&report.missing_originals.every(n=>[cfg.member,cfg.custody_receipt].includes(n)),"genuine bounded missing originals");
  require(report.export_errors.every(r=>r&&r.member===cfg.member&&typeof r.type==="string"&&typeof r.message==="string"),"original bounded export errors");
  require(safe(report.raw_original_bytes_read)&&report.raw_original_bytes_read<=cfg.raw_byte_cap&&report.raw_original_bytes_read>=bytesRead&&safe(report.chunks_sent)&&report.chunks_sent===parts.length,"original partial byte/chunk accounting");
  require(report.raw_frame_console_bytes===frameBytes-size,"report exact pre-EXPORT frame bytes");
  keys(report.files,complete?[cfg.member]:[],"report complete original files");
  if(complete){U.assertIdentity(norm(report.files[cfg.member]),cfg.record,"report complete binary identity");same(report.current_execution,ex,"complete report current execution");U.assertIdentity(norm(report.custody_receipt_record),norm(begin.custody_receipt_record),"report and original header same custody identity");}
  const ok=complete!==null&&report.missing_originals.length===0&&report.export_errors.length===0;
  require(report.status===(ok?"COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES":"PRESENT_ACCEPTED_RAY_ORIGINAL_ONLY_NO_COMPLETE_DELIVERY_CLAIM"),"honest complete versus partial delivery report");
  if(ok)require(report.raw_original_bytes_read===602216&&report.chunks_sent===50,"complete original byte/chunk total");
 }
 const delivered=complete!==null&&report!==null&&report.status==="COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES";
 if(expected.require_complete)require(delivered,"requested whole genuine ray delivery");
 const files=complete?[{transfer_id:cfg.transfer_id,member:cfg.member,record:U.rawIdentity(raw),base64:U.encodeCanonicalBase64(raw),current_execution:ex,parent399_execution:FIXED.parent_execution,parent399_artifact:FIXED.parent_artifact,parent399_root_adoption_record:FIXED.parent_root,parent399_independent_review_record:FIXED.parent_peer,custody_receipt_record:norm(begin.custody_receipt_record)}]:[];
 return{schema:"p196-accepted399-ray-olean-original-decoder-v1",status:delivered?"COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES":"ONLY_GENUINE_PRESENT_BINARY_FRAMES_NO_COMPLETE_DELIVERY_CLAIM",original_log:logRecord,current_execution:ex,parent399_execution:FIXED.parent_execution,parent399_artifact:FIXED.parent_artifact,parent399_root_adoption_record:FIXED.parent_root,parent399_independent_review_record:FIXED.parent_peer,frame_count:frames.length,frame_bytes:frameBytes,frames,raw_bytes:complete?cfg.record.bytes:0,received_chunk_bytes:bytesRead,received_chunks:parts.length,files,incomplete:begin&&!complete?[{transfer_id:cfg.transfer_id,member:cfg.member,received_chunks:parts.length,expected_chunks:50}]:[],reports,export_report_record:reportRecord,delivery_complete:delivered,binary_utf8_decoding_performed:false,native_raw_members_added:0,host_binding_members_added:0,provider_requests:0,archive_requests:0,native_actions:0,mathematical_admission:false,new_native_acceptance:false,missing_bytes_synthesized:0,receipt_body_held:false,checks,check_count:checks.length};
}
