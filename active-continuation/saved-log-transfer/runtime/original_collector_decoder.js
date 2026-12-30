return function makeLogRecovery(H) {
 const PREFIX="P196-FULL-CUSTODY-V1 ",MAX_LOG=33554432,MAX_FRAMED=32505856,CHUNK=24576;
 const eq=(a,b)=>canonical(a)===canonical(b);
 const pinEq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const canonical=v=>v===null?"null":Array.isArray(v)?"["+v.map(canonical).join(",")+"]":typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
 const need=(x,code)=>{if(!x)throw Error(code);};
 const b64encode=data=>{const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];for(let i=0;i<data.length;i+=3){const v=(data[i]<<16)|((data[i+1]||0)<<8)|(data[i+2]||0);out.push(A[(v>>>18)&63]+A[(v>>>12)&63]+(i+1<data.length?A[(v>>>6)&63]:"=")+(i+2<data.length?A[v&63]:"="));}return out.join("");};
 function base64(raw){
  need(typeof raw==="string"&&raw.length<=32768&&raw.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(raw),"BASE64_SYNTAX");
  const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",length=raw.length/4*3-(raw.endsWith("==")?2:raw.endsWith("=")?1:0),out=new Uint8Array(length);let k=0;
  for(let i=0;i<raw.length;i+=4){const v=(A.indexOf(raw[i])<<18)|(A.indexOf(raw[i+1])<<12)|((raw[i+2]==="="?0:A.indexOf(raw[i+2]))<<6)|(raw[i+3]==="="?0:A.indexOf(raw[i+3]));for(const n of [16,8,0])if(k<length)out[k++]=(v>>>n)&255;}
  need(b64encode(out)===raw,"BASE64_CANONICAL");return out;
 }
 function decodeFrames(text){
  need(typeof text==="string"&&H.utf8(text).length<=MAX_LOG,"WHOLE_JOB_LOG_BOUND");
  const frames=[];
  for(let line of text.split("\n")){
   if(line.endsWith("\r"))line=line.slice(0,-1);
   const at=line.indexOf(PREFIX);
   if(at<0)continue;
   const before=line.slice(0,at);
   if(before!==""&&!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z +$/.test(before))continue;
   const body=line.slice(at+PREFIX.length),value=JSON.parse(body);
   need(canonical(value)===body,"CANONICAL_FRAME_OR_DUPLICATE_JSON_KEY");
   need(body.length+PREFIX.length+1<=40000,"LINE_BOUND");
   frames.push({value,raw:PREFIX+body+"\n"});
  }
  need(frames.length>=4&&frames[0].value.type==="BEGIN"&&frames.at(-1).value.type==="END","COMPLETE_BEGIN_END");
  const begin=frames[0].value,end=frames.at(-1).value;
  need(begin.schema==="p196.full-failure-log-custody.frames.v1"&&begin.chunk_bytes===CHUNK&&Number.isInteger(begin.files)&&begin.files>0&&begin.files<=10,"BEGIN_SCOPE");
  const transcript=frames.slice(0,-1).map(x=>x.raw).join("");
  need(end.complete===true&&end.native_acceptance===false&&end.prior_frames===frames.length-1&&end.prior_bytes===H.utf8(transcript).length&&end.prior_sha256===H.sha256(H.utf8(transcript)),"COMPLETE_TRANSCRIPT");
  need(H.utf8(transcript+frames.at(-1).raw).length<=MAX_FRAMED-8192,"FRAMED_OUTPUT_BOUND");
  const files=[],ids=new Set();let cursor=1;
  while(cursor<frames.length-1){
   const d=frames[cursor++].value;
   need(d.type==="FILE"&&typeof d.id==="string"&&/^[a-z0-9-]{1,40}$/.test(d.id)&&!ids.has(d.id),"UNIQUE_FILE");
   ids.add(d.id);
   need(typeof d.path==="string"&&typeof d.role==="string"&&d.identity&&Number.isInteger(d.identity.bytes)&&d.identity.bytes>=0&&d.identity.bytes<=16777216&&/^[0-9a-f]{40}$/.test(d.identity.git_blob)&&/^[0-9a-f]{64}$/.test(d.identity.sha256),"FILE_DESCRIPTOR");
   need(Number.isInteger(d.chunks)&&d.chunks===Math.ceil(d.identity.bytes/CHUNK),"FILE_CHUNK_COUNT");
   const data=new Uint8Array(d.identity.bytes);
   for(let i=0;i<d.chunks;i++){
    const c=frames[cursor++]?.value;
    need(c?.type==="CHUNK"&&c.id===d.id&&c.index===i&&c.offset===i*CHUNK,"ORDERED_COMPLETE_CHUNK");
    const decoded=base64(c.base64);
    need(decoded.length===Math.min(CHUNK,data.length-i*CHUNK)&&c.bytes===decoded.length&&c.sha256===H.sha256(decoded),"CHUNK_EXTENT_SHA256");
    data.set(decoded,i*CHUNK);
   }
   const tail=frames[cursor++]?.value;
   need(tail?.type==="FILE_END"&&tail.id===d.id&&tail.chunks===d.chunks&&pinEq(tail.identity,d.identity),"EXACT_FILE_END");
   need(pinEq(H.identity(data),d.identity),"WHOLE_FILE_IDENTITY");
   files.push({id:d.id,role:d.role,path:d.path,identity:d.identity,chunks:d.chunks,data});
  }
  need(cursor===frames.length-1&&files.length===begin.files&&files.length===end.files.length,"COMPLETE_FILE_COUNT");
  const descriptors=files.map(({data,...rest})=>rest);
  need(eq(end.files,descriptors),"END_ORDERED_FILE_INDEX");
  return{schema:"p196.full-failure-log-custody.decoded.v1",context:begin.context,files,framed_bytes:H.utf8(transcript+frames.at(-1).raw).length,whole_job_log:H.pin(text),native_acceptance:false};
 }

 function carrierGroups(text){
  need(typeof text==="string"&&H.utf8(text).length<=MAX_LOG,"WHOLE_JOB_LOG_BOUND");
  const groups=[];let open=null,total=0;
  for(let line of text.split("\n")){
   if(line.endsWith("\r"))line=line.slice(0,-1);
   const at=line.indexOf(PREFIX);if(at<0)continue;
   const lead=line.slice(0,at);
   if(lead!==""&&!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z +$/.test(lead))continue;
   const raw=PREFIX+line.slice(at+PREFIX.length)+"\n";total+=H.utf8(raw).length;
   need(total<=MAX_FRAMED,"CUMULATIVE_FRAMED_OUTPUT_BOUND");
   let value;
   try{value=JSON.parse(line.slice(at+PREFIX.length));need(canonical(value)===line.slice(at+PREFIX.length),"CANONICAL_FRAME");}
   catch(error){if(open){open.lines.push(raw);open.error="INVALID_FRAME";}else groups.push({carrier:null,lines:[raw],complete:false,error:"ORPHAN_INVALID_FRAME"});continue;}
   if(value.type==="BEGIN"){
    if(open){open.error="MISSING_END";groups.push(open);}
    open={carrier:value.context?.carrier,lines:[raw],complete:false,error:null};
   }else if(open){
    open.lines.push(raw);
    if(value.type==="END"){open.complete=open.error===null;groups.push(open);open=null;}
   }else groups.push({carrier:null,lines:[raw],complete:false,error:"ORPHAN_FRAME"});
  }
  if(open){open.error=open.error||"MISSING_END";groups.push(open);}
  return{groups,framed_bytes:total,whole_job_log:H.pin(text)};
 }
 function expectedContext(context,expected,carrier){
  need(expected&&Object.keys(expected).sort().join(",")==="collector_run_id,controller,grant,helper,input","EXACT_ROOT_BOUND_RECOVERY_SELECTION");
  need(/^[0-9a-f]{40}$/.test(expected.controller)&&Number.isSafeInteger(expected.collector_run_id)&&expected.collector_run_id>0,"CURRENT_SUBJECT");
  need(context&&context.carrier===carrier,"EXACT_CARRIER");
  for(const key of ["controller","collector_run_id"])need(context[key]===expected[key],"CURRENT_CONTEXT_"+key);
  for(const key of ["input","helper","grant"])need(pinEq(context[key],expected[key]),"CURRENT_PIN_"+key);
  need(context.original_run_id===52593138768&&context.artifact_id===18178959629&&context.original_zip_sha256==="201554815d5b4a4815cb087cb654bdeb3cc03f0d6277fb4e3ec9ab92206555a9"&&context.native_acceptance===false,"FIXED_ORIGINAL_CONTEXT");
 }
 function syntheticReceipt(text,expected){
  const expectedNames=["safe_archive_complete_crc_hash","reject_path_parent","reject_path_absolute","reject_path_backslash","reject_path_drive","reject_path_empty_component","reject_file_parent_collision","reject_duplicate_json_keys","reject_nonfinite_json","reject_private_token","reject_unsigned_delivery_host","reject_authenticated_delivery_url","reject_plaintext_delivery","safe_delivery_scope","phase_exact_merged_log_failure","phase_wrong_hash_fails_preserves_original","missing_report_is_explicit_optional","missing_required_receipt_fails","two_chunk_order_length_and_hash","whole_frame_transcript_hash","reject_duplicate_file_identifier","reject_unbound_grant","metadata_http_failure_keeps_evidence","metadata_encoding_failure_keeps_evidence","metadata_identity_and_absent_success","metadata_unknown_encoding_is_not_echoed","rejection_rate_fields_and_primary","rejection_json_classes_and_privacy","rejection_numeric_header_bounds","rejection_body_prefix_bound","rejection_encoded_or_invalid_json","rejection_read_failure_closes","rejection_total_budget_and_no_original"];
  const receipts=[];
  for(let line of text.split("\n")){
   if(line.endsWith("\r"))line=line.slice(0,-1);
   const marker="P196-FULL-CUSTODY-TESTS ",at=line.indexOf(marker);if(at<0)continue;
   const prefix=line.slice(0,at);
   if(prefix!==""&&!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z +$/.test(prefix))continue;
   receipts.push(JSON.parse(line.slice(at+marker.length)));
  }
  need(receipts.length===1,"ONE_COMPLETE_SYNTHETIC_RECEIPT");
  const tests=receipts[0];
  need(tests.schema==="p196.full-failure-log-custody.synthetic-tests.v1"&&tests.count===33&&tests.failed===0&&tests.original_requests===0&&tests.repository_writes===0&&tests.native_commands===0,"ACTUAL_SYNTHETIC_RESULT");
  need(pinEq(tests.helper,expected.helper)&&pinEq(tests.input,expected.input),"ACTUAL_SYNTHETIC_SOURCE");
  need(Array.isArray(tests.tests)&&eq(tests.tests.map(x=>x.name),expectedNames)&&tests.tests.every(x=>x.pass===true),"ALL_33_ACTUAL_SYNTHETIC_NAMES");
  return tests;
 }
 function recoverOriginal(text,expected){
  const grouped=carrierGroups(text),first=grouped.groups[0];
  need(first&&first.carrier==="original-zip"&&first.complete,"FIRST_COMPLETE_ORIGINAL_ZIP_CARRIER");
  need(grouped.groups.filter(x=>x.carrier==="original-zip").length===1,"ONE_ORIGINAL_ZIP_CARRIER");
  const decoded=decodeFrames(first.lines.join(""));
  expectedContext(decoded.context,expected,"original-zip");
  need(decoded.files.length===1,"ONE_ORIGINAL_ZIP_FILE");
  const zip=decoded.files[0];
  need(zip.id==="original-zip"&&zip.role==="whole-original-zip"&&zip.path==="original.zip"&&zip.identity.bytes===6646032&&zip.identity.sha256===decoded.context.original_zip_sha256,"FIXED_WHOLE_ORIGINAL_ZIP");
  return{schema:"p196.full-failure-log-custody.recovery.v1",status:"WHOLE_ORIGINAL_ZIP_RECOVERED_ONLY",
   whole_job_log:grouped.whole_job_log,framed_bytes:grouped.framed_bytes,context:decoded.context,
   original_zip:zip,actual_synthetic_receipt:syntheticReceipt(text,expected),
   carrier_observations:grouped.groups.map(({lines,...rest})=>({...rest,observed_frames:lines.length})),
   diagnostics_complete:false,terminal_complete:false,actual_original_acquisitions:0,native_acceptance:false};
 }
 function receiptJSON(file){
  need(file.identity.bytes<=65536&&file.data.every(x=>x<128),"BOUNDED_ASCII_RECEIPT");
  return JSON.parse(Array.from(file.data,x=>String.fromCharCode(x)).join(""));
 }
 function recover(text,expected){
  const result=recoverOriginal(text,expected),grouped=carrierGroups(text),groups=grouped.groups;
  need(groups.every(x=>["original-zip","diagnostics","terminal"].includes(x.carrier)),"KNOWN_CARRIER_SCOPE");
  need(groups.filter(x=>x.carrier==="diagnostics").length<=1&&groups.filter(x=>x.carrier==="terminal").length===1,"FINITE_DISTINCT_CARRIERS");
  const last=groups.at(-1);need(last.carrier==="terminal"&&last.complete,"COMPLETE_FINAL_TERMINAL_CARRIER");
  const terminal=decodeFrames(last.lines.join(""));expectedContext(terminal.context,expected,"terminal");
  need(terminal.files.length===1&&terminal.files[0].id==="terminal"&&terminal.files[0].role==="collector-terminal"&&terminal.files[0].path==="terminal.json"&&terminal.files[0].identity.bytes<=4096,"EXACT_TERMINAL_LAYOUT");
  const value=receiptJSON(terminal.files[0]);
  need(value.schema==="p196.full-failure-log-custody.terminal.v1"&&[0,1].includes(value.exit_code)&&value.collector_controller===expected.controller&&value.collector_run_id===expected.collector_run_id,"TERMINAL_CURRENT_SUBJECT");
  for(const key of ["input","helper","grant"])need(pinEq(value[key],expected[key]),"TERMINAL_PIN_"+key);
  need(value.original_zip_gets===1&&value.signed_delivery_gets===1&&value.original_log_gets===0&&value.repository_writes===0&&value.native_commands===0&&value.native_acceptance===false,"TERMINAL_ONE_ORIGINAL_SCOPE");
  need(pinEq(value.whole_zip_preserved,result.original_zip.identity)&&value.original_zip_log_complete===true,"TERMINAL_EXACT_ZIP");
  result.terminal=terminal.files[0];result.terminal_value=value;result.terminal_complete=true;
  const part=groups.find(x=>x.carrier==="diagnostics");
  if(part?.complete){
   const diagnostic=decodeFrames(part.lines.join(""));expectedContext(diagnostic.context,expected,"diagnostics");
   const files=diagnostic.files,ids=files.map(x=>x.id);
   need(ids[0]==="inventory"&&ids[1]==="metadata"&&ids.at(-1)==="result"&&ids.length>=3&&ids.length<=7,"DIAGNOSTICS_LAYOUT");
   need(files[0].role==="complete-member-inventory"&&files[0].path==="member-inventory.json"&&files[0].identity.bytes<=262144&&files[1].role==="complete-runtime-metadata"&&files[1].path==="metadata.json"&&files[1].identity.bytes<=262144&&files.at(-1).role==="collector-result"&&files.at(-1).path==="result.json"&&files.at(-1).identity.bytes<=65536,"DIAGNOSTICS_METADATA_BOUNDS");
   const paths=new Set();let total=0;
   for(let i=2;i<files.length-1;i++){const f=files[i];need(f.id==="diagnostic-"+String(i-2).padStart(2,"0")&&f.role==="complete-original-diagnostic"&&["canonical-verification.json","canonical-verification.log","final-verification.json","job-outcomes.json"].includes(f.path)&&!paths.has(f.path),"DIAGNOSTIC_SCOPE");paths.add(f.path);total+=f.identity.bytes;}
   need(total<=16777216,"DIAGNOSTIC_TOTAL");
   const receipt=receiptJSON(files.at(-1));
   need(["COMPLETE_DATA_ONLY_NATIVE_FAILURE_PRESERVED","COMPLETE_ORIGINALS_PHASE_JOIN_FAILED"].includes(receipt.status)&&receipt.collector_controller===expected.controller&&receipt.collector_run_id===expected.collector_run_id&&receipt.collector_attempt===1,"RESULT_SUBJECT");
   for(const key of ["input","helper","grant"])need(pinEq(receipt[key],expected[key]),"RESULT_PIN_"+key);
   need(pinEq(receipt.zip,result.original_zip.identity)&&receipt.original_zip_gets===1&&receipt.signed_delivery_gets===1&&receipt.original_log_gets===0&&receipt.repository_writes===0&&receipt.downloaded_content_executed===false&&receipt.native_acceptance===false,"RESULT_SCOPE");
   result.diagnostic_files=files;result.collector_result=receipt;result.diagnostics_complete=true;
  }
  result.status=result.diagnostics_complete?"WHOLE_ZIP_DIAGNOSTICS_AND_TERMINAL_RECOVERED_DATA_ONLY":"WHOLE_ZIP_AND_TERMINAL_RECOVERED_DIAGNOSTICS_INCOMPLETE";
  result.scope="Complete byte custody only. ZIP CRC/member inventory and phase joins still require independent review. A failed collector or incomplete diagnostic carrier never grants native acceptance.";
  return result;
 }
 return{decodeFrames,carrierGroups,recoverOriginal,recover};
};
