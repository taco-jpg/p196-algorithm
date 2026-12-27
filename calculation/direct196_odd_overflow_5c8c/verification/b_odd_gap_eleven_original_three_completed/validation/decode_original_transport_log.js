function parseOriginalTransportLog(raw,expected,H){
 if(typeof raw!=="string"||!Array.isArray(expected.texts)||!Array.isArray(expected.binaries))throw Error("exact inputs required");
 const lines=raw.split("\n").map(s=>s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,"")),frames=[],declared=[],binaries=[],receipts=[],errors=[];
 let open=null;
 for(let i=0;i<lines.length;i++){
  const line=lines[i];
  if(line.startsWith("BEGIN_ORIGINAL_DIAGNOSTIC ")){
   if(open){errors.push({type:"nested_begin",line:i+1});break;}
   let record;try{record=JSON.parse(line.slice(26));}catch(e){errors.push({type:"invalid_begin_json",line:i+1});break;}
   const wanted=expected.prefix+expected.texts[frames.length];
   if(record.member!==wanted||!Number.isSafeInteger(record.bytes)||record.bytes<0||record.bytes>1048576||!/^[0-9a-f]{64}$/.test(record.sha256)){errors.push({type:"unexpected_frame",line:i+1,record,wanted});break;}
   open={record,begin_line:i+1,data:[]};continue;
  }
  if(open){
   if(line==="END_ORIGINAL_DIAGNOSTIC "+open.record.member){
    const emitted=open.data.join("\n")+"\n";let body=null,extra=false;
    if(H.bytes(emitted)===open.record.bytes&&H.sha256(emitted)===open.record.sha256)body=emitted;
    else{const s=emitted.slice(0,-1);if(H.bytes(s)===open.record.bytes&&H.sha256(s)===open.record.sha256){body=s;extra=true;}}
    if(body===null){errors.push({type:"frame_hash_mismatch",member:open.record.member,begin_line:open.begin_line,end_line:i+1,declared:open.record,emitted_bytes:H.bytes(emitted)});break;}
    frames.push({...open.record,body,git:H.git(body),begin_line:open.begin_line,end_line:i+1,framing_newline_added:extra});open=null;continue;
   }
   open.data.push(line);continue;
  }
  if(line.startsWith("ORIGINAL_BINARY_DECLARED_SIZE ")){try{declared.push({...JSON.parse(line.slice("ORIGINAL_BINARY_DECLARED_SIZE ".length)),line:i+1});}catch(e){errors.push({type:"invalid_size_record",line:i+1});}}
  else if(line.startsWith("ORIGINAL_BINARY_INPUT ")){try{binaries.push({...JSON.parse(line.slice("ORIGINAL_BINARY_INPUT ".length)),line:i+1});}catch(e){errors.push({type:"invalid_binary_record",line:i+1});}}
  else if(line.startsWith('{"')&&line.includes('"EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED"')){try{const p=JSON.parse(line);if(p.status==="EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED")receipts.push({record:p,line:i+1,original_line:line});}catch(e){errors.push({type:"invalid_writer_receipt",line:i+1});}}
 }
 if(open)errors.push({type:"unterminated_frame",member:open.record.member,begin_line:open.begin_line});
 for(let i=0;i<binaries.length;i++){const b=binaries[i],d=declared.find(x=>x.member===b.member);if(b.member!==expected.prefix+expected.binaries[i]||!Number.isSafeInteger(b.bytes)||b.bytes<=0||b.bytes>16777216||!/^[0-9a-f]{64}$/.test(b.sha256)||!d||d.bytes!==b.bytes)errors.push({type:"completed_binary_metadata_mismatch",index:i});}
 return{schema:"p196.original-transport-log-decoding.v1",complete:errors.length===0&&frames.length===expected.texts.length&&binaries.length===expected.binaries.length&&declared.length===expected.binaries.length&&receipts.length===1,raw_bytes:H.bytes(raw),raw_sha256:H.sha256(raw),frames,binary_declared_sizes:declared,binary_records:binaries,writer_receipts:receipts,errors,scope:"Frame bytes authenticated against original stdout declarations; binary rows are reported custody metadata, not bytes acquired by this parser. Producer raw API bodies are not present in stdout."};
}
