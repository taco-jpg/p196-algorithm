function(log,utilitySource) {
 const U=Function(utilitySource+";return P196RawDataBytes;")(),groups=new Map(),rows=[],visibility=[],malformed=[],transportBOMLines=[];
 for(const [i,original] of log.split("\n").entries()){
  if(original.charCodeAt(0)===65279)transportBOMLines.push(i+1);
  const line=original.replace(/\r$/,"").replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\s+/,"");
  if(!line.startsWith("{")||!line.endsWith("}"))continue;
  let q;try{q=JSON.parse(line)}catch(e){malformed.push(i+1);continue}
  if(q.schema==="p196-correlated-zero-prefix9-raw-current-chunk-v1"){
   if(!["canonical_report","full_acceptance","full_imported_audits","current_intake"].includes(q.role)||q.encoding!=="base64"||q.raw_json_reserialized!==false||q.acceptance_claimed!==false)throw Error("Invalid raw chunk metadata");
   if(!groups.has(q.role))groups.set(q.role,[]);groups.get(q.role).push({...q,log_line:i+1});
  }else if(q.schema==="p196-correlated-zero-prefix9-raw-current-visibility-v1")visibility.push(q);
  else rows.push({log_line:i+1,value:q});
 }
 const files={},manifest=[];let total=0;
 for(const [role,chunks]of groups){
  const first=chunks[0];if(chunks.length!==first.part_count||first.part_count<1||!Number.isSafeInteger(first.part_count))throw Error("Incomplete "+role+" chunk sequence");
  const raw=new Uint8Array(first.whole.bytes);if(raw.length>8388608)throw Error("Per-file bound exceeded");
  let offset=0;const parts=[];
  for(const [i,q]of chunks.entries()){
   if(q.part_index!==i||q.part_count!==chunks.length||q.offset!==offset||q.path!==first.path||JSON.stringify(q.whole)!==JSON.stringify(first.whole))throw Error("Chunk position/binding mismatch "+role);
   const transport=U.rawIdentity(U.utf8Encode(q.data));U.assertIdentity(transport,q.transport,"chunk ASCII transport");
   const bytes=U.decodeCanonicalBase64(q.data),part=U.rawIdentity(bytes);U.assertIdentity(part,q.raw_part,"raw chunk bytes");
   if(bytes.length<1||bytes.length>49152||(i<chunks.length-1&&bytes.length!==49152)||offset+bytes.length>raw.length)throw Error("Chunk bounds mismatch");
   raw.set(bytes,offset);parts.push({log_line:q.log_line,index:i,offset,raw:part,transport});offset+=bytes.length;
  }
  if(offset!==raw.length)throw Error("Whole raw length mismatch");
  const identity=U.rawIdentity(raw);U.assertIdentity(identity,first.whole,"complete current raw file");
  const text=U.utf8Decode(raw);if(!U.equalBytes(U.utf8Encode(text),raw))throw Error("Raw UTF-8 roundtrip mismatch");
  const analysis=U.parseLosslessJSON(text);
  files[role]={path:first.path,text,identity,value:analysis.value,lossless_statistics:analysis.statistics,parts};
  manifest.push({role,path:first.path,identity,part_count:parts.length,parts,lossless_statistics:analysis.statistics});total+=identity.bytes;
 }
 if(total>16777216)throw Error("Total current raw export bound exceeded");
 return{schema:"p196-current-raw-job-log-extraction-v1",files,manifest,non_chunk_rows:rows,visibility,malformed_json_lines:malformed,total_raw_bytes:total,raw_files:manifest.length,transport_bom_lines:transportBOMLines,chunk_count:manifest.reduce((n,r)=>n+r.part_count,0),original_log_acquisitions:1};
}
