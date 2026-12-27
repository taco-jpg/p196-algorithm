function observeSeededClosedNamespaceRepair1TwoHeaders(raw, expectedPin, pinText) {
  const requireValue=(v,m)=>{if(!v)throw Error(m);};
  const MAX=67108864,BOUND=16384;
  requireValue(typeof raw==='string'&&raw.length<=MAX,'Whole original string bound');
  let utf8Bytes=0;
  for(let i=0;i<raw.length;i++){const c=raw.charCodeAt(i);if(c<0x80)utf8Bytes++;else if(c<0x800)utf8Bytes+=2;else if(c>=0xD800&&c<=0xDBFF){requireValue(i+1<raw.length,'Unpaired high surrogate');const d=raw.charCodeAt(++i);requireValue(d>=0xDC00&&d<=0xDFFF,'Unpaired high surrogate');utf8Bytes+=4;}else{requireValue(c<0xDC00||c>0xDFFF,'Unpaired low surrogate');utf8Bytes+=3;}requireValue(utf8Bytes<=MAX,'Whole UTF8 byte bound');}
  requireValue(expectedPin&&Number.isSafeInteger(expectedPin.bytes)&&expectedPin.bytes===utf8Bytes&&/^[0-9a-f]{64}$/.test(expectedPin.sha256)&&/^[0-9a-f]{40}$/.test(expectedPin.git_blob),'Exact externally supplied whole-raw pin');
  const actualPin=pinText(raw);
  requireValue(actualPin.bytes===expectedPin.bytes&&actualPin.sha256===expectedPin.sha256&&actualPin.git_blob===expectedPin.git_blob,'Whole original hash before any protocol JSON parsing');
  const headers=[];let at=0,lineNumber=0,totalHeaderBytes=0;
  while(at<raw.length&&headers.length<2){
    const end=raw.indexOf('\n',at),stop=end<0?raw.length:end,line=raw.slice(at,stop),offset=at;at=end<0?raw.length:end+1;lineNumber++;
    if(!line.includes('"kind":"OWNED_'))continue;
    const open=line.indexOf('{');
    requireValue(open===0||/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.slice(0,open)),'Exact timestamped protocol prefix');
    const text=line.slice(open).trim(),kind=/"kind":"(OWNED_[A-Z_]+)"/.exec(text);
    requireValue(kind,'Bounded header kind');
    requireValue(headers.length===0?kind[1]==='OWNED_DIAGNOSTIC_BEGIN':kind[1]==='OWNED_FILE_NOT_EXPORTED'||kind[1]==='OWNED_FILE_BEGIN','Only first begin and first-file metadata; no chunk parsing');
    requireValue(text.length<=BOUND,'Single metadata header bound');
    const bytes=pinText(text).bytes;totalHeaderBytes+=bytes;requireValue(totalHeaderBytes<=BOUND,'Combined metadata header byte bound');
    const value=JSON.parse(text);
    requireValue(value&&typeof value==='object'&&!Array.isArray(value)&&value.kind===kind[1],'Metadata object');
    headers.push({line:lineNumber,offset,bytes,kind:kind[1],value});
  }
  requireValue(headers.length===2,'Two complete initial protocol metadata headers required');
  const begin=headers[0].value,first=headers[1].value;
  requireValue(begin.schema==='p196-native-seeded-edge-trace-owned-original-compile-official-stdout-v1'&&begin.mode==='READ_ONLY_ORIGINAL_EXISTING_FILES'&&begin.files_planned===37&&begin.maximum_file_bytes===4194304&&begin.maximum_total_bytes===16777216&&begin.chunk_bytes===3072&&begin.no_stage_success_inferred_from_presence_or_absence===true,'Frozen diagnostic beginning');
  for(const k of ['proof_calls','restoration_calls','compiler_calls','checker_calls','controls','queries','network_calls','git_writes'])requireValue(begin[k]===0,'Diagnostic zero counter '+k);
  const suffix='/reproduction/actual196_native_seeded_edge_trace_41ada/hosted_closed_namespace_repair1_compile/execution_evidence/failure.json';
  requireValue(first.role==='coordinator_failure'&&typeof first.path==='string'&&first.path.endsWith(suffix),'First canonical role/path');
  const workspace=first.path.slice(0,-suffix.length);
  requireValue(workspace==='/home/runner/work/p196-algorithm/p196-algorithm','Actual workspace equals reviewed fixed path');
  return {schema:'p196.seeded_closed_namespace_repair1.two_initial_metadata_headers.v1',whole_original:actualPin,whole_utf8_bytes:utf8Bytes,whole_identity_checked_before_json:true,headers,header_count:2,header_bytes:totalHeaderBytes,actual_provider_workspace:workspace,payload_chunks_read:0,payload_decodes:0,proof_outcome_inferred:false};
}