function observeFrozenRepair5Headers(raw, identity, boundary, utf8Bytes) {
  const records=[],headers=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,actual,expected)=>records.push({id,pass:same(actual,expected),actual,expected});
  if(!identity.pass||!identity.complete_utf8_hashed||identity.protocol_JSON_parses!==0)throw Error('Complete saved identity required before header observation');
  let cursor=0,lineNumber=0,totalBytes=0,jsonParses=0;
  while(cursor<raw.length&&headers.length<boundary.maximum_headers){
    const end=raw.indexOf('\n',cursor),stop=end<0?raw.length:end;
    const line=raw.slice(cursor,stop);lineNumber++;
    if(line.includes(boundary.selector.protocol_marker)){
      const at=line.indexOf('{'),prefix=at<0?'':line.slice(0,at);
      if(at<0||!(at===0||new RegExp(boundary.selector.timestamp_prefix_regex).test(prefix)))throw Error('Protocol header has an invalid timestamp prefix');
      const bytes=utf8Bytes(line).length;
      if(bytes>boundary.maximum_header_utf8_bytes||totalBytes+bytes>boundary.maximum_header_total_utf8_bytes)throw Error('Frozen header byte limit exceeded before JSON parsing');
      const json=line.slice(at).trim(),m=/"kind":"(OWNED_[A-Z_]+)"/.exec(json);
      const allowed=headers.length===0?['OWNED_DIAGNOSTIC_BEGIN']:boundary.second_header.allowed_kinds;
      if(!m||!allowed.includes(m[1]))throw Error('Unexpected protocol kind; no payload JSON parsed');
      jsonParses++;
      const value=JSON.parse(json);
      headers.push({index:headers.length,line_number:lineNumber,utf16_offset:cursor,utf8_bytes:bytes,prefix,raw_line:line,value});
      totalBytes+=bytes;
    }
    cursor=end<0?raw.length:end+1;
  }
  check('headers/exact_count',headers.length,2);
  check('headers/parse_count',jsonParses,2);
  if(headers.length!==2)return {headers,records,json_parses:jsonParses,total_header_utf8_bytes:totalBytes,pass:false};
  const first=headers[0].value,second=headers[1].value;
  check('BEGIN/exact_keys',Object.keys(first).sort(),Object.keys(boundary.first_header).sort());
  for(const [key,value] of Object.entries(boundary.first_header))check('BEGIN/'+key,first[key],value);
  check('role0/role',second.role,boundary.second_header.role);
  check('role0/exact_workspace_path',second.path,boundary.second_header.path);
  check('role0/allowed_kind',boundary.second_header.allowed_kinds.includes(second.kind),true);
  if(second.kind==='OWNED_FILE_BEGIN'){
    check('role0/present_exact_keys',Object.keys(second).sort(),boundary.second_header.allowed_present_fields.slice().sort());
    check('role0/present_status',second.status,boundary.second_header.present_status);
    check('role0/bounded_bytes',Number.isSafeInteger(second.bytes)&&second.bytes>=0&&second.bytes<=2097152,true);
    check('role0/metadata_sha256',typeof second.sha256==='string'&&/^[0-9a-f]{64}$/.test(second.sha256),true);
    check('role0/metadata_chunks',second.chunks,Math.ceil(second.bytes/3072));
  }else{
    check('role0/absence_status',boundary.second_header.absence_statuses.includes(second.status),true);
    check('role0/absence_allowed_keys',Object.keys(second).every(k=>boundary.second_header.allowed_absent_fields.includes(k)),true);
    check('role0/absence_required_keys',boundary.second_header.required_absent_fields.every(k=>Object.hasOwn(second,k)),true);
    check('role0/optional_size',second.bytes===undefined||(Number.isSafeInteger(second.bytes)&&second.bytes>=0),true);
    check('role0/optional_error_class',second.error_class===undefined||(typeof second.error_class==='string'&&/^[A-Za-z_][A-Za-z0-9_.]{0,199}$/.test(second.error_class)),true);
  }
  return {schema:'p196-independent-repair5-frozen-two-header-observation-v1',headers,records,json_parses:jsonParses,total_header_utf8_bytes:totalBytes,payload_JSON_parses:0,chunk_decodes:0,terminal_record_parses:0,receipt_inspections:0,decoder_invocations:0,original_requests:0,pass:records.every(r=>r.pass)};
}
return observeFrozenRepair5Headers;
