function observeFactoredRepair6SavedRawHeaders(raw, expectedRaw, boundary, pinText) {
  const observation={schema:"p196-factored-repair6-saved-raw-two-header-observation-v1",status:"PENDING",complete_raw_pin:null,headers:[],header_json_utf8_bytes:0,decoder_invocations:0,payload_decodes:0,original_requests:0,proof_acceptance:false};
  const need=(value,message)=>{if(!value)throw Error(message);};
  const bytes=(text)=>{let n=0;for(const point of text){const c=point.codePointAt(0);need(c<0xD800||c>0xDFFF,"Unpaired UTF16 surrogate");n+=c<=0x7F?1:c<=0x7FF?2:c<=0xFFFF?3:4;}return n;};
  const keys=(value)=>Object.keys(value).sort().join(",");
  try {
    need(typeof raw==="string"&&raw.length<=67108864,"Bounded complete original UTF8 string");
    need(expectedRaw&&Number.isSafeInteger(expectedRaw.bytes)&&expectedRaw.bytes>0&&expectedRaw.bytes<=67108864,"Published complete raw byte count required");
    need(/^[0-9a-f]{64}$/.test(expectedRaw.sha256)&&/^[0-9a-f]{40}$/.test(expectedRaw.git_blob),"Published complete SHA256 and Git identity required");
    need(boundary.current_candidate.job_id===160980553881&&boundary.current_candidate.run_id===52063130207&&boundary.current_candidate.run_attempt===1&&boundary.current_candidate.source_commit==="1d31ac2bf5317daf23e19067d0810ba5138765b1","Exact frozen current provider tuple");
    const count=bytes(raw);
    need(count===expectedRaw.bytes&&count<=67108864,"Whole UTF8 size before header JSON");
    const actual=pinText(raw);
    need(actual.bytes===count&&actual.sha256===expectedRaw.sha256&&actual.git_blob===expectedRaw.git_blob,"Whole saved raw SHA256 Git and size before header JSON");
    observation.complete_raw_pin=actual;
    let start=0;
    while(start<raw.length&&observation.headers.length<2) {
      let end=raw.indexOf("\n",start);if(end<0)end=raw.length;
      const line=raw.slice(start,end);const lineStart=start;start=end<raw.length?end+1:raw.length;
      if(!line.includes('"kind":"OWNED_'))continue;
      const at=line.indexOf("{");
      need(at===0||/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.slice(0,at)),"Exact accepted timestamp or zero-column object prefix");
      const text=line.slice(at).trim();
      const countHeader=bytes(text);
      need(countHeader<=8192&&observation.header_json_utf8_bytes+countHeader<=16384,"Frozen metadata-only header bounds");
      need(!text.includes('"data_base64"'),"Payload fields are forbidden before metadata JSON parsing");
      const matches=[...text.matchAll(/"kind":"([^"]+)"/g)];
      need(matches.length===1,"One canonical kind selector");
      const expectedIndex=observation.headers.length;
      need(expectedIndex===0?matches[0][1]==="OWNED_DIAGNOSTIC_BEGIN":["OWNED_FILE_BEGIN","OWNED_FILE_NOT_EXPORTED"].includes(matches[0][1]),"Stop before parsing an unexpected owned record");
      const value=JSON.parse(text);
      observation.headers.push({index:expectedIndex,line_start_utf16:lineStart,json_start_utf16:lineStart+at,json_utf8_bytes:countHeader,value});
      observation.header_json_utf8_bytes+=countHeader;
      need(value&&typeof value==="object"&&!Array.isArray(value),"Metadata header object");
      need(JSON.stringify(value,Object.keys(value).sort())===text,"Exact compact sorted producer JSON");
      if(expectedIndex===0) {
        const expected=boundary.first_header.exact_fields_and_values;
        need(keys(value)===keys(expected)&&Object.keys(expected).every(k=>value[k]===expected[k]),"Exact diagnostic BEGIN fields and values");
      } else {
        const spec=boundary.second_header;
        need(value.role===spec.exact_role&&value.path===spec.exact_path,"Exact first coordinator role and workspace path");
        if(value.kind==="OWNED_FILE_BEGIN") {
          need(keys(value)==="bytes,chunks,kind,path,role,sha256,status"&&value.status==="EXACT_RAW_BYTES","Exact existing-file metadata fields");
          need(Number.isSafeInteger(value.bytes)&&value.bytes>=0&&value.bytes<=2097152&&/^[0-9a-f]{64}$/.test(value.sha256)&&value.chunks===Math.ceil(value.bytes/3072),"Bounded existing-file metadata identity");
        } else {
          need(["kind","path","role","status"].every(k=>Object.prototype.hasOwnProperty.call(value,k))&&Object.keys(value).every(k=>["kind","path","role","status","bytes","error_class"].includes(k)),"Exact nonexported-file metadata field scope");
          need(spec.not_exported.allowed_statuses.includes(value.status),"Accepted nonexported-file status");
          if("bytes" in value)need(Number.isSafeInteger(value.bytes)&&value.bytes>=0,"Nonnegative safe file-size metadata");
          if("error_class" in value)need(typeof value.error_class==="string"&&/^[A-Za-z_][A-Za-z_0-9]{0,127}$/.test(value.error_class),"Bounded error-class metadata");
        }
      }
    }
    need(observation.headers.length===2,"Exactly two first metadata headers required");
    observation.status="PASS_WHOLE_SAVED_RAW_AND_TWO_METADATA_HEADERS_ONLY";
    observation.actual=boundary.current_candidate;
    observation.workspace=boundary.expected_workspace;
    observation.stopped_after_second_header=true;
  } catch(error) {
    observation.status="FAIL_CLOSED_SAVED_RAW_OR_METADATA_HEADER_BINDING";
    observation.error=String(error.message||error);
  }
  return observation;
}

