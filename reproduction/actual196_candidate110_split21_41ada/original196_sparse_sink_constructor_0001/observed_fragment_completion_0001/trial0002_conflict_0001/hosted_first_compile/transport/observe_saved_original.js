function observeOriginal196ConflictSavedOriginalTwoHeaders(raw, request, wholeIdentity, utf8Bytes) {
 const observations=[],checks=[];
 const sameTyped=(a,b)=>{
   if(typeof a!==typeof b)return false;
   if(a===null||b===null)return a===b;
   if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>sameTyped(v,b[i]));
   if(typeof a==='object'){const ak=Object.keys(a),bk=Object.keys(b);return ak.length===bk.length&&bk.every(k=>Object.prototype.hasOwnProperty.call(a,k)&&sameTyped(a[k],b[k]));}
   if(typeof a==='number')return Number.isFinite(a)&&Number.isFinite(b)&&a===b;
   return a===b;
 };
 const eq=(id,observed,expected)=>{const pass=sameTyped(observed,expected);checks.push({id,pass,observed,expected});return pass;};
 const result=(error=null)=>({schema:'p196.original196_trial0002_eight_cell_conflict0001.two_header_observation.v1',status:error?'FAILED_BOUNDED_HEADER_OBSERVATION':'PASS_TWO_METADATA_HEADERS_ONLY',observations,checks,error,header_JSON_parses:observations.length,payload_chunks_parsed:0,remaining_headers_parsed:0,terminal_records_parsed:0,original_requests_by_reviewer:0,decoder_calls:0});
 if(!eq('whole_identity_prior_status',wholeIdentity.status,'EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_HEADER_PARSE'))return result('Whole identity gate unavailable');
 for(const k of ['bytes','sha256','git_blob'])if(!eq('whole_identity/'+k,wholeIdentity[k],request.raw[k]))return result('Whole identity mismatch');
 let at=0;
 while(at<raw.length && observations.length<2) {
   const end=raw.indexOf('\n',at),stop=end<0?raw.length:end;
   let line=raw.slice(at,stop);const offset=at;at=end<0?raw.length:end+1;
   if(line.endsWith('\r'))line=line.slice(0,-1);
   const m=/^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z) (\{.*\})$/.exec(line);
   if(!m||!m[2].includes(request.scope.kind_token))continue;
   const bytes=utf8Bytes(m[2]).length;
   if(bytes>8192)return result('Candidate metadata header exceeds frozen 8192-byte bound');
   let header;try{header=JSON.parse(m[2]);}catch(e){return result('Invalid bounded metadata JSON: '+String(e));}
   observations.push({ordinal:observations.length+1,utf16_offset:offset,timestamp:m[1],json_utf8_bytes:bytes,raw_json:m[2],header});
   if(observations.length===1) {
     if(!eq('first/kind',header.kind,request.scope.first_kind))return result('First metadata record is not frozen BEGIN');
     for(const[k,v]of Object.entries(request.scope.first_required_fields))if(!eq('first/'+k,header[k],v))return result('BEGIN field mismatch: '+k);
   } else {
     if(!eq('second/allowed_kind',request.scope.second_kinds.includes(header.kind),true))return result('Second kind not allowed');
     if(!eq('second/role',header.role,request.scope.second_role))return result('Second role mismatch');
     if(!eq('second/path',header.path,request.scope.second_path))return result('Second path mismatch');
   }
 }
 if(!eq('selected_header_count',observations.length,2))return result('Fewer than two bounded metadata headers');
 return result();
}