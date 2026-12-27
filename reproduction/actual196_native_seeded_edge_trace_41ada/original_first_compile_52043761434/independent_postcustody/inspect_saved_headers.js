function inspectSeededSavedHeaders(i, utf8Bytes) {
  const checks=[],observations=[];
  const ck=(id,ok)=>{checks.push({id,pass:!!ok});return !!ok;};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ck("saved_raw/whole_identity_previously_verified",i.whole_identity.exact===true&&i.whole_identity.whole_identity_checked_before_header_selection===true&&i.whole_identity.header_json_parses===0);
  ck("saved_raw/custody_exact_identity",i.whole_identity.bytes===i.guard.original.bytes&&i.whole_identity.sha256===i.guard.original.sha256&&i.whole_identity.git_blob===i.guard.original.git_blob);
  ck("saved_raw/complete_utf8_before_parse",i.guard.complete_original_utf8_hashed_before_parsing===true&&i.guard.no_filtering_or_prefix_substitution===true&&i.guard.raw_header_json_parses===0);
  ck("saved_raw/size_cap",i.whole_identity.bytes<=i.boundary.original_identity_before_parsing.maximum_original_utf8_bytes);
  let valid=true;for(const point of i.raw){const n=point.codePointAt(0);if(n>=0xD800&&n<=0xDFFF){valid=false;break;}}
  ck("saved_raw/no_unpaired_surrogate",valid);
  ck("custody/actual_tuple",same(i.guard.actual,i.boundary.actual));
  ck("custody/closed_original_once",i.guard.original_requests===1&&i.guard.decoder_invocations===0&&i.guard.archive_requests===0);
  ck("custody/preintake",i.guard.independent_preintake===i.preintake_commit);
  ck("custody/frozen_boundary",i.guard.postcustody_boundary.bytes===i.boundary_pin.bytes&&i.guard.postcustody_boundary.sha256===i.boundary_pin.sha256&&i.guard.postcustody_boundary.git_blob===i.boundary_pin.git_blob);
  ck("custody/no_semantic_inspection",i.guard.semantic_analysis_started===false&&i.guard.postcustody_review_pending===true&&i.guard.decoder_ready===false);
  if(checks.some(x=>!x.pass))return {checks,observations,header_json_parses:0,stopped:"IDENTITY_OR_CUSTODY_MISMATCH"};
  const s=i.boundary.header_selection;
  let start=0,scanBytes=0,parses=0;
  while(start<i.raw.length&&observations.length<2){
    const newline=i.raw.indexOf("\n",start),end=newline<0?i.raw.length:newline;
    const line=i.raw.slice(start,end),lineBytes=utf8Bytes(line).length;
    if(scanBytes+lineBytes>s.maximum_scan_utf8_bytes){ck("headers/scan_byte_cap",false);break;}
    if(line.includes(s.literal_marker)){
      const at=line.indexOf("{"),prefix=line.slice(0,at),body=line.slice(at).trim();
      if(!ck("headers/"+observations.length+"/bounded_json",at>=0&&utf8Bytes(body).length<=s.maximum_header_utf8_bytes))break;
      if(!ck("headers/"+observations.length+"/timestamp_prefix",at===0||new RegExp(s.allowed_prefix_regex).test(prefix)))break;
      if(!ck("headers/"+observations.length+"/permitted_metadata_kind",observations.length===0?body.includes('"kind":"OWNED_DIAGNOSTIC_BEGIN"'):(body.includes('"kind":"OWNED_FILE_BEGIN"')||body.includes('"kind":"OWNED_FILE_NOT_EXPORTED"'))))break;
      let value;parses++;try{value=JSON.parse(body);}catch(error){ck("headers/"+observations.length+"/JSON_valid",false);break;}
      observations.push({utf16_offset:start+at,utf8_offset:scanBytes+utf8Bytes(prefix).length,header_utf8_bytes:utf8Bytes(body).length,value});
      if(!ck("headers/"+(observations.length-1)+"/plain_object",value&&typeof value==="object"&&!Array.isArray(value)))break;
    }
    scanBytes+=lineBytes+(newline<0?0:1);start=newline<0?i.raw.length:newline+1;
  }
  ck("headers/exactly_two",observations.length===2&&parses===2);
  if(observations.length===2){
    const first=observations[0].value,second=observations[1].value;
    for(const [k,v] of Object.entries(s.first_required))if(k!=="zero_counters")ck("BEGIN/"+k,first[k]===v);
    for(const k of s.first_required.zero_counters)ck("BEGIN/readonly_counter/"+k,first[k]===0);
    ck("coordinator/allowed_kind",s.second_required.allowed_kind.includes(second.kind));
    ck("coordinator/role",second.role===s.second_required.role);
    ck("coordinator/path",second.path===s.second_required.path);
    if(second.kind==="OWNED_FILE_BEGIN"){
      ck("coordinator/present_status",second.status===s.second_required.present_status);
      ck("coordinator/present_exact_keys",same(Object.keys(second).sort(),s.second_required.present_exact_keys.slice().sort()));
      ck("coordinator/present_bytes",Number.isSafeInteger(second.bytes)&&second.bytes>=0&&second.bytes<=s.second_required.maximum_file_bytes);
      ck("coordinator/present_sha",typeof second.sha256==="string"&&/^[0-9a-f]{64}$/.test(second.sha256));
      ck("coordinator/present_chunk_count",second.chunks===Math.ceil(second.bytes/s.second_required.chunk_bytes));
    }else if(second.kind==="OWNED_FILE_NOT_EXPORTED"){
      ck("coordinator/absent_status",s.second_required.absent_statuses.includes(second.status));
      ck("coordinator/absent_keys",Object.keys(second).every(k=>s.second_required.absent_allowed_keys.includes(k)));
      ck("coordinator/absent_bytes",!("bytes" in second)||(Number.isSafeInteger(second.bytes)&&second.bytes>=0));
      ck("coordinator/absent_error_class",!("error_class" in second)||(typeof second.error_class==="string"&&/^[A-Za-z_][A-Za-z_0-9]{0,127}$/.test(second.error_class)));
    }
  }
  return {schema:"p196-native-seeded-edge-trace-saved-original-two-header-observation-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,observations,header_json_parses:parses,scan_utf8_bytes:scanBytes,original_provider_requests:0,decoder_invocations:0,base64_payload_decodes:0,file_payload_parses:0,terminal_frame_parses:0,compiler_receipt_inspections:0,proof_calls:0,old_comparison_replays:0,stopped_after_second_metadata_header:true};
}
return inspectSeededSavedHeaders;
