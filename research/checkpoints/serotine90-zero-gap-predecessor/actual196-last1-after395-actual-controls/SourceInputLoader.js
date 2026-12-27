function loadActual196LastOneActualControlsSourceInput(manifest,parts,U){
  const require=(v,m)=>{if(!v)throw Error(m);};
  const expected={"bytes":5492219,"computed_git_blob":"2a4e6a5696f7bdc4feefda9db40a9ce5406b8460","sha256":"b701e8d070143b8f9d06eb71ee67e3a67cf7f2d0f9aa89f3310a88e2796b5a32"};
  require(manifest&&manifest.schema==="p196-actual196-last1-native-controls-source-parts-v1","Wrong source parts manifest");
  require(manifest.storage==="SEVEN_AUTHENTICATED_PARTS_WHOLE_ASSEMBLY_ONLY"&&manifest.part_count===7&&Array.isArray(manifest.parts)&&manifest.parts.length===7,"Exact seven-part source package");
  U.assertIdentity(manifest.assembled_input,expected,"Exact assembled source input");
  require(Array.isArray(parts)&&parts.length===7,"All seven complete source parts required");
  let body="",offset=0;
  for(let i=0;i<7;i++){
    const row=manifest.parts[i],part=parts[i];
    require(row.index===i&&part.index===row.index&&row.offset_bytes===offset&&part.offset_bytes===offset,"Exact source part order and byte offset");
    require(typeof part.body==="string","Complete source part body required");
    const bytes=U.utf8Encode(part.body,U.LIMITS.logical_record_bytes),actual=U.rawIdentity(bytes);
    require(bytes.length>0&&bytes.length<=1048576,"Bounded complete source part");
    U.assertIdentity(actual,row.record,"Manifest source part "+(i+1));
    U.assertIdentity(actual,part.record,"Supplied source part "+(i+1));
    body+=part.body;offset+=bytes.length;
  }
  require(offset===expected.bytes,"Exact assembled source byte count");
  const actual=U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
  U.assertIdentity(actual,expected,"Complete assembled source bytes");
  const value=JSON.parse(body);
  require(value.schema==="p196-actual196-last1-native-controls-complete-source-input-v1"&&value.status==="COMPLETE_SOURCE_ONLY_CURRENT_EXECUTION_AND_RAW_DATA_UNBOUND","Exact source-only input");
  return {value,record:actual,storage:manifest.storage};
}
