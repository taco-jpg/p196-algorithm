function loadIndependentFoundationFull93SourceInput(manifest,bodies,U) {
  if(!manifest||manifest.schema!=="p196-foundation-full93-independent-source-input-manifest-v1")throw Error("Wrong independent source manifest");
  const roles=["original_input","original_index","successor_input"];
  if(!Array.isArray(manifest.sources)||manifest.sources.length!==3)throw Error("Three complete source records required");
  const result={schema:"p196-foundation-full93-independent-source-input-v1"};
  for(let i=0;i<roles.length;i++){
    const row=manifest.sources[i],role=roles[i];
    if(row.role!==role||typeof bodies[role]!=="string")throw Error("Missing exact source body "+role);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(bodies[role],33554432)),row.record,role);
    result[role]={record:row.record,body:bodies[role]};
  }
  const raw=JSON.stringify(result,null,2)+"\n";
  U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),manifest.logical_input,"Complete independent source assembly");
  return result;
}
