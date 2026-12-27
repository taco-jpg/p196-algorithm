/* Source-input assembly only; no actual reader or decoder call. */
function loadLastOneNativeIndependentSourceInput(manifest,parts,U) {
  const require=(v,m)=>{if(!v)throw Error(m);};
  require(manifest.schema==="p196-strip-last1-native-independent-source-input-manifest-v1","Wrong source manifest");
  require(Array.isArray(parts)&&parts.length===6&&manifest.parts.length===6,"All six complete source parts required");
  let offset=0,body="";
  for(let i=0;i<6;i++){
    const row=manifest.parts[i],part=parts[i];
    require(row.index===i&&row.offset_bytes===offset&&typeof part==="string","Source part order/offset");
    const bytes=U.utf8Encode(part,1000000);
    U.assertIdentity(U.rawIdentity(bytes),row.record,"Complete source part");
    offset+=bytes.length;require(offset<=6000000,"Source assembly finite bound");body+=part;
  }
  require(offset===manifest.assembled_input.bytes,"Complete source assembly byte count");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,6000000)),manifest.assembled_input,"Exact complete source input");
  const value=JSON.parse(body);
  require(value.schema==="p196-strip-last1-native-actual-controls-independent-source-input-v1","Wrong source input");
  return value;
}
