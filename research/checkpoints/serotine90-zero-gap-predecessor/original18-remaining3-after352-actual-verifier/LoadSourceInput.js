/* Pure source-input recovery; no tool, actual-verifier or native invocation. */
function loadRemainingThreeActualSourceInput(manifest,parts,U) {
 const require=(v,m)=>{if(!v)throw Error(m);};
 require(manifest.schema==="p196-bounded-complete-source-input-parts-v1"&&manifest.encoding==="UTF-8","Wrong complete-input manifest");
 require(Array.isArray(parts)&&parts.length===manifest.parts.length&&parts.length===5,"Exact five complete parts required");
 const bodies=[];let offset=0;
 for(let i=0;i<parts.length;i++){
  const row=manifest.parts[i],body=parts[i];
  require(row.index===i+1&&row.offset===offset&&typeof body==="string","Part order/offset/type");
  const bytes=U.utf8Encode(body,U.LIMITS.logical_record_bytes);
  require(bytes.length>0&&bytes.length<=manifest.part_byte_cap,"Part byte cap");
  U.assertIdentity(U.rawIdentity(bytes),row.record,"Complete input part "+row.index);
  require(U.utf8Decode(bytes)===body,"Exact UTF-8 round trip");
  bodies.push(body);offset+=bytes.length;
 }
 require(offset===manifest.assembled_record.bytes&&offset<=U.LIMITS.logical_record_bytes,"Complete input byte count");
 const body=bodies.join("");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)),manifest.assembled_record,"Assembled complete source input");
 return JSON.parse(body);
}
