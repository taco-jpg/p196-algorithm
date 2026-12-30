function assembleFull165SmallOpaqueSourceInput(manifest,parts,U) {
  "use strict";
  const need=(v,m)=>{if(!v)throw new Error(m);};
  const equal=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  need(manifest.schema==="p196-full165-small-opaque-source-input-manifest-v1","manifest schema");
  need(Number.isSafeInteger(manifest.total_parts)&&manifest.total_parts>0&&manifest.total_parts<=16&&manifest.parts.length===manifest.total_parts&&parts.length===manifest.total_parts,"bounded complete part count");
  need(manifest.raw_part_limit===196608&&manifest.standalone_input_blob_published===false,"bounded assembly policy");
  const out=new Uint8Array(manifest.assembled_input_record.bytes);let offset=0;
  for(let i=0;i<parts.length;i++){
    const body=parts[i],row=manifest.parts[i];
    need(typeof body==="string","whole JSON part required");
    need(equal(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)),row.record),"whole part identity");
    const p=JSON.parse(body);
    need(p.schema==="p196-full165-small-opaque-source-input-part-v1"&&p.index===i&&p.total===parts.length&&p.offset===offset&&row.index===i&&row.offset===offset,"part order and offset");
    const bytes=U.decodeCanonicalBase64(p.canonical_base64);
    need(U.encodeCanonicalBase64(bytes)===p.canonical_base64,"canonical encoding");
    need(bytes.length===p.byte_count&&bytes.length===row.byte_count&&bytes.length<=196608&&offset+bytes.length<=out.length,"part size");
    need(equal(U.rawIdentity(bytes),p.raw_identity)&&equal(p.raw_identity,row.raw_identity),"raw part identity");
    out.set(bytes,offset);offset+=bytes.length;
  }
  need(offset===out.length&&equal(U.rawIdentity(out),manifest.assembled_input_record),"complete input identity");
  const body=U.utf8Decode(out,U.LIMITS.logical_record_bytes);
  need(U.equalBytes(U.utf8Encode(body,U.LIMITS.logical_record_bytes),out),"complete UTF-8 round trip");
  return {value:JSON.parse(body),body,record:manifest.assembled_input_record,part_count:parts.length,standalone_input_blob_published:false};
}
