function assembleCriticalAncestry3ActualOuterSourceInput(manifest,parts,U){
 const need=(v,m)=>{if(!v)throw Error("Ancestry outer source loader: "+m);};
 need(manifest.schema==="p196-critical-ancestry3-actual-outer-source-manifest-v1"&&manifest.part_count===13&&manifest.parts.length===13&&parts.length===13,"exact thirteen parts");
 need(manifest.whole.bytes>0&&manifest.whole.bytes<=33554432,"whole input bound");
 const raw=new Uint8Array(manifest.whole.bytes);let offset=0;
 for(let i=0;i<parts.length;i++){
  const row=manifest.parts[i],body=typeof parts[i]==="string"?parts[i]:parts[i].body;
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,1048576)),row.record,"whole part envelope");
  const p=JSON.parse(body);
  need(p.schema==="p196-critical-ancestry3-actual-outer-source-part-v1"&&p.part===i+1&&row.part===i+1&&p.parts===13&&p.offset===offset&&row.offset===offset,"contiguous exact part order");
  const bytes=U.decodeCanonicalBase64(p.base64);
  U.assertIdentity(U.rawIdentity(bytes),p.record,"part raw bytes");U.assertIdentity(p.record,row.raw_record,"manifest part pin");
  need(bytes.length>0&&bytes.length<=manifest.raw_chunk_bytes&&offset+bytes.length<=raw.length,"bounded part extent");
  raw.set(bytes,offset);offset+=bytes.length;
 }
 need(offset===raw.length,"complete whole source input");
 const record=U.rawIdentity(raw);U.assertIdentity(record,manifest.whole,"complete assembled source input");
 const body=U.utf8Decode(raw);need(U.equalBytes(U.utf8Encode(body,33554432),raw),"lossless source input UTF8");
 return {record,body,value:JSON.parse(body)};
}
