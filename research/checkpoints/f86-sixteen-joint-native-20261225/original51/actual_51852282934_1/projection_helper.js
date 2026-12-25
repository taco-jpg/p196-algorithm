return function projectOriginalEvidence(logText, hash, crc32) {
  const marker="P196_EVIDENCE_JSON ", frames=[], need=(ok,msg)=>{if(!ok)throw new Error(msg);};
  for(const line of logText.split("\n")){const p=line.indexOf(marker);if(p<0)continue;const s=line.slice(p+marker.length).trim();if(s.startsWith("{"))frames.push(JSON.parse(s));}
  const last=frames.filter(x=>x.kind==="complete");need(last.length===1,"one sealed projection");const complete=last[0];
  need(complete.scope==="POST_PRESERVATION_BYTE_PROJECTION"&&complete.transport_complete===true,"complete projection");
  need(complete.native_proof_processes===0&&complete.extractor_network_requests===0&&complete.hosted_same_artifact_downloads===0,"no extractor replay/acquisition");
  const paths=complete.files.map(x=>x.path),known=new Set(paths),missing=complete.missing_files.map(x=>x.path),union=[...paths,...missing].sort();
  need(known.size===paths.length&&new Set(union).size===union.length,"unique present/missing paths");
  need(JSON.stringify(union)===JSON.stringify([...complete.expected_paths].sort()),"exact expected coverage");
  const metas=frames.filter(x=>x.kind==="file"),chunks=frames.filter(x=>x.kind==="chunk");
  need(metas.length===paths.length&&metas.every(x=>known.has(x.path))&&chunks.every(x=>known.has(x.path)),"known frames only");
  need(frames.every(x=>["file","chunk","complete"].includes(x.kind)),"known frame kinds");
  const out={complete,frames,bindings:[],textMembers:{},binaryMembers:{},checks:[]};
  for(const final of complete.files){
    const ms=metas.filter(x=>x.path===final.path);need(ms.length===1,"one file metadata");const {kind,...m}=ms[0];
    need(JSON.stringify(m)===JSON.stringify(final),"exact final metadata");const expectedModes={"r64-third-growth-zero-actual-native/evidence/finite_original_compile.log":292,"r64-third-growth-zero-actual-native/evidence/finite_original_compile_receipt.json":292,"r64-third-growth-zero-actual-native/evidence/imports/intake.json":384,"r64-third-growth-zero-actual-native/objects/ThirdGrowthZeroSupport.olean":292};need(final.original_zip_mode===(expectedModes[final.path]??420),"exact original member mode");
    const parts=chunks.filter(x=>x.path===final.path).sort((a,b)=>a.index-b.index);need(parts.length===final.chunks,"chunk count");
    const bytes=new Uint8Array(final.bytes);let offset=0;
    for(let i=0;i<parts.length;i++){const p=parts[i],v=hash.base64Bytes(p.base64);need(p.index===i&&p.offset===offset&&p.bytes===v.length&&p.sha256===hash.sha256Bytes(v),"chunk identity");need(offset+v.length<=bytes.length,"chunk bounds");bytes.set(v,offset);offset+=v.length;}
    need(offset===final.bytes&&hash.sha256Bytes(bytes)===final.sha256,"whole byte identity");
    need(crc32(bytes)===final.crc32,"original CRC32");
    const b={...final,git_blob:hash.gitBlobBytes(bytes)};let text=null;
    if(!final.path.endsWith(".olean")){try{text=decodeURIComponent(Array.from(bytes,x=>"%"+x.toString(16).padStart(2,"0")).join(""));}catch(_){text=null;}}
    if(text===null){out.binaryMembers[final.path]=hash.encodeBase64(bytes);b.encoding="base64";}
    else{need(hash.sha256(text)===final.sha256&&hash.utf8Bytes(text).length===final.bytes,"UTF8 roundtrip");out.textMembers[final.path]=text;b.encoding="utf-8";}
    out.bindings.push(b);out.checks.push({path:final.path,chunk_count:parts.length,whole_hash:true,crc32:true,original_mode:true,encoding:b.encoding});
  }
  return out;
};