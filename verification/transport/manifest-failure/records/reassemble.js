return function(H, fromBase64, manifestRaw, chunkTextByGitBlob) {
 const need=(v,c)=>{if(!v)throw Error(c);},same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(H.utf8(manifestRaw).length<=24576,"MANIFEST_BOUND");
 const M=JSON.parse(manifestRaw);
 need(M.schema==="p196-python-evidence-archive-manifest-v1"&&typeof M.complete==="boolean","MANIFEST_SCHEMA");
 need(M.source.run_id===52718196624&&M.source.run_attempt===1&&M.source.artifact_id===18227352186&&
  M.source.head==="38ee5890f17d6760015f149916e89d5fbe0677e3"&&M.source.archive.bytes===912735&&
  M.source.archive.sha256==="98461840b0c339d1c74f7086de653d4d5bd5b307f42f9706a84f708be20e3d4c","FIXED_SOURCE");
 need(M.archive_identity?.bytes===912735&&M.archive_identity.sha256===M.source.archive.sha256,"WHOLE_IDENTITY_DECLARED");
 need(Array.isArray(M.chunks)&&M.chunks.length===2&&Array.isArray(M.publication),"CHUNK_DOMAIN");
 const out=new Uint8Array(912735);let cursor=0;const custody=[];
 for(let i=0;i<M.chunks.length;i++){
  const row=M.chunks[i],raw=chunkTextByGitBlob[row.text_identity.git_blob];
  need(typeof raw==="string"&&H.utf8(raw).length<=704512&&same(H.pin(raw),row.text_identity),"WHOLE_TEXT_BLOB");
  const C=JSON.parse(raw);
  need(C.schema==="p196-python-evidence-archive-chunk-v1"&&C.artifact_id===18227352186&&C.source_run===52718196624&&
   C.source_attempt===1&&C.source_head===M.source.head&&C.archive.bytes===912735&&C.archive.sha256===M.source.archive.sha256,"CHUNK_SOURCE");
  need(C.index===i&&C.count===2&&row.index===i&&row.count===2&&C.offset===cursor&&row.offset===cursor&&
   C.encoding==="base64"&&typeof C.content==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(C.content),"CHUNK_COORDINATES_ENCODING");
  const bytes=fromBase64(C.content);
  need(bytes instanceof Uint8Array&&bytes.length===Math.min(524288,out.length-cursor)&&
   same(H.identity(bytes),C.raw_identity)&&same(C.raw_identity,row.raw_identity),"RAW_CHUNK_IDENTITY");
  out.set(bytes,cursor);cursor+=bytes.length;custody.push({index:i,offset:row.offset,raw_identity:C.raw_identity,text_identity:row.text_identity});
 }
 need(cursor===out.length&&same(H.identity(out),M.archive_identity),"COMPLETE_ZIP_IDENTITY");
 if(M.complete)need(M.publication.length===2&&M.publication.every((p,i)=>p.index===i&&p.acknowledged===true&&
  p.returned_git_blob===M.chunks[i].text_identity.git_blob&&same(p.text_identity,M.chunks[i].text_identity)),"COMPLETE_ACKNOWLEDGEMENTS");
 return {archive_identity:H.identity(out),zip_bytes:out,chunks:custody,publication_complete:M.complete,
  all_zip_bytes_recovered:true,source_run_conclusion:"failure",archive_member_validation:null,native_verification_credit:null};
};