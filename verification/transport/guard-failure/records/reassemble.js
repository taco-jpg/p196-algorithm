return function(H, fromBase64, manifestRaw, chunkTextByGitBlob) {
 const need=(v,c)=>{if(!v)throw Error(c);},same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(H.utf8(manifestRaw).length<=65536,"MANIFEST_BOUND");
 const M=JSON.parse(manifestRaw);
 need(M.schema==="p196-python-evidence-archive-manifest-v1"&&typeof M.complete==="boolean","MANIFEST_SCHEMA");
 need(M.source.run_id===52724487810&&M.source.run_attempt===1&&M.source.artifact_id===18229851454&&
  M.source.head==="fdc10eddf14ad41538fb5c06fd9fc6f72df9dfda"&&M.source.archive.bytes===22394040&&
  M.source.archive.sha256==="fcaac98a5e4c1252c8780db54a24b8aa05a51941ca6ce321ae62a45a4b37e346","FIXED_SOURCE");
 need(M.archive_identity?.bytes===22394040&&M.archive_identity.sha256===M.source.archive.sha256,"WHOLE_IDENTITY_DECLARED");
 need(Array.isArray(M.chunks)&&M.chunks.length===43&&Array.isArray(M.publication),"CHUNK_DOMAIN");
 const out=new Uint8Array(22394040);let cursor=0;const custody=[];
 for(let i=0;i<M.chunks.length;i++){
  const row=M.chunks[i],raw=chunkTextByGitBlob[row.text_identity.git_blob];
  need(typeof raw==="string"&&H.utf8(raw).length<=704512&&same(H.pin(raw),row.text_identity),"WHOLE_TEXT_BLOB");
  const C=JSON.parse(raw);
  need(C.schema==="p196-python-evidence-archive-chunk-v1"&&C.artifact_id===18229851454&&C.source_run===52724487810&&
   C.source_attempt===1&&C.source_head===M.source.head&&C.archive.bytes===22394040&&C.archive.sha256===M.source.archive.sha256,"CHUNK_SOURCE");
  need(C.index===i&&C.count===43&&row.index===i&&row.count===43&&C.offset===cursor&&row.offset===cursor&&
   C.encoding==="base64"&&typeof C.content==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(C.content),"CHUNK_COORDINATES_ENCODING");
  const bytes=fromBase64(C.content);
  need(bytes instanceof Uint8Array&&bytes.length===Math.min(524288,out.length-cursor)&&
   same(H.identity(bytes),C.raw_identity)&&same(C.raw_identity,row.raw_identity),"RAW_CHUNK_IDENTITY");
  out.set(bytes,cursor);cursor+=bytes.length;custody.push({index:i,offset:row.offset,raw_identity:C.raw_identity,text_identity:row.text_identity});
 }
 need(cursor===out.length&&same(H.identity(out),M.archive_identity),"COMPLETE_ZIP_IDENTITY");
 if(M.complete)need(M.publication.length===43&&M.publication.every((p,i)=>p.index===i&&p.acknowledged===true&&
  p.returned_git_blob===M.chunks[i].text_identity.git_blob&&same(p.text_identity,M.chunks[i].text_identity)),"COMPLETE_ACKNOWLEDGEMENTS");
 return {archive_identity:H.identity(out),zip_bytes:out,chunks:custody,publication_complete:M.complete,
  all_zip_bytes_recovered:true,source_run_conclusion:"failure",archive_member_validation:null,native_verification_credit:null};
};