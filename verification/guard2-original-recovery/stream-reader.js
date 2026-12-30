return async function(H,I,IO,B,M,state,limit,store){
 const need=(v,c)=>{if(!v)throw Error(c);},same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(M.schema==="p196-python-evidence-archive-manifest-v1"&&M.complete===true,"MANIFEST_SCHEMA");
 need(M.source.run_id===52749030482&&M.source.run_attempt===1&&M.source.artifact_id===18239738118&&M.source.head==="46a236f0c9017a43823fa609f8a2f3db66ff2f41"&&M.source.archive.bytes===31446867&&M.source.archive.sha256==="ff4cad4d814420d501d574bc3d89ff0e8e6bdbed03d5e94ff83997b2292ccd2f","FIXED_SOURCE");
 need(M.chunks.length===60&&M.publication.length===60&&M.archive_identity.bytes===31446867&&M.archive_identity.sha256===M.source.archive.sha256,"MANIFEST_DOMAIN");
 const base64=new Function(B["base64.js"])(),end=Math.min(60,state.next+limit);
 const bodies=await Promise.allSettled(M.chunks.slice(state.next,end).map(x=>IO.read(x.text_identity.git_blob)));
 for(let i=state.next,j=0;i<end;i++,j++){
  if(bodies[j].status!=="fulfilled")throw bodies[j].reason;
  const row=M.chunks[i],read=bodies[j].value,raw=read.body,C=JSON.parse(raw),p=M.publication[i];
  need(H.utf8(raw).length<=704512&&same(read.identity,row.text_identity),"TEXT_IDENTITY");
  need(C.schema==="p196-python-evidence-archive-chunk-v1"&&C.artifact_id===18239738118&&C.source_run===52749030482&&C.source_attempt===1&&C.source_head===M.source.head&&C.archive.bytes===31446867&&C.archive.sha256===M.source.archive.sha256,"CHUNK_SOURCE");
  need(C.index===i&&C.count===60&&row.index===i&&row.count===60&&C.offset===state.hash.processed&&row.offset===state.hash.processed&&C.encoding==="base64"&&typeof C.content==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(C.content),"COORDINATES");
  const b=base64(C.content);need(b.length===Math.min(524288,31446867-state.hash.processed)&&same(H.identity(b),C.raw_identity)&&same(C.raw_identity,row.raw_identity),"RAW_IDENTITY");
  need(p.index===i&&p.acknowledged===true&&p.returned_git_blob===row.text_identity.git_blob&&same(p.text_identity,row.text_identity),"PUBLICATION_ACK");
  I.identityUpdate(state.hash,b);state.chunks.push({index:i,offset:row.offset,raw_identity:row.raw_identity,text_identity:row.text_identity});state.next=i+1;
  store("guard2-chunk:"+i,raw);store("guard2-stream-state",state);
 }
 if(state.next===60){state.archive_identity=I.identityFinish(state.hash);need(same(state.archive_identity,M.archive_identity),"WHOLE_ARCHIVE_IDENTITY");store("guard2-stream-state",state);}
 return{completed_chunks:state.next,total_chunks:60,bytes:state.hash.processed,archive_identity:state.archive_identity||null};
};