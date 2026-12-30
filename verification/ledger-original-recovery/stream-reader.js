return async function(H,I,IO,base64,M,state,limit,store){
 const need=(v,c)=>{if(!v)throw Error(c);},same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(M.schema==="p196-ledger-recovery-manifest-v1"&&M.complete===true&&M.inventory_complete===true,"MANIFEST_COMPLETE");
 need(M.source.run_id===52754408734&&M.source.run_attempt===1&&M.source.job_id===163279178518&&M.source.artifact_id===18242287527&&M.source.head==="2bbde6c7fb6a7f0d8eae877556a63c8003d5a1a1"&&M.source.archive.bytes===238639136&&M.source.archive.sha256==="37d4a749f295cd3c60d3675e52056629c49e665ae9b630c95e58c7a09f26e3aa","FIXED_ORIGINAL");
 need(M.transfer_context.run_id===52762913917&&M.transfer_context.attempt===1&&M.transfer_context.head==="ce125c60bd3deafa448391224b87d999ef5879d4","FIXED_RECOVERY");
 need(M.chunks.length===81&&new Set(M.chunks.map(x=>x.kind+"/"+x.index)).size===81,"EXACT_CHUNK_DOMAIN");
 const groups={"ledger-after":{count:20,gzip:M.ledger_gzip,original:M.ledger_identity},"original-zip":{count:61,gzip:M.archive_gzip,original:M.archive_identity}};
 for(const [k,g] of Object.entries(groups)){need(g.gzip.compression==="gzip"&&g.gzip.complete_roundtrip_verified===true&&same(g.gzip.original_identity,g.original)&&M.chunks.filter(x=>x.kind===k).length===g.count,"GROUP_SPEC");}
 const end=Math.min(81,state.next+limit);
 const reads=await Promise.allSettled(M.chunks.slice(state.next,end).map(x=>IO.read(x.text_identity.git_blob)));
 for(let i=state.next,j=0;i<end;i++,j++){
  if(reads[j].status!=="fulfilled")throw reads[j].reason;
  const row=M.chunks[i],read=reads[j].value,raw=read.body,C=JSON.parse(raw),g=groups[row.kind],s=state.groups[row.kind];
  need(g&&s&&H.utf8(raw).length<=704512&&same(read.identity,row.text_identity),"TEXT_IDENTITY");
  need(C.schema==="p196-ledger-recovery-gzip-chunk-v1"&&C.artifact_id===18242287527&&C.source_run===52754408734&&C.source_attempt===1&&C.source_head===M.source.head&&C.archive.bytes===238639136&&C.archive.sha256===M.source.archive.sha256,"CHUNK_SOURCE");
  need(C.kind===row.kind&&C.compression==="gzip"&&same(C.compressed_identity,g.gzip.compressed_identity)&&same(C.original_identity,g.original),"COMPRESSION_BINDING");
  need(C.index===s.next&&row.index===s.next&&C.count===g.count&&row.count===g.count&&C.offset===s.hash.processed&&row.offset===s.hash.processed&&C.encoding==="base64"&&typeof C.content==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(C.content),"COORDINATES");
  const b=base64(C.content);
  need(b.length===Math.min(524288,g.gzip.compressed_identity.bytes-s.hash.processed)&&same(H.identity(b),C.raw_identity)&&same(C.raw_identity,row.raw_identity),"RAW_IDENTITY");
  const roles=M.publication.filter(x=>x.role===row.kind+"/chunk-"+String(row.index).padStart(4,"0"));
  need(roles.length===1&&roles[0].acknowledged===true&&roles[0].outcome==="IMMUTABLE_BLOB_ACKNOWLEDGED"&&roles[0].returned_git_blob===row.text_identity.git_blob&&same(roles[0].identity,row.text_identity),"PUBLICATION_ACK");
  I.identityUpdate(s.hash,b);s.next++;state.chunks.push(row);state.next=i+1;
  if(s.next===g.count){s.complete_identity=I.identityFinish(s.hash);need(same(s.complete_identity,g.gzip.compressed_identity),"WHOLE_GZIP_IDENTITY");}
  store("ledger-recovery-chunk:"+row.kind+":"+row.index,raw);store("ledger-recovery-stream-state",state);
 }
 if(state.next===81){need(Object.entries(groups).every(([k,g])=>state.groups[k].next===g.count&&same(state.groups[k].complete_identity,g.gzip.compressed_identity)),"COMPLETE_GROUPS");state.complete=true;store("ledger-recovery-stream-state",state);}
 return {completed_chunks:state.next,total_chunks:81,complete:state.complete||false,groups:Object.fromEntries(Object.entries(state.groups).map(([k,s])=>[k,{chunks:s.next,bytes:s.hash.processed,complete_identity:s.complete_identity||null}]))};
};