function parseEvidence(raw,H,B){
 const marker="P196_PUBLIC_EVIDENCE_V1 ",lines=raw.split("\n").filter(x=>x.includes(marker)).map(x=>x.slice(x.indexOf(marker)).replace(/\r$/,"")),frames=lines.map(x=>JSON.parse(x.slice(marker.length))),checks=[];
 function ok(id,p){checks.push({id,pass:!!p});if(!p)throw Error(id);}
 ok("single_begin_end",frames[0]?.event==="BEGIN"&&frames.at(-1)?.event==="END"&&frames.filter(x=>x.event==="BEGIN").length===1&&frames.filter(x=>x.event==="END").length===1);
 const m=frames[0].manifest,end=frames.at(-1),id=H.sha256bytes(H.utf8(JSON.stringify(m))),chunks=frames.slice(1,-1);
 ok("manifest_identity",frames.every(x=>x.bundle_id===id)&&end.manifest_sha256===id);
 const wire=lines.slice(0,-1).map(x=>x+"\n").join("");
 ok("whole_wire_identity",H.utf8(wire).length===end.wire_bytes_before_end&&H.sha256bytes(H.utf8(wire))===end.stream_sha256_before_end);
 ok("exact_counts",chunks.length===m.total_chunks&&chunks.length===end.chunks&&m.files.length===m.file_count&&end.files===m.file_count&&chunks.every(x=>x.event==="CHUNK"));
 ok("bounded_wire",end.wire_bytes_before_end<=m.maximum_wire_bundle_bytes&&m.provider_file_exports===0);
 const files=[];let consumed=0,total=0;
 for(const f of m.files){const selected=chunks.slice(consumed,consumed+f.chunk_count);consumed+=f.chunk_count;const bytes=new Uint8Array(f.bytes);let offset=0;
  for(let i=0;i<selected.length;i++){const c=selected[i];ok("frame_"+f.file_index+"_"+i,c.file_index===f.file_index&&c.chunk_index===i&&c.chunk_count===f.chunk_count&&c.file_bytes===f.bytes&&c.file_sha256===f.sha256&&c.file_git_blob_sha1===f.git_blob_sha1);const b=B.decode(c.base64);ok("chunk_"+f.file_index+"_"+i,b.length===c.raw_bytes&&H.sha256bytes(b)===c.raw_sha256&&b.length<=m.raw_chunk_bytes);bytes.set(b,offset);offset+=b.length;}
  ok("whole_file_"+f.file_index,offset===f.bytes&&H.sha256bytes(bytes)===f.sha256&&H.sha1bytes([...H.utf8("blob "+f.bytes+"\0"),...bytes])===f.git_blob_sha1);total+=f.bytes;
  if(f.role==="admitted_leaf_object"){const encoded=B.encode(bytes),parts=[];for(let j=0;j<encoded.length;j+=262144)parts.push({index:parts.length,base64:encoded.slice(j,j+262144)});files.push({...f,parts});}else files.push({...f,content:B.utf8(bytes)});
 }
 ok("complete_file_and_byte_partition",consumed===chunks.length&&total===m.total_raw_bytes);
 return{status:"PASS_COMPLETE_TRANSPORT_ONLY",manifest:m,manifest_sha256:id,files,checks};
}
