function decodeCloudFiles(log,H,inflate,decodeUtf8,decodeBase64,encodeBase64){
 const headers=new Map(),chunks=new Map();let chunk_count=0;
 for(const line of log.split("\n")){
  const i=line.indexOf("P196_CLOUD_FILE "),j=line.indexOf("P196_CLOUD_CHUNK ");
  if(i>=0){const h=JSON.parse(line.slice(i+16));if(headers.has(h.path))throw Error("duplicate header "+h.path);if(!h.path||h.path.startsWith("/")||h.path.split("/").some(x=>x===""||x==="."||x==="..")||h.path.includes("\\"))throw Error("unsafe path");headers.set(h.path,h);chunks.set(h.path,[]);}
  else if(j>=0){const c=JSON.parse(line.slice(j+17));const list=chunks.get(c.path);if(!list||c.index!==list.length)throw Error("chunk sequence "+c.path);list.push(c.data);chunk_count++;}
 }
 const files=[];let total_bytes=0;
 for(const[path,h]of headers){
  const parts=chunks.get(path);if(parts.length!==h.parts)throw Error("missing chunks "+path);
  const packed=decodeBase64(parts.join(""));if(packed.length!==h.zlib_bytes||H.sha256(packed)!==h.zlib_sha256)throw Error("compressed identity "+path);
  const raw=inflate(packed,h.bytes);if(raw.length!==h.bytes||H.sha256(raw)!==h.sha256)throw Error("file identity "+path);
  const lead=H.utf8("blob "+raw.length+"\0"),all=new Uint8Array(lead.length+raw.length);all.set(lead);all.set(raw,lead.length);
  if(H.sha1(all)!==h.git_blob)throw Error("git identity "+path);
  const binary=path.endsWith(".olean")||["traces/P196/MovingCorridorFlux/Core.trace","traces/P196/Agent102AffineScalar/Agent102RunDefs.trace","traces/P196/Agent102AffineScalar/Agent102AffineArithmetic.trace","traces/P196/PaperAffineRuns/Sums.trace","traces/P196/PaperAffineDynamics/Guards.trace"].includes(path)||["COPY_ONLY_CARRIER_IMPORT/archives/donor-rank-1.zip","COPY_ONLY_CARRIER_IMPORT/archives/rank-1.tar.gz","COPY_ONLY_CARRIER_IMPORT/archives/donor-rank-2.zip","COPY_ONLY_CARRIER_IMPORT/archives/rank-2.tar.gz","COPY_ONLY_CARRIER_IMPORT/archives/donor-rank-3.zip","COPY_ONLY_CARRIER_IMPORT/archives/rank-3.tar.gz","COPY_ONLY_RUN_NORMALIZE/donor-run-normalize-original-compile.zip","COPY_ONLY_RUN_NORMALIZE/run-normalize-original-compile.tar.gz"].includes(path);const content=binary?encodeBase64(raw):decodeUtf8(raw);
  files.push({path,pin:{git_blob:h.git_blob,bytes:h.bytes,sha256:h.sha256},encoding:binary?"base64":"utf-8",content,stream:{parts:h.parts,zlib_bytes:h.zlib_bytes,zlib_sha256:h.zlib_sha256}});total_bytes+=h.bytes;
 }
 if(files.length===0)throw Error("no cloud files");
 return{files,counts:{files:files.length,chunks:chunk_count,raw_bytes:total_bytes,binary_files:files.filter(x=>x.encoding==="base64").length}};
}
