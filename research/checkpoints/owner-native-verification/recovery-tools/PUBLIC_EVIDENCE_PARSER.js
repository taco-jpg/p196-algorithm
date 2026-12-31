function parseEvidence(raw,H,B){
 const checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},prefix="P196_PUBLIC_EVIDENCE_V1 ",wire=[];
 for(const line of raw.split("\n")){const at=line.indexOf(prefix);if(at>=0){const s=line.slice(at).replace(/\r$/,"");C("one standalone evidence frame "+wire.length,!s.slice(prefix.length).includes(prefix));wire.push(s+"\n");}}
 C("complete begin and end present",wire.length>=2);
 const frames=wire.map(s=>JSON.parse(s.slice(prefix.length))),beg=frames[0],end=frames.at(-1),manifest=beg.manifest;
 C("one complete nonfailed bundle",beg.event==="BEGIN"&&end.event==="END"&&frames.slice(1,-1).every(f=>f.event==="CHUNK"));
 const asciiCanon=x=>H.canon(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),bundle=H.sha256bytes(H.utf8(asciiCanon(manifest)));
 C("exact complete canonical manifest hash",bundle===beg.bundle_id&&bundle===end.bundle_id&&end.manifest_sha256===bundle&&frames.every(f=>f.bundle_id===bundle));
 C("complete raw transport manifest",manifest.schema==="p196-public-admitted-evidence-v1"&&manifest.file_count===manifest.files.length&&manifest.provider_file_exports===0&&manifest.raw_chunk_bytes===32768&&manifest.maximum_record_bytes===600000&&manifest.maximum_wire_bundle_bytes===16777216);
 C("complete exact wire stream",end.wire_bytes_before_end===H.utf8(wire.slice(0,-1).join("")).length&&end.stream_sha256_before_end===H.sha256bytes(H.utf8(wire.slice(0,-1).join("")))&&H.utf8(wire.join("")).length<=manifest.maximum_wire_bundle_bytes&&wire.every(v=>H.utf8(v).length<=manifest.maximum_record_bytes));
 const chunks=frames.slice(1,-1);C("exact total files and chunks",end.files===manifest.files.length&&end.chunks===chunks.length&&manifest.total_chunks===chunks.length);
 C("unique indexed safe file inventory",new Set(manifest.files.map(f=>f.path)).size===manifest.files.length&&manifest.files.every((f,i)=>f.file_index===i&&typeof f.path==="string"&&!f.path.startsWith("/")&&!f.path.split("/").some(s=>s===".."||s===""||s===".")&&Number.isSafeInteger(f.bytes)&&f.bytes>=0&&f.permissions===420&&f.chunk_count===Math.max(1,Math.ceil(f.bytes/32768))));
 const files=[];let cursor=0,total=0;
 for(const f of manifest.files){const pieces=[];for(let j=0;j<f.chunk_count;j++){const c=chunks[cursor++];C(f.path+" chunk "+j+" exact header",c&&c.file_index===f.file_index&&c.chunk_index===j&&c.chunk_count===f.chunk_count&&c.file_bytes===f.bytes&&c.file_sha256===f.sha256&&c.file_git_blob_sha1===f.git_blob_sha1);const a=B.decode(c.base64);C(f.path+" chunk "+j+" complete payload",a.length===c.raw_bytes&&a.length===Math.min(32768,Math.max(0,f.bytes-j*32768))&&H.sha256bytes(a)===c.raw_sha256);pieces.push(a);}
 const bytes=B.join(pieces),header=H.utf8("blob "+bytes.length+"\0"),git=B.join([header,bytes]);
 C(f.path+" complete file identity",bytes.length===f.bytes&&H.sha256bytes(bytes)===f.sha256&&H.sha1bytes(git)===f.git_blob_sha1);total+=bytes.length;
 if(f.role==="admitted_leaf_object"){files.push({...f,parts:pieces.map((a,index)=>({index,base64:B.encode(a)}))});}else{const content=B.decodeUtf8(bytes);C(f.path+" lossless UTF8",H.fingerprint(content).sha256===f.sha256);files.push({...f,content});}
 }
 C("all bytes and chunks accounted",cursor===chunks.length&&total===manifest.total_raw_bytes);
 const receipt=files.find(f=>f.role==="complete_public_receipt");C("one exact full public receipt",files.filter(f=>f.role==="complete_public_receipt").length===1&&receipt.path==="public/LEAN_VERIFICATION.redacted.json"&&receipt.bytes===manifest.public_receipt.bytes&&receipt.sha256===manifest.public_receipt.sha256&&receipt.git_blob_sha1===manifest.public_receipt.git_blob_sha1);
 C("admitted modules bind exactly exported leaf objects",H.canon(files.filter(f=>f.role==="admitted_leaf_object").map(f=>f.module))===H.canon(manifest.admitted_modules));
 return{schema:"p196-root-complete-public-transport-intake-v1",status:"PASS_COMPLETE_TRANSPORT_ONLY",checks,bundle_id:bundle,manifest,files};
}