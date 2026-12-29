function decodePublicEvidence(log){
 const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint,utf8,sha256bytes,sha1bytes};})()");
 const b64decode=eval("("+load("root797_base64_decode_linear_code")+")"),b64encode=eval("("+load("root199_base64_encode_code")+")");
 const parse=eval("("+load("root199_lossless_json_code")+")"),prefix="P196_PUBLIC_EVIDENCE_V1 ",MAX=16777216;
 const need=(v,s)=>{if(!v)throw Error("Public transport: "+s);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const json=x=>JSON.stringify(canonical(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const lines=log.split(/\r?\n/).map(line=>{const i=line.indexOf(prefix);return i<0?null:line.slice(i);}).filter(x=>x!==null);
 need(lines.length>=2,"missing records");
 const records=lines.map((line,i)=>{need(line.length+1<=600000,"record budget");const r=parse(line.slice(prefix.length));need(prefix+json(r)===line,"canonical wire record "+i);return r;});
 need(records[0].event==="BEGIN"&&records.at(-1).event==="END"&&records.slice(1,-1).every(r=>r.event==="CHUNK"),"event order");
 const first=records[0],end=records.at(-1),m=first.manifest,bundle=first.bundle_id;
 need(m.schema==="p196-public-admitted-evidence-v1"&&m.provider_file_exports===0,"schema");
 need(/^[0-9a-f]{64}$/.test(bundle)&&H.sha256bytes(H.utf8(json(m)))===bundle,"manifest identity");
 need(records.every(r=>r.bundle_id===bundle)&&end.manifest_sha256===bundle,"bundle identity");
 const wire=lines.slice(0,-1).join("\n")+"\n";
 need(H.utf8(wire).length===end.wire_bytes_before_end&&H.sha256bytes(H.utf8(wire))===end.stream_sha256_before_end,"whole original stream");
 need(H.utf8(wire+lines.at(-1)+"\n").length<=MAX&&m.maximum_wire_bundle_bytes===MAX&&m.maximum_record_bytes===600000&&m.raw_chunk_bytes===32768,"stream limits");
 need(Array.isArray(m.files)&&m.file_count===m.files.length&&end.files===m.file_count&&end.chunks===m.total_chunks&&records.length===m.total_chunks+2,"inventory totals");
 const seen=new Set(),files=[];let offset=1,total=0;
 for(let fi=0;fi<m.files.length;fi++){
  const row=m.files[fi];need(row.file_index===fi&&typeof row.path==="string"&&!row.path.startsWith("/")&&!row.path.split("/").some(x=>x===".."||x==="."||x==="")&&!seen.has(row.path),"unique relative path");seen.add(row.path);
  need(Number.isSafeInteger(row.bytes)&&row.bytes>=0&&row.bytes<=MAX&&row.chunk_count===Math.max(1,Math.ceil(row.bytes/32768)),"file size");
  need(row.permissions===420&&["complete_public_receipt","compile_log","default_replay_log","full_literal_audit_log","admitted_leaf_object"].includes(row.role),"file role");
  const raw=new Uint8Array(row.bytes);let pos=0;
  for(let ci=0;ci<row.chunk_count;ci++){
   const r=records[offset++];need(r.event==="CHUNK"&&r.file_index===fi&&r.chunk_index===ci&&r.chunk_count===row.chunk_count&&r.file_bytes===row.bytes&&r.file_sha256===row.sha256&&r.file_git_blob_sha1===row.git_blob_sha1,"ordered chunk identity");
   const part=b64decode(r.base64),expected=Math.min(32768,row.bytes-pos);
   need(part.length===expected&&part.length===r.raw_bytes&&H.sha256bytes(part)===r.raw_sha256,"complete chunk bytes");raw.set(part,pos);pos+=part.length;
  }
  const hdr=H.utf8("blob "+raw.length+"\0"),git=new Uint8Array(hdr.length+raw.length);git.set(hdr);git.set(raw,hdr.length);
  need(pos===row.bytes&&H.sha256bytes(raw)===row.sha256&&H.sha1bytes(git)===row.git_blob_sha1,"complete file identity");
  const identity={bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,permissions:row.permissions},file={path:row.path,role:row.role,module:row.module,identity};
  if(row.role==="admitted_leaf_object"){const encoded=b64encode(raw),parts=[];for(let i=0;i<encoded.length;i+=524288){const body=encoded.slice(i,i+524288);parts.push({order:parts.length+1,body,...H.fingerprint(body)});}file.parts=parts;need(b64decode(parts.map(p=>p.body).join("")).length===row.bytes,"object base64 roundtrip");}
  else{const pieces=[];for(let i=0;i<raw.length;i+=32768)pieces.push(Array.from(raw.slice(i,i+32768),b=>"%"+b.toString(16).padStart(2,"0")).join(""));file.body=decodeURIComponent(pieces.join(""));need(H.fingerprint(file.body).sha256===row.sha256,"exact UTF8 body");}
  files.push(file);total+=raw.length;
 }
 need(offset===records.length-1&&total===m.total_raw_bytes&&total<=MAX,"complete original inventory");
 const receipts=files.filter(f=>f.role==="complete_public_receipt");need(receipts.length===1&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>receipts[0].identity[k]===m.public_receipt[k]),"sole public receipt");
 need(files.filter(f=>f.role==="admitted_leaf_object").length===m.admitted_modules.length,"admitted object count");
 return {schema:"p196-root797-public-transport-decoder-v1",bundle_id:bundle,manifest:m,files,transport_verified:true,component_admission:false,recovery_qualification:"DATA-only transport; no native provider or proof stage rerun."};
}

