
function encodeBase64(bytes) {
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const parts=[];let s="";
  for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=i+1<bytes.length?bytes[i+1]:0,c=i+2<bytes.length?bytes[i+2]:0;
    s+=abc[a>>>2]+abc[((a&3)<<4)|(b>>>4)]+(i+1<bytes.length?abc[((b&15)<<2)|(c>>>6)]:"=")+(i+2<bytes.length?abc[c&63]:"=");
    if(s.length>=65536){parts.push(s);s="";}}
  parts.push(s);return parts.join("");
}
function decodeBase64Strict(s) {
  if(typeof s!=="string"||s.length%4!==0||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Noncanonical base64");
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", map={};for(let i=0;i<64;i++)map[abc[i]]=i;
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Array(s.length/4*3-pad);let j=0;
  for(let i=0;i<s.length;i+=4){const a=map[s[i]],b=map[s[i+1]],c=s[i+2]==="="?0:map[s[i+2]],d=s[i+3]==="="?0:map[s[i+3]];
    if(i+4===s.length&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0)))throw Error("Nonzero base64 padding");
    out[j++]=(a<<2)|(b>>>4);if(j<out.length)out[j++]=((b&15)<<4)|(c>>>2);if(j<out.length)out[j++]=((c&3)<<6)|d;}
  return out;
}
function binaryIdentity(bytes,H){return{bytes:bytes.length,sha256:H.sha256Bytes(bytes),git_blob:H.sha1Bytes(H.utf8Bytes("blob "+bytes.length+"\0").concat(bytes))};}
function sameIdentity(a,b){return a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function textFromBytes(bytes){return decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));}
function reconstructTransport(raw,manifest,run,head,H,compressed) {
  const frames=[];const prefix="P196_EXACT_OBJECT_TRANSPORT ";
  for(const line of raw.split("\n")){const n=line.indexOf(prefix);if(n>=0)frames.push(JSON.parse(line.slice(n+prefix.length)));}
  const schema=compressed?"P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1":"P196_EXACT_OBJECT_TRANSPORT_FRAME_V1";
  const ck=compressed?"payload_chunk":"object_chunk";
  if(frames.some(x=>x.kind==="stop"||x.schema!==schema))throw Error("Transport failure/schema");
  const one=k=>{const xs=frames.filter(x=>x.kind===k);if(xs.length!==1)throw Error("Frame count "+k);return xs[0];};
  const begin=one("begin"),end=one("complete"),rf=one("receipt"),chunks=frames.filter(x=>x.kind===ck);
  const n=begin.chunk_count,expected=compressed?begin.compressed_payload:manifest.object;
  if(n!==chunks.length||n!==end.chunk_count||n<1||n>manifest.limits.maximum_chunks||begin.chunk_bytes!==manifest.limits.chunk_bytes)throw Error("Chunk count");
  if(!sameIdentity(begin.object,manifest.object)||!sameIdentity(end.object,manifest.object))throw Error("Raw object identity");
  if(compressed&&!sameIdentity(expected,end.compressed_payload))throw Error("Payload identity");
  const bytes=new Array(expected.bytes);let offset=0;
  for(let i=0;i<n;i++){const c=chunks[i],b=decodeBase64Strict(c.data_b64);
    if(c.index!==i+1||c.offset!==offset||c.bytes!==b.length||b.length!==Math.min(begin.chunk_bytes,expected.bytes-offset)||c.sha256!==H.sha256Bytes(b)||c.object_git_blob!==manifest.object.git_blob||(compressed&&c.payload_git_blob!==expected.git_blob))throw Error("Chunk "+i);
    for(let j=0;j<b.length;j++)bytes[offset+j]=b[j];offset+=b.length;}
  if(offset!==expected.bytes||!sameIdentity(binaryIdentity(bytes,H),expected))throw Error("Whole payload identity");
  const rb=decodeBase64Strict(rf.data_b64),ri=binaryIdentity(rb,H),receipt_raw=textFromBytes(rb),receipt=JSON.parse(receipt_raw);
  if(!sameIdentity(ri,rf.identity)||!sameIdentity(ri,end.receipt))throw Error("Receipt identity");
  if(receipt.current_run!==String(run)||receipt.current_head!==head||receipt.current_attempt!==1||receipt.original_run!==manifest.original_run||receipt.original_head!==manifest.original_head||receipt.artifact_id!==manifest.artifact_id)throw Error("Receipt origin");
  if(!sameIdentity(receipt.object,manifest.object)||!sameIdentity(receipt.source,manifest.source)||!sameIdentity(receipt.original_full_PASS_receipt,manifest.original_receipt)||!sameIdentity(receipt.Root_adoption,manifest.root_adoption))throw Error("Receipt original PASS");
  for(const k of ["compiler_invocations","checker_invocations","source_entries","original_job_log_endpoint_reads","repository_mutations","provider_rebuilds","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"])if(receipt[k]!==0)throw Error("Forbidden activity "+k);
  if(receipt.signed_redirect_authorization_forwarded!==false)throw Error("Redirect auth");
  let descriptor=null,descriptor_raw=null,descriptor_identity=null;
  if(compressed){const df=one("descriptor"),db=decodeBase64Strict(df.data_b64);descriptor_identity=binaryIdentity(db,H);descriptor_raw=textFromBytes(db);descriptor=JSON.parse(descriptor_raw);
    if(!sameIdentity(descriptor_identity,df.identity)||!sameIdentity(descriptor_identity,end.descriptor)||!sameIdentity(descriptor_identity,receipt.descriptor)||!sameIdentity(receipt.compressed_payload,expected)||receipt.compressed_roundtrip_verified!==true)throw Error("Descriptor/roundtrip");
    if(descriptor.schema!=="p196-exact-zlib-object-carrier-v1"||descriptor.algorithm!=="zlib"||!sameIdentity(descriptor.object,manifest.object)||!sameIdentity(descriptor.compressed,expected)||descriptor.payload_path!=="object/"+manifest.object.git_blob+".olean.zlib")throw Error("Descriptor semantics");
  }
  if(frames.length!==n+(compressed?4:3))throw Error("Unknown frame");
  return{payload_b64:encodeBase64(bytes),payload_identity:expected,object_identity:manifest.object,receipt_raw,receipt_identity:ri,receipt,descriptor_raw,descriptor_identity,descriptor,chunk_count:n,frame_count:frames.length,checks_passed:true};
}
