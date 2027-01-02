function receiptByteHashes(){
 const utf8=s=>{const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;};
 const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
 function padded(a){const n=a.length,b=new Uint8Array(Math.ceil((n+9)/64)*64);b.set(a);b[n]=128;const high=Math.floor(n/0x20000000),low=(n*8)>>>0;for(let j=0;j<4;j++){b[b.length-8+j]=(high>>>(24-8*j))&255;b[b.length-4+j]=(low>>>(24-8*j))&255;}return b;}
 const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 function sha1(a){const b=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);for(let off=0;off<b.length;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?((B&C)|(~B&D)):i<40?(B^C^D):i<60?((B&C)|(B&D)|(C&D)):(B^C^D),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}for(const [i,v]of[A,B,C,D,E].entries())h[i]=(h[i]+v)|0;}return hex(h);}
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 function sha256(a){const b=padded(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64);for(let off=0;off<b.length;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))|0;}let[A,B,C,D,E,F,G,J]=h;for(let i=0;i<64;i++){const t1=(J+(ror(E,6)^ror(E,11)^ror(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((ror(A,2)^ror(A,13)^ror(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}for(const[i,v]of[A,B,C,D,E,F,G,J].entries())h[i]=(h[i]+v)|0;}return hex(h);}
 function identityBytes(input){const b=input instanceof Uint8Array?input:Uint8Array.from(input),prefix=utf8("blob "+b.length+"\0"),g=new Uint8Array(prefix.length+b.length);g.set(prefix);g.set(b,prefix.length);return{bytes:b.length,sha256:sha256(b),git_blob:sha1(g)};}
 return{ident:s=>identityBytes(utf8(s)),identityBytes,sha256Bytes:b=>sha256(b)};
}
function receiptFixedCodec() {
 const fail=s=>{throw Error(s);};
 const need=(p,s)=>{if(!p)fail(s);};
 const B64="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const index=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)index[B64.charCodeAt(i)]=i;
 function base64Bytes(s,maxBytes) {
  need(typeof s==="string"&&s.length%4===0&&s.length<=4*Math.ceil(maxBytes/3),"base64_bound");
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,n=s.length/4*3-pad;
  need(n<=maxBytes,"base64_output_bound");const out=new Uint8Array(n);let p=0;
  for(let i=0;i<s.length;i+=4){const last=i+4===s.length,vals=[];
   for(let j=0;j<4;j++){const c=s.charCodeAt(i+j);if(c===61){need(last&&j>=2&&j>=4-pad,"base64_padding");vals.push(0);}
    else{need(c<128&&index[c]>=0&&!(last&&j>=4-pad),"base64_alphabet");vals.push(index[c]);}}
   if(last&&pad===2)need((vals[1]&15)===0,"base64_noncanonical");if(last&&pad===1)need((vals[2]&3)===0,"base64_noncanonical");
   const v=(vals[0]<<18)|(vals[1]<<12)|(vals[2]<<6)|vals[3];
   if(p<n)out[p++]=(v>>>16)&255;if(p<n)out[p++]=(v>>>8)&255;if(p<n)out[p++]=v&255;
  }return out;
 }
 function utf8Text(b) {
  const pieces=[],codes=[];let i=0;const put=c=>{if(c<=65535)codes.push(c);else{c-=65536;codes.push(55296+(c>>>10),56320+(c&1023));}if(codes.length>=8192){pieces.push(String.fromCharCode(...codes));codes.length=0;}};
  while(i<b.length){const a=b[i++];let c,n,min;
   if(a<128){put(a);continue;}if(a>=194&&a<=223){c=a&31;n=1;min=128;}else if(a>=224&&a<=239){c=a&15;n=2;min=2048;}else if(a>=240&&a<=244){c=a&7;n=3;min=65536;}else fail("utf8_lead");
   need(i+n<=b.length,"utf8_truncated");for(let j=0;j<n;j++){const x=b[i++];need((x&192)===128,"utf8_continuation");c=(c<<6)|(x&63);}
   need(c>=min&&c<=1114111&&!(c>=55296&&c<=57343),"utf8_scalar");put(c);
  }if(codes.length)pieces.push(String.fromCharCode(...codes));return pieces.join("");
 }
 const rev=(v,n)=>{let r=0;for(let i=0;i<n;i++){r=(r<<1)|(v&1);v>>>=1;}return r;};
 const fixed=Array.from({length:10},(_,n)=>new Int16Array(1<<n).fill(-1));
 for(let s=0;s<288;s++){let n,c;if(s<=143){n=8;c=48+s;}else if(s<=255){n=9;c=400+s-144;}else if(s<=279){n=7;c=s-256;}else{n=8;c=192+s-280;}fixed[n][rev(c,n)]=s;}
 const LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],
 LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],
 DB=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],
 DE=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 function inflateZlibFixed(input,expected,maxBytes=17039360,maxCompressed=4194304) {
  const a=input instanceof Uint8Array?input:Uint8Array.from(input);
  need(Number.isSafeInteger(expected)&&expected>=0&&expected<=maxBytes,"decoded_bound");
  need(a.length>=6&&a.length<=maxCompressed,"compressed_bound");
  need((a[0]&15)===8&&(a[0]>>>4)<=7&&((a[0]<<8)|a[1])%31===0&&!(a[1]&32),"zlib_header");
  const out=new Uint8Array(expected),stop=a.length-4,window=1<<((a[0]>>>4)+8);let bit=16,p=0,blocks=0,final=0;
  const bits=n=>{need(bit+n<=stop*8,"deflate_truncated");let v=0;for(let j=0;j<n;j++,bit++)v|=((a[bit>>>3]>>>(bit&7))&1)<<j;return v;};
  const emit=v=>{need(p<expected,"decoded_overflow");out[p++]=v;};
  const sym=()=>{let c=0;for(let n=1;n<=9;n++){c|=bits(1)<<(n-1);const s=fixed[n][c];if(s>=0)return s;}fail("invalid_fixed_symbol");};
  while(!final){need(++blocks<=a.length*8,"block_bound");final=bits(1);const type=bits(2);
   if(type===0){bit=(bit+7)&~7;const len=bits(16),inv=bits(16);need((len^65535)===inv,"stored_length");need(bit+len*8<=stop*8&&p+len<=expected,"stored_bound");for(let j=0;j<len;j++)emit(bits(8));}
   else if(type===1){while(true){const s=sym();if(s<256){emit(s);continue;}if(s===256)break;need(s<=285,"reserved_length");
     const k=s-257,len=LB[k]+bits(LE[k]),ds=rev(bits(5),5);need(ds<30,"reserved_distance");
     const dist=DB[ds]+bits(DE[ds]);need(dist<=p&&dist<=window&&p+len<=expected,"back_reference_bound");
     for(let j=0;j<len;j++)emit(out[p-dist]);
   }}else fail(type===2?"dynamic_block_outside_fixed_transport":"reserved_block_type");
  }
  need(p===expected&&Math.ceil(bit/8)===stop,"zlib_output_or_trailing_data");
  let s1=1,s2=0;for(let i=0;i<out.length;i++){s1=(s1+out[i])%65521;s2=(s2+s1)%65521;}
  const checksum=(((a[stop]<<24)>>>0)+(a[stop+1]<<16)+(a[stop+2]<<8)+a[stop+3])>>>0;
  need((((s2<<16)>>>0)+s1)>>>0===checksum,"adler32_mismatch");
  return out;
 }
 return{base64Bytes,utf8Text,inflateZlibFixed};
}

function literal89OriginalRecordJoin(recordTexts, cfg) {
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),need=(p,s)=>{if(!p)throw Error(s);},get=(o,k,d=null)=>Object.prototype.hasOwnProperty.call(o,k)?o[k]:d;
 const H=receiptByteHashes(),summary=JSON.parse(recordTexts["summary.json"]);
 need(summary.schema==="FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"&&summary.run_id===String(cfg.original_run)&&summary.head===cfg.original_head&&summary.branch==="main","original_summary_identity");
 need(Array.isArray(summary.targets)&&summary.targets.length===cfg.selected_targets.length,"original_summary_target_count");
 const statuses=[];
 cfg.selected_targets.forEach((spec,i)=>{
  const t=summary.targets[i];need(t.module===spec.module&&eq(t.source,spec.source),"original_summary_target_identity");
  const name="target"+String(spec.index).padStart(3,"0")+".json",paths=[name,"targets/"+name].filter(p=>typeof recordTexts[p]==="string");
  need(paths.length===1,"original_target_receipt_coverage");const path=paths[0],raw=recordTexts[path],r=JSON.parse(raw);
  need(r.module===spec.module&&eq(r.source,spec.source),"original_target_receipt_identity");
  for(const key of ["status","verification_status","invocations","record_path","blocked_by","original_entry"])
   need(eq(get(r,key,key==="blocked_by"?[]:null),get(t,key,key==="blocked_by"?[]:null)),"original_summary_receipt_join");
  need(typeof r.status==="string"&&(get(r,"invocations")===null||Number.isSafeInteger(r.invocations)&&(r.invocations===0||r.invocations===1)),"original_receipt_status_shape");
  if(Object.prototype.hasOwnProperty.call(r,"source_commit"))need(r.source_commit===cfg.original_head,"original_receipt_head");
  const entry=get(r,"original_entry");
  if(entry!==null){need(entry&&typeof entry==="object"&&entry.binding&&typeof entry.binding==="object","original_receipt_binding_shape");const b=entry.binding;
   need(b.run_id===String(cfg.original_run)&&b.run_attempt===1&&b.head===cfg.original_head&&b.job_id===cfg.original_job&&eq(b.controller,cfg.original_controller)&&b.module===spec.module&&eq(b.source,spec.source),"original_receipt_binding_identity");}
  const stages=get(r,"stages",{});need(stages&&typeof stages==="object"&&!Array.isArray(stages),"original_stage_shape");const selectedStages={};
  for(const[label,stage]of Object.entries(stages)){need(stage&&typeof stage==="object"&&!Array.isArray(stage),"original_stage_entry");selectedStages[label]=Object.fromEntries(["label","exit_code","wall_timeout","elapsed_seconds","stdout_identity","stderr_identity"].filter(k=>Object.prototype.hasOwnProperty.call(stage,k)).map(k=>[k,stage[k]]));}
  statuses.push({index:spec.index,module:spec.module,source:spec.source,member:path,receipt:H.ident(raw),status:r.status,verification_status:get(r,"verification_status"),invocations:get(r,"invocations"),original_entry_present:entry!==null,original_entry_commit:entry!==null?get(entry,"commit"):null,object:get(r,"object"),blocked_by:get(r,"blocked_by",[]),stages:selectedStages});
 });
 need(Object.keys(recordTexts).length===7,"unexpected_selected_receipt_alias");
 return{summary_status:get(summary,"status"),summary_identity:H.ident(recordTexts["summary.json"]),targets:statuses,qualification:"Literal original record fields only; no reconstructed or promoted proof status."};
}

function decodeLiteral89Recovery(log, expected) {
 const cfg={"repository":"taco-jpg/p196-algorithm","prefix":"research/checkpoints/original89-first-hit-six-source-original-receipts-once-recovery01","workflow_path":".github/workflows/original89-first-hit-six-source-original-receipts-once-recovery01.yml","original_run":53291752914,"original_job":165037542289,"original_head":"872844eacbb04871b3a6e04f015893e888f3900d","original_controller":{"bytes":955567,"sha256":"ff0aa92afe60c00f729587d30d8867286c447730666f0881f46bd929c1dadbb3","git_blob":"26c51c28e36393807425fced103cae14a48fede6"},"artifact_id":18465001321,"artifact_name":"original89-first-hit-six-source-current33-artifact-only-53291752914-cohort-final","outer_archive":{"bytes":780950,"sha256":"b226d3102a1f07c1a1d16f4e09e12939231133539fa2ac944585e3708a4cad5a"},"package_member":"cohort-final.tar.gz","package_bound_bytes":780950,"selected_targets":[{"index":1,"module":"P196.OriginalCountObserver.FirstHit89","source":{"bytes":12230,"sha256":"c1b7ce979aebd405a3e94cc9abb94f1e69c49f6e41cd221dc53af584480a07bc","git_blob":"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e"}},{"index":2,"module":"P196.OriginalCountObserver.FirstHit89PrefixFamily","source":{"bytes":4285,"sha256":"d0faf2bb5c56c7097e109c1d41c225619c9a8fc9de203115863c181ef5f68de0","git_blob":"c842eb7d70e36df9323422fc58bc3d663440352f"}},{"index":3,"module":"P196.OriginalCountObserver.FirstHit89ReachData","source":{"bytes":661447,"sha256":"d2563ed46c81e6232a7a7f57e9567bd86f75b7e3792e13c458c768196b78730b","git_blob":"b37e9c8f027c62caea1303e2ff60627435e086c9"}},{"index":4,"module":"P196.OriginalCountObserver.FirstHit89QueryData","source":{"bytes":223508,"sha256":"22bd2aa8487af1d1d9a00375b35d8caf8d738d2830ac19ebad0988bbb88f0a41","git_blob":"317723ae45bcec0ee9ad1ebca71a80f36ed19e46"}},{"index":5,"module":"P196.OriginalCountObserver.FirstHit89InverseCertificate","source":{"bytes":78253,"sha256":"b35930954a5e4558af5b01aa9d235a7e04ce8c6e719fae39f9a45975030ea922","git_blob":"8509c9be71558534f3da646b2010ff8261c9d106"}},{"index":6,"module":"P196.OriginalCountObserver.FirstHit89FibreSeparation","source":{"bytes":45170,"sha256":"dc65a7cb978ad8be98d40e23bf7b69fcad0db577f3ebd7e6776d5676abfb0a54","git_blob":"0e83e3138abd098a9586d01fefed7f1e11720399"}}],"limits":{"http_requests":4,"signed_redirects":1,"http_seconds":20,"wall_seconds":180,"cpu_seconds":60,"address_space_bytes":536870912,"metadata_bytes":1048576,"tar_bytes":16777216,"members":1024,"chunk_bytes":16384,"maximum_chunks":256},"output_transport":{"kind":"BOUNDED_ZLIB_EXACT_RECEIPT_BUNDLE","algorithm":"zlib","level":9,"wbits":15,"strategy":"Z_FIXED","maximum_payload_bytes":4194304,"maximum_decoded_bytes":17039361,"maximum_header_bytes":65536,"bundle_magic":"P196_EXACT_ORIGINAL_RECEIPTS_V1\n","bundle_encoding":"magic || uint32be(header_bytes) || exact_UTF8_JSON_header || concatenated_original_member_bytes"},"frame_prefix":"P196_EXACT_ORIGINAL_RECEIPTS_TRANSPORT ","frame_schema":"P196_EXACT_ORIGINAL_RECEIPTS_ZLIB_FRAME_V1","no_original_job_log_endpoint":true,"no_proof_execution":true,"readable_members":["summary.json","target001.json","target002.json","target003.json","target004.json","target005.json","target006.json","targets/target001.json","targets/target002.json","targets/target003.json","targets/target004.json","targets/target005.json","targets/target006.json"]},currentController={"bytes":29043,"sha256":"08e05b40f8d77cd73bd13f12acd29d37da5dd7dc7bbc44599855155442d25a18","git_blob":"a3424130ca32da565f445d3c5b1003f0391e01c2"};
 const H=receiptByteHashes(),C=receiptFixedCodec(),need=(p,s)=>{if(!p)throw Error(s);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const keys=(o,k)=>o&&typeof o==="object"&&!Array.isArray(o)&&eq(Object.keys(o).sort(),k.split(" ").sort());
 const validId=x=>keys(x,"bytes sha256 git_blob")&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256)&&/^[0-9a-f]{40}$/.test(x.git_blob);
 need(keys(expected,"current_run current_head manifest controller")&&typeof expected.current_run==="string"&&/^[1-9][0-9]*$/.test(expected.current_run)&&expected.current_run!==String(cfg.original_run)&&/^[0-9a-f]{40}$/.test(expected.current_head)&&validId(expected.manifest)&&eq(expected.controller,currentController),"required_independent_transport_context");
 need(typeof log==="string"&&log.length<=16777216,"log_bound");
 const frames=[];for(const line of log.split(/\r?\n/)){const at=line.indexOf(cfg.frame_prefix);if(at>=0){need(line.length-at<=2*cfg.limits.metadata_bytes,"frame_bound");const f=JSON.parse(line.slice(at+cfg.frame_prefix.length));need(f.schema===cfg.frame_schema,"frame_schema");if(f.kind==="stop")throw Error("transport_stop:"+f.reason);frames.push(f);}}
 need(frames.length>=6&&frames.length<=cfg.limits.maximum_chunks+5,"frame_count");
 const begin=frames[0];need(keys(begin,"schema kind bundle compressed_payload chunk_count chunk_bytes output_transport original_run artifact_id")&&begin.kind==="begin"&&begin.original_run===cfg.original_run&&begin.artifact_id===cfg.artifact_id&&eq(begin.output_transport,cfg.output_transport)&&validId(begin.bundle)&&validId(begin.compressed_payload),"begin_frame");
 const n=begin.chunk_count;need(Number.isSafeInteger(n)&&n>0&&n<=cfg.limits.maximum_chunks&&begin.chunk_bytes===cfg.limits.chunk_bytes&&frames.length===n+5&&begin.compressed_payload.bytes<=cfg.output_transport.maximum_payload_bytes&&begin.bundle.bytes>0&&begin.bundle.bytes<cfg.output_transport.maximum_decoded_bytes,"payload_bounds");
 need(n===Math.ceil(begin.compressed_payload.bytes/cfg.limits.chunk_bytes),"chunk_count_exact");
 const payload=new Uint8Array(begin.compressed_payload.bytes);let offset=0;
 for(let i=0;i<n;i++){const f=frames[i+1];need(keys(f,"schema kind bundle_git_blob payload_git_blob index offset bytes sha256 data_b64")&&f.kind==="payload_chunk"&&f.index===i+1&&f.offset===offset&&f.bundle_git_blob===begin.bundle.git_blob&&f.payload_git_blob===begin.compressed_payload.git_blob,"chunk_identity");
  const part=C.base64Bytes(f.data_b64,cfg.limits.chunk_bytes),len=Math.min(cfg.limits.chunk_bytes,payload.length-offset);need(part.length===len&&f.bytes===len&&H.sha256Bytes(part)===f.sha256,"chunk_bytes");payload.set(part,offset);offset+=len;}
 need(offset===payload.length&&eq(H.identityBytes(payload),begin.compressed_payload),"complete_payload_identity");
 function framedObject(i,kind){const f=frames[i];need(keys(f,"schema kind identity data_b64")&&f.kind===kind&&validId(f.identity)&&f.identity.bytes<=cfg.limits.metadata_bytes,"metadata_frame");const bytes=C.base64Bytes(f.data_b64,cfg.limits.metadata_bytes);need(eq(H.identityBytes(bytes),f.identity),"metadata_identity");return{frame:f,text:C.utf8Text(bytes),value:JSON.parse(C.utf8Text(bytes))};}
 const d=framedObject(n+1,"descriptor"),r=framedObject(n+2,"receipt"),status=frames[n+3],complete=frames[n+4];
 need(keys(status,"schema kind data")&&status.kind==="original_statuses"&&keys(complete,"schema kind bundle compressed_payload descriptor receipt chunk_count")&&complete.kind==="complete"&&complete.chunk_count===n&&eq(complete.bundle,begin.bundle)&&eq(complete.compressed_payload,begin.compressed_payload)&&eq(complete.descriptor,d.frame.identity)&&eq(complete.receipt,r.frame.identity),"complete_frames");
 const descriptor=d.value,receipt=r.value;
 need(descriptor.schema==="P196_EXACT_ORIGINAL_RECEIPTS_ZLIB_DESCRIPTOR_V1"&&receipt.schema==="P196_EXACT_ORIGINAL_RECEIPTS_RECOVERY_RECEIPT_V1"&&receipt.status==="EXACT_ORIGINAL_RECEIPT_BYTES_RECOVERED_NO_PROOF_EXECUTION","recovery_metadata_schema");
 for(const obj of [descriptor,receipt]){need(obj.original_run===cfg.original_run&&obj.original_job===cfg.original_job&&obj.original_head===cfg.original_head&&obj.artifact_id===cfg.artifact_id&&obj.package_member===cfg.package_member&&eq(obj.output_transport,cfg.output_transport)&&eq(obj.bundle,begin.bundle)&&obj.outer_archive.bytes===cfg.outer_archive.bytes&&obj.outer_archive.sha256===cfg.outer_archive.sha256,"original_artifact_join");}
 need(receipt.current_run===expected.current_run&&receipt.current_attempt===1&&receipt.current_head===expected.current_head&&eq(receipt.manifest,expected.manifest)&&eq(receipt.controller,expected.controller)&&eq(receipt.original_controller,cfg.original_controller)&&receipt.artifact_name===cfg.artifact_name,"actual_recovery_context");
 need(validId(descriptor.package)&&descriptor.package.bytes>0&&descriptor.package.bytes<=cfg.package_bound_bytes&&validId(descriptor.header)&&receipt.chunk_count===n&&receipt.chunk_bytes===cfg.limits.chunk_bytes,"carrier_metadata_bounds");
 need(eq(descriptor.compressed,begin.compressed_payload)&&eq(receipt.compressed_payload,begin.compressed_payload)&&eq(receipt.descriptor,d.frame.identity)&&eq(descriptor.package,receipt.package)&&receipt.compressed_roundtrip_verified===true&&receipt.original_member_bytes_rewritten===false&&descriptor.original_member_bytes_rewritten===false&&eq(receipt.limits,cfg.limits),"carrier_joins");
 for(const key of ["compiler_invocations","checker_invocations","source_entries","original_job_log_endpoint_reads","repository_mutations","provider_rebuilds","archive_extractions_to_filesystem","non_selected_tar_file_contents_read","request_retries"])need(receipt[key]===0,"zero_side_effect_"+key);
 need(receipt.signed_redirect_authorization_forwarded===false,"signed_host_authority");
 const requests=receipt.requests;need(Array.isArray(requests)&&(requests.length===3||requests.length===4),"bounded_request_count");
 const labels=["activation_commit","artifact_metadata","artifact_zip","signed_artifact_zip"].slice(0,requests.length);
 requests.forEach((x,i)=>{need(x.label===labels[i]&&x.method==="GET"&&x.authorization_attached===(i<3),"bounded_request_route");need(i===2&&requests.length===4?[301,302,303,307,308].includes(x.status):x.status===200,"bounded_request_status");});
 const a=receipt.artifact_metadata;need(a&&a.id===cfg.artifact_id&&a.name===cfg.artifact_name&&a.expired===false&&a.size_in_bytes===cfg.outer_archive.bytes&&a.digest==="sha256:"+cfg.outer_archive.sha256&&a.workflow_run.id===cfg.original_run&&a.workflow_run.head_sha===cfg.original_head&&a.archive_download_url==="https://api.github.com/repos/"+cfg.repository+"/actions/artifacts/"+cfg.artifact_id+"/zip","original_artifact_metadata");
 need(Number.isSafeInteger(receipt.tar_bytes)&&receipt.tar_bytes>0&&receipt.tar_bytes<=cfg.limits.tar_bytes&&Array.isArray(receipt.tar_members)&&receipt.tar_members.length<=cfg.limits.members,"tar_inventory_bounds");
 const memberMap=new Map();for(const m of receipt.tar_members){need(keys(m,"name bytes")&&typeof m.name==="string"&&m.name.length>0&&m.name.length<=256&&!Array.from(m.name).some(c=>c.charCodeAt(0)===92||c.charCodeAt(0)===0)&&!m.name.startsWith("/")&&m.name.split("/").every(x=>x&&x!=="."&&x!=="..")&&!memberMap.has(m.name)&&Number.isSafeInteger(m.bytes)&&m.bytes>=0&&m.bytes<=cfg.limits.tar_bytes,"tar_inventory_member");memberMap.set(m.name,m.bytes);}
 const bundle=C.inflateZlibFixed(payload,begin.bundle.bytes,cfg.output_transport.maximum_decoded_bytes-1,cfg.output_transport.maximum_payload_bytes);need(eq(H.identityBytes(bundle),begin.bundle),"bundle_identity");
 const magic=cfg.output_transport.bundle_magic;need(bundle.length>=magic.length+4,"bundle_prefix");for(let i=0;i<magic.length;i++)need(bundle[i]===magic.charCodeAt(i),"bundle_magic");
 const p=magic.length,hLen=bundle[p]*16777216+(bundle[p+1]<<16)+(bundle[p+2]<<8)+bundle[p+3],headerStart=p+4,bodyStart=headerStart+hLen;
 need(hLen>0&&hLen<=cfg.output_transport.maximum_header_bytes&&bodyStart<=bundle.length,"header_bound");
 const hb=bundle.slice(headerStart,bodyStart);need(eq(H.identityBytes(hb),descriptor.header),"header_identity");const header=JSON.parse(C.utf8Text(hb));
 need(header.schema==="P196_EXACT_ORIGINAL_RECEIPT_BUNDLE_HEADER_V1"&&header.repository===cfg.repository&&header.original_run===cfg.original_run&&header.original_job===cfg.original_job&&header.original_head===cfg.original_head&&eq(header.original_controller,cfg.original_controller)&&header.artifact_id===cfg.artifact_id&&eq(header.outer_archive,cfg.outer_archive)&&eq(header.package,descriptor.package)&&header.package_member===cfg.package_member&&header.original_member_bytes_rewritten===false&&header.summary_snapshot==="LITERAL_PACKAGE_MEMBER_BEFORE_FINAL_ARTIFACT_UPLOAD","bundle_header_context");
 need(Array.isArray(header.records)&&header.records.length===7&&eq(header.records,descriptor.records)&&eq(header.records,receipt.selected_records)&&header.payload_bytes===bundle.length-bodyStart,"record_catalogue");
 const recordTexts={},records=[];offset=0;
 for(const row of header.records){need(keys(row,"path offset identity")&&cfg.readable_members.includes(row.path)&&!Object.prototype.hasOwnProperty.call(recordTexts,row.path)&&row.offset===offset&&validId(row.identity)&&row.identity.bytes>0&&bodyStart+offset+row.identity.bytes<=bundle.length,"record_extent");
  need(memberMap.get(row.path)===row.identity.bytes,"original_member_inventory_join");const raw=bundle.slice(bodyStart+offset,bodyStart+offset+row.identity.bytes);need(eq(H.identityBytes(raw),row.identity),"original_record_identity");const full_text=C.utf8Text(raw);need(eq(H.ident(full_text),row.identity),"original_record_utf8_identity");
  recordTexts[row.path]=full_text;records.push({path:row.path,identity:row.identity,full_text});offset+=row.identity.bytes;}
 need(offset===header.payload_bytes,"record_coverage");
 const statuses=literal89OriginalRecordJoin(recordTexts,cfg);need(eq(statuses,status.data)&&eq(statuses,receipt.compact_original_statuses),"literal_status_join");
 return{schema:"P196_EXACT_ORIGINAL_RECEIPTS_RECONSTRUCTION_V1",status:"EXACT_BYTES_ONLY_NATIVE_OUTCOMES_NOT_REINTERPRETED",expected_context:expected,descriptor:{identity:d.frame.identity,full_text:d.text},transport_receipt:{identity:r.frame.identity,full_text:r.text},compressed_payload:begin.compressed_payload,bundle:begin.bundle,records,original_statuses:statuses,compiler_invocations:0,original_endpoint_calls:0,source_claims:0};
}
