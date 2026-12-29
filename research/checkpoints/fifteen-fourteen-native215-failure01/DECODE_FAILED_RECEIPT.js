function decodePublicEvidence(jobLog, expectedTargets) {
  const h=(()=>{
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) { const n=bytes.length, a=new Uint8Array(Math.ceil((n+9)/64)*64); a.set(bytes); a[n]=128; const bits=n*8,hi=Math.floor(bits/4294967296),lo=bits>>>0; let o=a.length-8; for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a[o++]=(x>>>sh)&255; return a; }
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function hashEntries(entries,H){const sorted=entries.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let b=[];for(const e of sorted){const mode=e.type==="tree"?"40000":e.mode;b.push(...H.utf8(mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)b.push(parseInt(e.sha.slice(i,i+2),16));}return H.sha1bytes(H.utf8("tree "+b.length+"\0").concat(b));}
function buildGitTree(rows,H){const root={children:{}};for(const row of rows){const parts=row.path.split("/");let n=root;for(let i=0;i<parts.length-1;i++){const k=parts[i];if(n.children[k]?.type==="blob")throw Error("path collision");n.children[k]??={children:{}};n=n.children[k];}const leaf=parts.at(-1);if(n.children[leaf])throw Error("duplicate path "+row.path);n.children[leaf]={type:"blob",sha:row.git_blob_sha1,mode:row.mode,bytes:row.bytes};}const trees=[];function walk(n,path){const entries=[];for(const[name,child]of Object.entries(n.children)){if(child.type==="blob")entries.push({path:name,type:"blob",sha:child.sha,mode:child.mode,size:child.bytes});else entries.push({path:name,type:"tree",sha:walk(child,path?path+"/"+name:name),mode:"040000"});}const sha=hashEntries(entries,H);trees.push({path,sha,entries});return sha;}return{sha:walk(root,""),trees,blob_count:rows.length,tree_count:trees.length};}

function canon(v){if(Array.isArray(v))return '['+v.map(canon).join(',')+']';if(v&&typeof v==='object')return '{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canon(v[k])).join(',')+'}';return JSON.stringify(v);}
;return {utf8,sha256bytes,sha1bytes,fingerprint};})();
  const from64=(function decodeBase64(s){const t=s.replace(/\s/g,"");if(!/^[A-Za-z0-9+/]*={0,2}$/.test(t)||t.length%4)throw Error("invalid base64");const table="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",map=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)map[table.charCodeAt(i)]=i;const n=t.length/4*3-(t.endsWith("==")?2:t.endsWith("=")?1:0),out=new Uint8Array(n);let j=0;for(let i=0;i<t.length;i+=4){const x=(map[t.charCodeAt(i)]<<18)|(map[t.charCodeAt(i+1)]<<12)|((t[i+2]==="="?0:map[t.charCodeAt(i+2)])<<6)|(t[i+3]==="="?0:map[t.charCodeAt(i+3)]);if(j<n)out[j++]=x>>>16;if(j<n)out[j++]=x>>>8;if(j<n)out[j++]=x;}return out;});
  const PREFIX="P196_PUBLIC_EVIDENCE_V1 ",MAX=16*1024*1024,records=[];
  const need=(value,label)=>{if(!value)throw Error("Public evidence: "+label);};
  const hex=(s,n)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
  const int=n=>Number.isSafeInteger(n)&&n>=0;
  for(const line of jobLog.split("\n")){
    const clean=line.replace(/^\uFEFF(?=\d{4}-\d{2}-\d{2}T[^\s]+Z )/,"").replace(/^\d{4}-\d{2}-\d{2}T[^\s]+Z /,"").replace(/\r$/,"");
    if(!clean.startsWith(PREFIX))continue;
    need(!/[^\x00-\x7f]/.test(clean),"non-ASCII record");
    need(clean.length+1<=600000,"oversized record");
    records.push({wire:clean+"\n",raw:clean.slice(PREFIX.length),value:JSON.parse(clean.slice(PREFIX.length))});
    need(records.length<=2048,"record count");
  }
  need(records.length>=3,"missing complete stream");
  need(records.reduce((s,r)=>s+r.wire.length,0)<=MAX,"wire bundle bound");
  const begin=records[0].value,end=records.at(-1).value,m=begin.manifest;
  need(begin.event==="BEGIN"&&end.event==="END","complete BEGIN/END");
  need(records.every(r=>r.value.bundle_id===begin.bundle_id),"single bundle identity");
  need(hex(begin.bundle_id,64),"manifest digest");
  const marker='"manifest":',at=records[0].raw.indexOf(marker);
  need(at>=0&&records[0].raw.endsWith("}}"),"canonical manifest framing");
  const manifestRaw=records[0].raw.slice(at+marker.length,-1);
  need(h.sha256bytes(h.utf8(manifestRaw))===begin.bundle_id,"exact manifest hash");
  need(JSON.stringify(JSON.parse(manifestRaw))===JSON.stringify(m),"manifest value");
  need(m.schema==="p196-public-failed-prefix-receipt-v1","schema");
  need(JSON.stringify(m.target_order)===JSON.stringify(expectedTargets),"expected native targets");
  need(Array.isArray(m.admitted_modules)&&m.admitted_modules.length===0,"failed prefix has zero admitted modules");
  need(JSON.stringify(m.admitted_modules)===JSON.stringify(expectedTargets.slice(0,m.admitted_modules.length)),"exact prefix order");
  need(m.provider_file_exports===0&&m.maximum_wire_bundle_bytes===MAX&&m.maximum_record_bytes===600000&&m.raw_chunk_bytes===32768,"scope and bounds");
  const expectedFiles=[{path:"public/LEAN_VERIFICATION.redacted.json",role:"complete_public_receipt",module:null}];
  for(let i=0;i<m.admitted_modules.length;i++){
    const name=m.admitted_modules[i];need(/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(name),"module name");
    const label=String(i+1).padStart(2,"0")+"_"+name;
    for(const [suffix,role]of [["compile","compile_log"],["default_same_object_replay","default_replay_log"],["full_literal_audit","full_literal_audit_log"]])
      expectedFiles.push({path:"logs/"+label+"_"+suffix+".log",role,module:name});
    expectedFiles.push({path:"objects/"+name.replace(/\./g,"/")+".olean",role:"admitted_leaf_object",module:name});
  }
  need(Array.isArray(m.files)&&m.files.length===expectedFiles.length&&m.file_count===m.files.length,"exact file inventory");
  need(new Set(m.files.map(f=>f.path)).size===m.files.length,"unique paths");
  const beforeEnd=records.slice(0,-1).map(r=>r.wire).join("");
  need(end.manifest_sha256===begin.bundle_id&&end.wire_bytes_before_end===beforeEnd.length&&
    end.stream_sha256_before_end===h.sha256bytes(h.utf8(beforeEnd)),"complete stream hash");
  const b64chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function encode64(bytes){
    let out="";
    for(let i=0;i<bytes.length;i+=3){
      const b=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);
      out+=b64chars[(b>>>18)&63]+b64chars[(b>>>12)&63]+(i+1<bytes.length?b64chars[(b>>>6)&63]:"=")+(i+2<bytes.length?b64chars[b&63]:"=");
    }
    return out;
  }
  function fingerprintBytes(bytes){
    const head=h.utf8("blob "+bytes.length+"\0"),all=new Uint8Array(head.length+bytes.length);
    all.set(head);all.set(bytes,head.length);
    return {bytes:bytes.length,sha256:h.sha256bytes(bytes),git_blob_sha1:h.sha1bytes(all)};
  }
  const files=[];let cursor=1,totalRaw=0,totalChunks=0;
  for(let i=0;i<m.files.length;i++){
    const row=m.files[i],exp=expectedFiles[i];
    need(row.file_index===i&&row.path===exp.path&&row.role===exp.role&&row.module===exp.module,"ordered fixed file "+i);
    need(int(row.bytes)&&row.bytes<=MAX&&int(row.permissions)&&row.permissions<=511&&hex(row.sha256,64)&&hex(row.git_blob_sha1,40),"file identity");
    need(row.chunk_count===Math.max(1,Math.ceil(row.bytes/32768)),"chunk count");
    const bytes=new Uint8Array(row.bytes);let offset=0;
    for(let j=0;j<row.chunk_count;j++){
      const chunk=records[cursor++]?.value;
      need(chunk&&chunk.event==="CHUNK"&&chunk.file_index===i&&chunk.chunk_index===j&&chunk.chunk_count===row.chunk_count,"ordered chunk");
      need(chunk.file_bytes===row.bytes&&chunk.file_sha256===row.sha256&&chunk.file_git_blob_sha1===row.git_blob_sha1,"chunk file binding");
      const raw=from64(chunk.base64),size=Math.min(32768,row.bytes-offset);
      need(raw.length===size&&chunk.raw_bytes===size&&chunk.raw_sha256===h.sha256bytes(raw),"chunk raw identity");
      bytes.set(raw,offset);offset+=raw.length;totalChunks++;
    }
    const identity=fingerprintBytes(bytes);
    need(offset===row.bytes&&identity.sha256===row.sha256&&identity.git_blob_sha1===row.git_blob_sha1,"complete file identity");
    totalRaw+=bytes.length;need(totalRaw<=MAX,"raw bundle bound");
    const item={path:row.path,role:row.role,module:row.module,identity:{...identity,permissions:row.permissions}};
    if(row.role==="admitted_leaf_object"){
      item.encoding="base64";item.parts=[];
      for(let at=0;at<bytes.length;at+=393216){
        const body=encode64(bytes.subarray(at,Math.min(at+393216,bytes.length)));
        item.parts.push({order:item.parts.length+1,body,...h.fingerprint(body)});
      }
    } else {
      item.encoding="utf-8";
      item.body=decodeURIComponent(Array.from(bytes,b=>"%"+b.toString(16).padStart(2,"0")).join(""));
      need(h.fingerprint(item.body).sha256===row.sha256,"exact UTF8 text identity");
    }
    files.push(item);
  }
  need(cursor===records.length-1&&end.files===files.length&&end.chunks===totalChunks&&m.total_chunks===totalChunks&&m.total_raw_bytes===totalRaw,"complete exact inventory and stream exhaustion");
  need(files[0].identity.bytes===m.public_receipt.bytes&&files[0].identity.sha256===m.public_receipt.sha256&&files[0].identity.git_blob_sha1===m.public_receipt.git_blob_sha1,"public receipt binding");
  return {schema:"p196-root-complete-public-transport-intake-v1",transport_verified:true,component_admission:false,
    bundle_id:begin.bundle_id,manifest:m,wire_bytes:records.reduce((s,r)=>s+r.wire.length,0),
    records:records.length,total_raw_bytes:totalRaw,total_chunks:totalChunks,files};
}
if (typeof module !== "undefined") module.exports = {decodePublicEvidence};

