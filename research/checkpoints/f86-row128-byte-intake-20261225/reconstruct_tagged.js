function sha256(s){
 const b=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)),bit=b.length*8;
 b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(bit/4294967296),lo=bit>>>0;for(const x of[hi,lo])for(let j=3;j>=0;j--)b.push((x>>>(j*8))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t1=(j+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function sha256bytes(s){
 const b=Array.from(s),bit=b.length*8;
 b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(bit/4294967296),lo=bit>>>0;for(const x of[hi,lo])for(let j=3;j>=0;j--)b.push((x>>>(j*8))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t1=(j+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function base64bytes(s) {
  if (typeof s!=="string" || s.length%4 || !/^[A-Za-z0-9+/]*={0,2}$/.test(s)) throw Error("Invalid base64");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
  const out=new Uint8Array(s.length/4*3-pad);
  let pos=0;
  for(let i=0;i<s.length;i+=4) {
    const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]);
    const c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]);
    const d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
    if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 quartet");
    if(pos<out.length)out[pos++]=(a<<2)|(b>>4);
    if(pos<out.length)out[pos++]=((b&15)<<4)|(c>>2);
    if(pos<out.length)out[pos++]=((c&3)<<6)|d;
  }
  if(pad===2 && (alphabet.indexOf(s[s.length-3])&15))throw Error("Noncanonical base64 padding");
  if(pad===1 && (alphabet.indexOf(s[s.length-2])&3))throw Error("Noncanonical base64 padding");
  return out;
}
function utf8(bytes) {
  const parts=[];
  for(let i=0;i<bytes.length;i+=8192)parts.push(String.fromCharCode(...bytes.subarray(i,i+8192)));
  return decodeURIComponent(escape(parts.join("")));
}
function reconstruct(log) {
  const headers=new Map(),chunks=new Map(),complete=[];
  let tagged=0;
  for(const line of log.split("\n")) {
    const clean=line.replace(/^\uFEFF(?=\d{4}-\d{2}-\d{2}T[0-9:.]+Z )/,"").replace(/^\d{4}-\d{2}-\d{2}T[0-9:.]+Z /,"");
    if(!clean.startsWith("P196_EVIDENCE_JSON "))continue;
    const r=JSON.parse(clean.slice("P196_EVIDENCE_JSON ".length));tagged++;
    if(r.kind==="failure")throw Error("Actual extractor failure: "+JSON.stringify(r));
    if(r.kind==="file") {
      if(headers.has(r.path))throw Error("Duplicate file header");
      if(!Number.isSafeInteger(r.bytes)||r.bytes<0||!Number.isSafeInteger(r.chunks)||r.chunks<1)throw Error("Bad file dimensions");
      if(r.path.startsWith("/")||r.path.split("/").some(p=>!p||p==="."||p==="..")||r.path.includes("\\"))throw Error("Unsafe path");
      if(!/^[0-9a-f]{64}$/.test(r.sha256))throw Error("Bad full digest");
      headers.set(r.path,r);chunks.set(r.path,new Map());
    } else if(r.kind==="chunk") {
      if(!headers.has(r.path))throw Error("Chunk without header");
      const h=headers.get(r.path),cs=chunks.get(r.path);
      if(!Number.isInteger(r.index)||r.index<0||r.index>=h.chunks||cs.has(r.index)||r.offset!==r.index*24576)throw Error("Duplicate or out-of-bounds chunk");
      const data=base64bytes(r.base64);
      if(data.length!==r.bytes||sha256bytes(data)!==r.sha256)throw Error("Chunk digest mismatch");
      if(data.length!==Math.min(24576,Math.max(0,h.bytes-r.offset)))throw Error("Chunk size mismatch");
      cs.set(r.index,data);
    } else if(r.kind==="complete") complete.push(r);
    else throw Error("Unexpected tagged kind");
  }
  if(complete.length!==1)throw Error("Missing/duplicate complete index");
  const final=complete[0],index=new Map();
  if(final.native_proof_processes!==0||final.extractor_network_requests!==0||final.hosted_same_artifact_downloads!==1||final.original_provider_acquisition_requests!==1)throw Error("Intake scope mismatch");
  for(const r of final.files){if(index.has(r.path))throw Error("Duplicate complete path");index.set(r.path,r);}
  if(index.size!==headers.size||index.size!==33)throw Error("Complete member count mismatch");
  const bodies={},records=[];let total=0;
  for(const [path,h] of headers){
    const x=index.get(path);
    if(!x||x.bytes!==h.bytes||x.sha256!==h.sha256||x.chunks!==h.chunks)throw Error("Header/index mismatch");
    const cs=chunks.get(path);if(cs.size!==h.chunks)throw Error("Incomplete chunks");
    const raw=new Uint8Array(h.bytes);for(let i=0;i<h.chunks;i++)raw.set(cs.get(i),i*24576);
    if(sha256bytes(raw)!==h.sha256)throw Error("Full byte digest mismatch");
    const s=utf8(raw);if(sha256(s)!==h.sha256)throw Error("UTF8 round-trip mismatch");
    bodies[path]=s;records.push({path,bytes:h.bytes,sha256:h.sha256,chunks:h.chunks,verified:true});total+=h.bytes;
  }
  if(total>16*1024*1024)throw Error("Emission bound exceeded");
  return {bodies,records,tagged_records:tagged,total_original_bytes:total,complete:final};
}