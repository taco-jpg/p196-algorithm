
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
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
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

function readProjection(log){
 function require(ok,msg){if(!ok)throw Error(msg);}
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=Object.fromEntries([...alphabet].map((c,i)=>[c,i]));
 function decode64(s){
  require(s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s),"invalid canonical base64");
  const out=[];for(let i=0;i<s.length;i+=4){const a=table[s[i]],b=table[s[i+1]],c=s[i+2]==="="?0:table[s[i+2]],d=s[i+3]==="="?0:table[s[i+3]];out.push((a<<2)|(b>>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);if(s[i+2]==="=")require((b&15)===0,"noncanonical base64 pad");else if(s[i+3]==="=")require((c&3)===0,"noncanonical base64 pad");}return out;
 }
 function decodeUtf8(b){let out="";const chars=[];for(let i=0;i<b.length;){const a=b[i++];let cp,n,min;if(a<128){cp=a;n=0;min=0;}else if(a>=194&&a<=223){cp=a&31;n=1;min=128;}else if(a>=224&&a<=239){cp=a&15;n=2;min=2048;}else if(a>=240&&a<=244){cp=a&7;n=3;min=65536;}else throw Error("invalid UTF8 initial byte");for(let k=0;k<n;k++){require(i<b.length&&b[i]>=128&&b[i]<=191,"invalid UTF8 continuation");cp=(cp<<6)|(b[i++]&63);}require(cp>=min&&cp<=1114111&&!(cp>=55296&&cp<=57343),"invalid UTF8 codepoint");chars.push(String.fromCodePoint(cp));if(chars.length===8192){out+=chars.join("");chars.length=0;}}return out+chars.join("");}
 const ct=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=c&1?0xedb88320^(c>>>1):c>>>1;ct[i]=c>>>0;}
 const crc=b=>{let c=0xffffffff;for(const x of b)c=ct[(c^x)&255]^(c>>>8);return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");};
 const records=[];for(const line of log.split("\n")){const m=line.match(/^\uFEFF?\S+\s+P196_EVIDENCE_JSON (\{.*\})\s*$/);if(m)records.push(JSON.parse(m[1]));}
 const completes=records.filter(x=>x.kind==="complete");require(completes.length===1,"expected one complete original projection");const complete=completes[0];
 require(complete.scope==="POST_PRESERVATION_BYTE_PROJECTION"&&complete.transport_complete===true&&complete.all_expected_members_present===true&&complete.missing_files.length===0&&complete.recorded_job_status==="success"&&complete.native_acceptance_claimed===false&&complete.projected_partial_objects_are_not_accepted===true,"projection completion invariant");
 require(complete.files.length===9&&complete.expected_paths.length===9&&new Set(complete.expected_paths).size===9,"all nine projected paths");
 require(!records.some(x=>x.kind==="projection_error"),"projection error present");
 const fs=records.filter(x=>x.kind==="file"),cs=records.filter(x=>x.kind==="chunk");require(fs.length===9&&new Set(fs.map(x=>x.path)).size===9,"nine unique file records");
 const files=[],texts={};let total=0,used=0;
 for(const f of fs){
  const chunks=cs.filter(x=>x.path===f.path).sort((a,b)=>a.index-b.index);require(chunks.length===f.chunks&&f.chunks===Math.max(1,Math.ceil(f.bytes/24576)),"chunk count "+f.path);
  const bytes=[];for(let i=0;i<chunks.length;i++){const c=chunks[i],b=decode64(c.base64);require(c.index===i&&c.offset===24576*i&&c.bytes===b.length&&b.length===Math.min(24576,Math.max(0,f.bytes-i*24576))&&sha256bytes(b)===c.sha256,"chunk exact bytes "+f.path+"/"+i);for(const x of b)bytes.push(x);used++;}
  require(bytes.length===f.bytes&&f.bytes<=16777216&&sha256bytes(bytes)===f.sha256&&crc(bytes)===f.crc32&&Number.isInteger(f.original_zip_mode)&&f.original_zip_mode>=0&&f.original_zip_mode<=4095,"whole original projected bytes "+f.path);
  const cf=complete.files.find(x=>x.path===f.path);require(!!cf&&cf.bytes===f.bytes&&cf.sha256===f.sha256&&cf.crc32===f.crc32&&cf.chunks===f.chunks&&cf.original_zip_mode===f.original_zip_mode,"complete/file equality "+f.path);
  total+=bytes.length;require(total<=16777216,"total projection bound");
  if(!f.path.endsWith(".olean"))texts[f.path]=decodeUtf8(bytes);
  files.push({path:f.path,bytes:f.bytes,sha256:f.sha256,crc32:f.crc32,original_zip_mode:f.original_zip_mode,chunks:f.chunks,base64_chunks:chunks.map(c=>c.base64)});
 }
 require(used===cs.length&&records.length===9+cs.length+1,"no unknown or extra projection records");
 return {schema:1,status:"CONSOLE_PROJECTION_VERIFIED_FULL_ZIP_CUSTODY_PENDING",file_count:files.length,chunk_count:cs.length,total_projected_bytes:total,complete,files,texts,full_zip_bytes_verified:false,new_acceptance:null};
}

if(typeof module!=="undefined"&&module.exports)module.exports={readProjection};
