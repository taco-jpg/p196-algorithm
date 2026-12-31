function recoveryHashState(kind, snapshot){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 if(!["sha1","sha256"].includes(kind))throw Error("Unsupported stream hash");
 const initial=kind==="sha1"?[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]:[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const s=snapshot?{h:snapshot.h.slice(),tail:snapshot.tail.slice(),bytes:snapshot.bytes}:{h:initial,tail:[],bytes:0};
 const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 function block(b){
  const w=[];for(let i=0;i<16;i++)w[i]=(b[4*i]<<24)|(b[4*i+1]<<16)|(b[4*i+2]<<8)|b[4*i+3];
  if(kind==="sha1"){
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let[a,c,d,e,f]=s.h;
   for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}
   const v=[a,c,d,e,f];for(let i=0;i<5;i++)s.h[i]=(s.h[i]+v[i])|0;
  }else{
   for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ror(x,7)^ror(x,18)^(x>>>3))+w[i-16]+(ror(y,17)^ror(y,19)^(y>>>10))+w[i-7])|0;}
   let[a,b,c,d,e,f,g,h]=s.h;
   for(let i=0;i<64;i++){const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}
   const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)s.h[i]=(s.h[i]+v[i])|0;
  }
 }
 function update(bytes){s.bytes+=bytes.length;for(const v of bytes){s.tail.push(v);if(s.tail.length===64){block(s.tail);s.tail=[];}}return api;}
 function snap(){return{h:s.h.slice(),tail:s.tail.slice(),bytes:s.bytes};}
 function digest(){const copy=recoveryHashState(kind,snap()),n=s.bytes,pad=[128];while((n+pad.length)%64!==56)pad.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)pad.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)pad.push((lo>>>(8*i))&255);copy.update(pad);return copy.snapshot().h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
 const api={update,snapshot:snap,digest};return api;
}

function recoveryBase64(text){
 if(typeof text!=="string"||text.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text))throw Error("Invalid canonical base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<text.length;i+=4){const a=alphabet.indexOf(text[i]),b=alphabet.indexOf(text[i+1]),c=text[i+2]==="="?0:alphabet.indexOf(text[i+2]),d=text[i+3]==="="?0:alphabet.indexOf(text[i+3]);if(text[i+2]==="="&&(b&15))throw Error("Noncanonical base64 pad bits");if(text[i+3]==="="&&text[i+2]!=="="&&(c&3))throw Error("Noncanonical base64 pad bits");out.push((a<<2)|(b>>4));if(text[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(text[i+3]!=="=")out.push(((c&3)<<6)|d);}
 return out;
}

function recoveryUtf8Parts(parts){
 let pending=[],out=[];
 for(const part of parts){
  const bytes=pending.concat(recoveryBase64(part));pending=[];let text="";
  for(let i=0;i<bytes.length;){
   const a=bytes[i];let count,code;
   if(a<128){count=1;code=a;}else if(a>=194&&a<=223){count=2;code=a&31;}else if(a>=224&&a<=239){count=3;code=a&15;}else if(a>=240&&a<=244){count=4;code=a&7;}else throw Error("Invalid UTF8 leading byte");
   if(i+count>bytes.length){pending=bytes.slice(i);break;}
   for(let j=1;j<count;j++){const b=bytes[i+j];if(b<128||b>191)throw Error("Invalid UTF8 continuation");code=(code<<6)|(b&63);}
   if((count===2&&code<128)||(count===3&&code<2048)||(count===4&&code<65536)||code>0x10ffff||(code>=0xd800&&code<=0xdfff))throw Error("Noncanonical UTF8 scalar");
   text+=String.fromCodePoint(code);i+=count;
  }
  out.push(text);
 }
 if(pending.length)throw Error("Truncated UTF8 scalar");return out.join("");
}

function makeRecovery02Decoder(H, saved){
 const state=saved||{schema:"P196_RECOVERY02_BOUNDED_DECODER_STATE_V1",pending:"",lines:0,input_chars:0,protocol_bytes:0,chunks:0,active:null,files:[],complete:null,stopped:null};
 const need=(v,m)=>{if(!v)throw Error(m);},safeInt=n=>Number.isSafeInteger(n)&&n>=0;
 const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const pinOK=p=>typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256)&&safeInt(p.bytes)&&p.bytes<=67108864;
 const pathOK=p=>typeof p==="string"&&p.length>0&&p.length<=2048&&!p.startsWith("/")&&!p.includes("\\")&&p.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 async function line(raw,onFile){
  state.lines++;if(raw.endsWith("\r"))raw=raw.slice(0,-1);
  const at=raw.indexOf("P196_RECOVERY02_");if(at<0)return;
  const pre=raw.slice(0,at),prefix=pre.startsWith("\uFEFF")?pre.slice(1):pre;
  if(prefix!==""&&!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+$/.test(prefix))return;
  if(pre!==prefix){if(!state.transport_bom_lines)state.transport_bom_lines=[];state.transport_bom_lines.push(state.lines);}
  const payload=raw.slice(at);need(H.utf8(payload).length+1<=16384,"Protocol line bound exceeded");
  state.protocol_bytes+=H.utf8(payload).length+1;need(state.protocol_bytes<=67108864,"Protocol log bound exceeded");
  const match=/^P196_RECOVERY02_(FILE_BEGIN|CHUNK|FILE_END|COMPLETE|STOPPED) (.*)$/.exec(payload);need(match,"Unknown recovery protocol record");
  const kind=match[1],v=JSON.parse(match[2]);need(v&&typeof v==="object"&&!Array.isArray(v),"Invalid record object");
  need(state.complete===null,"Protocol record after COMPLETE");need(state.stopped===null,"Protocol record after STOPPED");
  if(kind==="FILE_BEGIN"){
   need(!state.active,"Overlapping file emission");need(pathOK(v.path)&&pinOK(v),"Invalid begin identity");
   need(!state.files.some(x=>x.path===v.path),"Duplicate file emission");need(state.files.length<20000,"Emitted file bound exceeded");
   need(v.chunk_bytes===6144&&v.chunks===Math.max(1,Math.ceil(v.bytes/6144)),"Invalid begin chunk count");
   const git=recoveryHashState("sha1").update(H.utf8("blob "+v.bytes+"\0"));
   state.active={begin:v,next:0,received:0,parts:[],sha:recoveryHashState("sha256").snapshot(),git:git.snapshot()};
  }else if(kind==="CHUNK"){
   const a=state.active;need(a&&v.path===a.begin.path,"Chunk outside active file");need(v.file_sha256===a.begin.sha256,"Chunk file identity differs");
   need(v.sequence===a.next&&v.chunks===a.begin.chunks&&v.offset===a.next*6144,"Chunk order/count/offset differs");
   const expected=Math.min(6144,a.begin.bytes-a.received);need(v.bytes===expected&&safeInt(v.bytes),"Chunk byte count differs");
   const bytes=recoveryBase64(v.base64);need(bytes.length===expected,"Decoded chunk length differs");need(H.sha256(bytes)===v.sha256,"Chunk SHA256 differs");
   a.sha=recoveryHashState("sha256",a.sha).update(bytes).snapshot();a.git=recoveryHashState("sha1",a.git).update(bytes).snapshot();
   a.parts.push(v.base64);a.next++;a.received+=bytes.length;state.chunks++;
  }else if(kind==="FILE_END"){
   const a=state.active;need(a&&v.path===a.begin.path,"End outside active file");need(H.equal(pin3(v),pin3(a.begin))&&v.chunks===a.begin.chunks,"End identity differs");
   need(a.next===a.begin.chunks&&a.received===a.begin.bytes,"Incomplete file emission");
   need(recoveryHashState("sha256",a.sha).digest()===a.begin.sha256,"Full file SHA256 differs");
   need(recoveryHashState("sha1",a.git).digest()===a.begin.git_blob,"Full Git blob identity differs");
   const file={path:v.path,pin:pin3(v),chunks:v.chunks,base64_parts:a.parts,scope:"EXACT_EMITTED_BYTES_MANIFEST_JOIN_PENDING"};
   if(onFile)await onFile(file);
   state.files.push({path:v.path,...pin3(v),chunks:v.chunks});state.active=null;
  }else if(kind==="COMPLETE"){
   need(!state.active,"COMPLETE before file end");need(pinOK(v.manifest)&&pinOK(v.summary)&&pinOK(v.archive),"Invalid COMPLETE pins");
   const m=state.files.find(x=>x.path==="MANIFEST.json"),s=state.files.find(x=>x.path==="RECOVERY_SUMMARY.json");
   need(m&&s&&H.equal(pin3(m),v.manifest)&&H.equal(pin3(s),v.summary),"COMPLETE manifest/summary differs");
   state.complete=v;
  }else{
   state.stopped=v;
  }
 }
 async function feed(part,onFile,final=false){
  need(typeof part==="string"&&part.length<=262144,"Feed at most 262144 UTF16 units per part");
  state.input_chars+=part.length;need(state.input_chars<=100663296,"Input log bound exceeded");
  let cursor=0;for(;;){const nl=part.indexOf("\n",cursor);if(nl<0)break;await line(state.pending+part.slice(cursor,nl),onFile);state.pending="";cursor=nl+1;}
  state.pending+=part.slice(cursor);need(state.pending.length<=65536,"Unterminated log-line bound exceeded");
  if(final&&state.pending!==""){const last=state.pending;state.pending="";await line(last,onFile);}
  return{files:state.files.length,chunks:state.chunks,complete:!!state.complete,stopped:state.stopped,active_path:state.active?.begin.path||null};
 }
 function finish(){need(!state.pending&&!state.active,"Incomplete log/file tail");need(state.complete!==null&&!state.stopped,"Complete recovery evidence was not emitted");return{schema:"P196_RECOVERY02_DECODED_EMISSION_V1",status:"EMITTED_FILE_IDENTITIES_VERIFIED_MANIFEST_RECONCILIATION_PENDING",files:state.files,complete:state.complete,chunks:state.chunks,protocol_bytes:state.protocol_bytes};}
 return{feed,finish,snapshot:()=>state};
}
