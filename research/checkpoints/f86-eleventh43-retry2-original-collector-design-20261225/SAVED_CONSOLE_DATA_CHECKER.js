
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}
function verifySavedR2Projection(log, savedText) {
 const checks=[],ck=(n,p)=>{checks.push({check:n,passed:!!p});if(!p)throw Error(n);};
 const frames=log.split("\n").map(l=>l.match(/^\ufeff?\d{4}-\d{2}-\d{2}T[0-9:.]+Z P196_EVIDENCE_JSON (\{.*\})$/)).filter(Boolean).map(m=>JSON.parse(m[1]));
 const rows=frames.filter(x=>x.kind==="file"),chunks=frames.filter(x=>x.kind==="chunk"),ends=frames.filter(x=>x.kind==="complete");
 ck("exact current frame census",frames.length===147&&rows.length===9&&chunks.length===137&&ends.length===1&&frames.at(-1)===ends[0]);
 ck("distinct original selected members",new Set(rows.map(r=>r.path)).size===9);
 const identities=[];
 for(const row of rows){
  const parts=chunks.filter(x=>x.path===row.path);ck("exact chunk count "+row.path,parts.length===row.chunks&&row.chunks===Math.max(1,Math.ceil(row.bytes/24576)));
  const bytes=[];let offset=0;
  for(let i=0;i<parts.length;i++){
   const p=parts[i],d=decodeCanonicalBase64(p.base64);
   ck("exact chunk extent "+row.path+" "+i,p.index===i&&p.offset===offset&&d.length===p.bytes&&d.length===Math.min(24576,row.bytes-offset));
   ck("exact chunk SHA "+row.path+" "+i,sha256(d)===p.sha256);
   for(const b of d)bytes.push(b);offset+=d.length;
  }
  const pin={bytes:bytes.length,sha256:sha256(bytes),git_blob_sha1:sha1(utf8("blob "+bytes.length+"\0").concat(bytes)),crc32:crc32(bytes),original_zip_mode:row.original_zip_mode,chunks:row.chunks,path:row.path};
  ck("complete selected bytes hash CRC mode "+row.path,pin.bytes===row.bytes&&pin.sha256===row.sha256&&pin.crc32===row.crc32&&row.original_zip_mode===420);
  if(row.path.endsWith(".olean"))ck("exact original object decoded from saved log",pin.bytes===2818176&&pin.sha256==="1d977dd0906bbb2c2635ebfed096ce875222b129c3bc331bd9b5abc369d8b55a"&&pin.git_blob_sha1==="79074d2332667e534c8d45304dbb251188c78acc");
  else {ck("text member actually supplied including empty replay "+row.path,Object.prototype.hasOwnProperty.call(savedText,row.path));const a=utf8(savedText[row.path]);ck("whole selected text equals saved Git bytes "+row.path,a.length===bytes.length&&a.every((b,i)=>b===bytes[i]));}
  identities.push(pin);
 }
 const end=ends[0];
 ck("successful complete original projection",end.transport_complete===true&&end.all_expected_members_present===true&&end.recorded_job_status==="success"&&end.missing_files.length===0&&end.expected_paths.length===9&&new Set(end.expected_paths).size===9);
 ck("complete paths equal selected paths",JSON.stringify([...end.expected_paths].sort())===JSON.stringify(rows.map(r=>r.path).sort()));
 ck("completion identity entries exact",JSON.stringify(end.files)===JSON.stringify(rows.map(({kind,...r})=>r)));
 ck("original inner pin",end.original_inner_archive.bytes===17631486&&end.original_inner_archive.sha256==="9c68bc086fd54632d19c5f84a4149c5f8f68691aa4a8d3632ce7fc576f5857db");
 ck("root projection is not native admission",end.native_acceptance_claimed===false&&end.projected_partial_objects_are_not_accepted===true);
 ck("zero new projection/native/network activity",["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"].every(k=>end[k]===0));
 ck("no orphan chunk",chunks.every(c=>rows.some(r=>r.path===c.path)));
 return {schema:1,status:"PASS_SAVED_R2_CONSOLE_RECOVERY_DATA",check_count:checks.length,all_pass:checks.every(x=>x.passed),checks,rows:identities,completion:end,original_endpoint_calls:0,new_Lean_checker_controller_helper_model_processes:0,qualification:"This checks already-saved Git console and selected bytes after a tool-store reset. It is not a new original acquisition or whole-ZIP verification. The earlier166-check unpublished result was lost; its count remains a historical observation only."};
}