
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
function decode64(s){if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid canonical base64");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let acc=0,bits=0,out=[];for(const c of s){if(c==="=")break;acc=(acc<<6)|alphabet.indexOf(c);bits+=6;if(bits>=8){bits-=8;out.push((acc>>>bits)&255);}}return out;}
function decodeUTF8(b){let s="";for(let i=0;i<b.length;){const a=b[i++];let c,n;if(a<128){c=a;n=0;}else if(a>=194&&a<=223){c=a&31;n=1;}else if(a>=224&&a<=239){c=a&15;n=2;}else if(a>=240&&a<=244){c=a&7;n=3;}else throw Error("Bad UTF8");for(let j=0;j<n;j++){const x=b[i++];if(x===undefined||(x&192)!==128)throw Error("Bad continuation");c=(c<<6)|(x&63);}if((n===1&&c<128)||(n===2&&c<2048)||(n===3&&c<65536)||c>1114111||(c>=55296&&c<=57343))throw Error("Invalid scalar");s+=String.fromCodePoint(c);}return s;}
function crc32(b){let c=0xffffffff;for(const x of b){c^=x;for(let k=0;k<8;k++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}

function encode64(data){
 const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<data.length;i+=3){const n=(data[i]<<16)|((data[i+1]||0)<<8)|(data[i+2]||0);out.push(a[(n>>>18)&63]+a[(n>>>12)&63]+(i+1<data.length?a[(n>>>6)&63]:"=")+(i+2<data.length?a[n&63]:"="));}
 return out.join("");
}
function boundedDecode64(s){
 let parts=[];
 for(let i=0;i<s.length;i+=16384)parts=parts.concat(decode64(s.slice(i,i+16384)));
 if(encode64(parts)!==s)throw Error("noncanonical base64");
 return parts;
}
function verifyByteProjection(records,binaryPaths){
 const checks=[],files={};
 const ck=(condition,label)=>{checks.push({label,passed:!!condition});if(!condition)throw Error(label);};
 const ends=records.filter(x=>x.kind==="complete");ck(ends.length===1,"one complete original projection");
 const end=ends[0];const expectedMissing=["r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteen.imported_audit.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteen.official_replay.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteenEleventh.compile.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteenEleventh.imported_audit.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteenEleventh.official_replay.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightSixteenEightyFiveSupport.compile.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightSixteenEightyFiveSupport.imported_audit.log","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightSixteenEightyFiveSupport.official_replay.log","r64-eight16-symbolic-chain-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSixteen.olean","r64-eight16-symbolic-chain-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSixteenEleventh.olean","r64-eight16-symbolic-chain-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSixteenEightyFiveSupport.olean"];
 const expectedPresent=["r64-eight16-symbolic-chain-bootstrap.log","r64-eight16-symbolic-chain-native-export-manifest.json","r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteen.compile.log","r64-eight16-symbolic-chain-native/evidence/run.json","r64-eight16-symbolic-chain-native/lean/Audits/OuterElevenTenEightFourNineSixteen.lean","r64-eight16-symbolic-chain-native/lean/Audits/OuterElevenTenEightFourNineSixteenEleventh.lean","r64-eight16-symbolic-chain-native/lean/Audits/OuterElevenTenEightSixteenEightyFiveSupport.lean","r64-eight16-symbolic-chain-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSixteen.lean","r64-eight16-symbolic-chain-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSixteenEleventh.lean","r64-eight16-symbolic-chain-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSixteenEightyFiveSupport.lean"];
 ck(end.transport_complete===true&&end.all_expected_members_present===false&&JSON.stringify(end.missing_files.map(x=>x.path).sort())===JSON.stringify(expectedMissing.slice().sort())&&end.missing_files.every(x=>x.reason==="absent_from_preserved_original"),"exact eleven original first-target failure absences retained");
 ck(JSON.stringify(end.expected_paths.slice().sort())===JSON.stringify(expectedPresent.concat(expectedMissing).sort()),"exact twenty-one three-target diagnostic paths");
 const rows=records.filter(x=>x.kind==="file"),paths=rows.map(x=>x.path).sort();
 ck(rows.length===10&&new Set(paths).size===rows.length,"ten unique original first-target failure file identities");
 ck(JSON.stringify(paths)===JSON.stringify(expectedPresent.slice().sort())&&JSON.stringify(paths)===JSON.stringify(end.files.map(x=>x.path).sort()),"exact ten present original files and terminal census agree");
 ck(rows.reduce((n,x)=>n+x.bytes,0)<=16777216,"total original projection bound");
 for(const row of rows){
  ck(Number.isInteger(row.bytes)&&row.bytes>=0&&row.bytes<=16777216,"bounded whole member "+row.path);
  ck(row.chunks===Math.max(1,Math.ceil(row.bytes/24576)),"exact chunk count declaration "+row.path);
  const chunks=records.filter(x=>x.kind==="chunk"&&x.path===row.path);
  ck(chunks.length===row.chunks,"all chunks present "+row.path);
  const buffer=new Uint8Array(row.bytes);let offset=0;
  for(let i=0;i<chunks.length;i++){
   const c=chunks[i],data=boundedDecode64(c.base64);
   ck(c.index===i&&c.offset===offset,"chunk ordered coverage "+row.path+" "+i);
   ck(data.length===c.bytes&&data.length===Math.min(24576,row.bytes-offset),"exact chunk extent "+row.path+" "+i);
   ck(sha256bytes(data)===c.sha256,"chunk SHA256 "+row.path+" "+i);
   buffer.set(data,offset);offset+=data.length;
  }
  const bytes=Array.from(buffer);
  ck(offset===row.bytes&&sha256bytes(bytes)===row.sha256,"whole original SHA256 "+row.path);
  ck(crc32(bytes)===row.crc32,"whole original ZIP CRC32 "+row.path);
  ck(end.files.some(x=>x.path===row.path&&x.bytes===row.bytes&&x.sha256===row.sha256&&x.chunks===row.chunks&&x.crc32===row.crc32&&x.original_zip_mode===row.original_zip_mode),"original terminal metadata "+row.path);
  const git=sha1bytes(utf8("blob "+bytes.length+"\0").concat(bytes));
  const identity={bytes:bytes.length,sha256:row.sha256,git_blob_sha1:git,mode:"100644",original_zip_mode:row.original_zip_mode,crc32:row.crc32};
  if(binaryPaths.includes(row.path)){
   ck(chunks.slice(0,-1).every(c=>!c.base64.includes("=")),"binary chunks join without interior padding");
   const base64=chunks.map(c=>c.base64).join("");
   ck(base64.length===4*Math.ceil(bytes.length/3),"whole binary base64 length");
   files[row.path]={base64,identity,binary:true};
  }else{
   const body=decodeUTF8(bytes),roundtrip=utf8(body);
   ck(roundtrip.length===bytes.length&&sha256bytes(roundtrip)===row.sha256,"exact UTF8 roundtrip "+row.path);
   files[row.path]={body,identity,binary:false};
  }
 }
 ck(records.filter(x=>x.kind==="chunk").every(x=>files[x.path]),"no orphan original chunks");
 ck(binaryPaths.length===0&&Object.values(files).every(p=>p.binary===false),"no original binary object after failed compile");
 return{files,checks,terminal:end};
}
