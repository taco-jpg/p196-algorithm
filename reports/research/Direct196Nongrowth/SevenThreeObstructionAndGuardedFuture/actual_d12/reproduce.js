
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

async function reproduce(fetchRaw){
 const pin=raw=>{const b=utf8(raw);return{git_blob:gitBlob(b),bytes:b.length,sha256:sha256(b)};};
 const read=async p=>{const raw=await fetchRaw(p.git_blob),q=pin(raw);for(const k of["git_blob","bytes","sha256"])if(q[k]!==p[k])throw Error("whole identity "+p.git_blob+" "+k);return raw;};
 const manifest=JSON.parse(await read(AUTHOR_INPUT)),bm=JSON.parse(await read(manifest.buildInput));
 const parts=[];for(const p of bm.parts)parts.push(await read(p));
 const rawI=parts.join("");for(const k of["git_blob","bytes","sha256"])if(pin(rawI)[k]!==bm.whole[k])throw Error("whole build input "+k);
 const I=JSON.parse(rawI),outputs={};for(const[k,p]of Object.entries(manifest.outputs))outputs[k]={raw:await read(p),pin:{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}};
 const A={build_input:I,outputs};for(const k of["git_blob","bytes","sha256"])if(pin(JSON.stringify(A))[k]!==manifest.assembledInput[k])throw Error("assembled author input "+k);
 const bc=await read(BUILDER),build=()=>new Function(bc+";return build;")()(I),b1=build(),b2=build();if(JSON.stringify(b1)!==JSON.stringify(b2)||JSON.stringify(b1)!==JSON.stringify(outputs))throw Error("whole build/output mismatch");
 const code=await read(CHECKER),execute=()=>new Function(code+";return check;")()(A),r1=JSON.stringify(execute(),null,2)+"\n",r2=JSON.stringify(execute(),null,2)+"\n";
 if(r1!==r2)throw Error("whole reports differ");for(const k of["git_blob","bytes","sha256"])if(pin(r1)[k]!==REPORT[k])throw Error("expected report "+k);if(await read(REPORT)!==r1)throw Error("saved report mismatch");
 return{report:JSON.parse(r1),twoWholeReportsExact:true,twoWholeBuildsExact:true,adapterNative:0};
}
const AUTHOR_INPUT={"git_blob":"a53852a391527f90b9ef5c2b35a79192d978b7d4","bytes":2724,"sha256":"2e21c5264a623af580464c901c096e7eede0d72c1c4abb187f64fe259cb267a0","genuine_create":true,"full_readback":false,"readback_status":"PENDING_KNOWN_GITHUB_403_RATE_LIMIT"};

const BUILDER={"git_blob":"b99b66644d59be1ff90f0d82b9f5f4c26a1f7472","bytes":3594,"sha256":"b1094617948b87a30760e9bdd27f954934997bb7326ed501708a10e8dd353481","genuine_create":true,"full_readback":false,"reason":"create returned matching SHA; publisher GET comparison failed before storing final pin"};

const CHECKER={"git_blob":"f39fc4d69e77051c64930a63e7998f096cae0f95","bytes":13152,"sha256":"4823b1a65c7db13f69e646955c9d67d24c1ef35afb13be55c7c529db8503013b","genuine_create":true,"full_readback":false,"readback_status":"PENDING_KNOWN_GITHUB_403_RATE_LIMIT"};

const REPORT={"git_blob":"cfe9f146ab429c0c5c5f9b3f2c4aad6ee72d38c3","bytes":26292,"sha256":"1f445a6240c875e646af1b736665def4dc3302d4a6a366843470a8d4a232aae2","genuine_create":true,"full_readback":false,"readback_status":"PENDING_KNOWN_GITHUB_403_RATE_LIMIT"};
