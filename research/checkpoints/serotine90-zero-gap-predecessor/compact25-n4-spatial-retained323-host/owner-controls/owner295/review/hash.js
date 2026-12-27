function utf8(s){const b=[];for(const ch of s){const x=ch.codePointAt(0);if(x<128)b.push(x);else if(x<2048)b.push(192|(x>>6),128|(x&63));else if(x<65536)b.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else b.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return b;}
function sha256(s){const b=utf8(s),len=b.length*8;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(len/4294967296),lo=len>>>0;for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
for(let off=0;off<b.length;off+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((r(x,7)^r(x,18)^(x>>>3))+w[i-16]+(r(y,17)^r(y,19)^(y>>>10))+w[i-7])>>>0;}
let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t1=(j+(r(f,6)^r(f,11)^r(f,25))+((f&g)^((~f)&h))+K[i]+w[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}const v=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;}
return H.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha1(s){
 const b=utf8(s), len=b.length*8; b.push(128); while(b.length%64!==56)b.push(0);
 const hi=Math.floor(len/4294967296),lo=len>>>0;
 for(let j=3;j>=0;j--)b.push((hi>>>(8*j))&255);
 for(let j=3;j>=0;j--)b.push((lo>>>(8*j))&255);
 const h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
 const rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let k=0;k<b.length;k+=64){
  const w=new Array(80);
  for(let i=0;i<16;i++)w[i]=(b[k+4*i]<<24)|(b[k+4*i+1]<<16)|(b[k+4*i+2]<<8)|b[k+4*i+3];
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[a,c,d,e,f]=h;
  for(let i=0;i<80;i++){
   let q,t;if(i<20){q=(c&d)|((~c)&e);t=0x5a827999;}
   else if(i<40){q=c^d^e;t=0x6ed9eba1;}
   else if(i<60){q=(c&d)|(c&e)|(d&e);t=0x8f1bbcdc;}
   else{q=c^d^e;t=0xca62c1d6;}
   const z=(rol(a,5)+q+f+t+w[i])>>>0;f=e;e=d;d=rol(c,30);c=a;a=z;
  }
  const v=[a,c,d,e,f];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])>>>0;
 }
 return h.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function fileIdentity(s){return {bytes:utf8(s).length,sha256:sha256(s),git_blob:sha1("blob "+utf8(s).length+"\0"+s)};}
