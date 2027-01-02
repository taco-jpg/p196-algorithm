function utf8Bytes(s) {
  const out=[];
  for (const ch of s) {
    let c=ch.codePointAt(0);
    if(c>=0xd800&&c<=0xdfff)c=0xfffd;
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>>12),0x80|((c>>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>>18),0x80|((c>>>12)&63),0x80|((c>>>6)&63),0x80|(c&63));
  }
  return out;
}
function paddedHashBytes(input) {
  const a=input.slice(),bits=input.length*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;
  a.push(128);
  while(a.length%64!==56)a.push(0);
  a.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,
    (lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  return a;
}
function sha256Bytes(input) {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const data=paddedHashBytes(input),rr=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Array(64);
  for(let off=0;off<data.length;off+=64){
    for(let i=0;i<16;i++){const j=off+4*i;w[i]=((data[j]<<24)|(data[j+1]<<16)|(data[j+2]<<8)|data[j+3])>>>0;}
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=rr(x,7)^rr(x,18)^(x>>>3),s1=rr(y,17)^rr(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){const S1=rr(e,6)^rr(e,11)^rr(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=rr(a,2)^rr(a,13)^rr(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
    [a,b,c,d,e,f,g,h].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function sha1Bytes(input) {
  const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],data=paddedHashBytes(input),rl=(x,n)=>(x<<n)|(x>>>(32-n)),w=new Array(80);
  for(let off=0;off<data.length;off+=64){
    for(let i=0;i<16;i++){const j=off+4*i;w[i]=((data[j]<<24)|(data[j+1]<<16)|(data[j+2]<<8)|data[j+3])>>>0;}
    for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let[a,b,c,d,e]=H;
    for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rl(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rl(b,30)>>>0;b=a;a=t;}
    [a,b,c,d,e].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function fileIdentity(s){const b=utf8Bytes(s);return {bytes:b.length,sha256:sha256Bytes(b)};}
function gitBlobSha(s){const b=utf8Bytes(s);return sha1Bytes(utf8Bytes("blob "+b.length+"\0").concat(b));}

function utf8Buffer(s){
 let n=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=0xd800&&c<=0xdfff)c=0xfffd;n+=c<128?1:c<2048?2:c<65536?3:4;}
 const out=new Uint8Array(n);let i=0;
 for(const ch of s){let c=ch.codePointAt(0);if(c>=0xd800&&c<=0xdfff)c=0xfffd;
 if(c<128)out[i++]=c;else if(c<2048){out[i++]=192|(c>>>6);out[i++]=128|(c&63);}
 else if(c<65536){out[i++]=224|(c>>>12);out[i++]=128|((c>>>6)&63);out[i++]=128|(c&63);}
 else{out[i++]=240|(c>>>18);out[i++]=128|((c>>>12)&63);out[i++]=128|((c>>>6)&63);out[i++]=128|(c&63);}}
 return out;
}
function paddedHashBytes(input){
 const n=Math.ceil((input.length+9)/64)*64,a=new Uint8Array(n);a.set(input);a[input.length]=128;
 const bits=input.length*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;
 a.set([(hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255],n-8);return a;
}
function lowMemoryTextIdentity(s){
 const b=utf8Buffer(s),p=utf8Buffer("blob "+b.length+"\0"),g=new Uint8Array(p.length+b.length);g.set(p);g.set(b,p.length);
 return{bytes:b.length,sha256:sha256Bytes(b),git_blob:sha1Bytes(g)};
}
