function utf8Bytes(s) {
  const out = [];
  for (const p of s) {
    const c = p.codePointAt(0);
    if (c >= 0xD800 && c <= 0xDFFF) throw Error('Unpaired surrogate');
    if (c < 128) out.push(c);
    else if (c < 2048) out.push(192 | (c >> 6), 128 | (c & 63));
    else if (c < 65536) out.push(224 | (c >> 12), 128 | ((c >> 6) & 63), 128 | (c & 63));
    else out.push(240 | (c >> 18), 128 | ((c >> 12) & 63), 128 | ((c >> 6) & 63), 128 | (c & 63));
  }
  return Uint8Array.from(out);
}
function paddedWords(input) {
  const n = input.length, size = Math.ceil((n + 9) / 64) * 16;
  const w = new Uint32Array(size);
  for (let i = 0; i < n; i++) w[i >>> 2] |= input[i] << (24 - 8 * (i & 3));
  w[n >>> 2] |= 128 << (24 - 8 * (n & 3));
  w[size - 2] = Math.floor(n / 536870912);
  w[size - 1] = (n * 8) >>> 0;
  return w;
}
function sha256Metadata(input) {
  const K = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], data = paddedWords(input), w = new Uint32Array(64);
  const r = (x,n) => (x >>> n) | (x << (32-n));
  for (let off=0;off<data.length;off+=16) {
    w.set(data.subarray(off,off+16));
    for(let i=16;i<64;i++) { const x=w[i-15],y=w[i-2]; w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0; }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++) { const t=(z+(r(e,6)^r(e,11)^r(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0, u=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0; z=g;g=f;f=e;e=(d+t)>>>0;d=c;c=b;b=a;a=(t+u)>>>0; }
    [a,b,c,d,e,f,g,z].forEach((x,i)=>h[i]=(h[i]+x)>>>0);
  }
  return h.map(x=>x.toString(16).padStart(8,'0')).join('');
}
function sha1Metadata(input) {
  const data=paddedWords(input),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=16) {
    w.set(data.subarray(off,off+16));
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let[a,b,c,d,e]=h;
    for(let i=0;i<80;i++){ const f=i<20?(b&c)|((~b)&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t; }
    [a,b,c,d,e].forEach((x,i)=>h[i]=(h[i]+x)>>>0);
  }
  return h.map(x=>x.toString(16).padStart(8,'0')).join('');
}
function identifyRaw(raw) {
  const bytes=utf8Bytes(raw),head=utf8Bytes('blob '+bytes.length+'\0'),all=new Uint8Array(head.length+bytes.length);all.set(head);all.set(bytes,head.length);
  return {sha256:sha256Metadata(bytes),bytes:bytes.length,git_blob:sha1Metadata(all)};
}
function jsonRaw(v){return JSON.stringify(v,null,2)+'\n';}
return {utf8Bytes,sha256Metadata,sha1Metadata,identifyRaw,jsonRaw};
