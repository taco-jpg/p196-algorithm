function hashLibrary(){const h=(() => {
const utf8 = s => {let size=0;for(const ch of s){const n=ch.codePointAt(0);size+=n<128?1:n<2048?2:n<65536?3:4;}const a=new Uint8Array(size);let i=0;for(const ch of s){const n=ch.codePointAt(0);if(n<128)a[i++]=n;else if(n<2048){a[i++]=192|(n>>>6);a[i++]=128|(n&63);}else if(n<65536){a[i++]=224|(n>>>12);a[i++]=128|((n>>>6)&63);a[i++]=128|(n&63);}else{a[i++]=240|(n>>>18);a[i++]=128|((n>>>12)&63);a[i++]=128|((n>>>6)&63);a[i++]=128|(n&63);}}return a;};
const sha256 = input => {const a=typeof input==='string'?utf8(input):(typeof input.length==='number'?input:Uint8Array.from(input)),n=a.length,total=Math.ceil((n+9)/64)*64;
const hi=Math.floor(n/536870912),lo=(n*8)>>>0,byte=i=>i<n?a[i]:i===n?128:i<total-8?0:i<total-4?(hi>>>(8*(total-5-i)))&255:(lo>>>(8*(total-1-i)))&255;
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
const w=new Int32Array(64);for(let off=0;off<total;off+=64){for(let i=0;i<16;i++)w[i]=(byte(off+4*i)<<24)|(byte(off+4*i+1)<<16)|(byte(off+4*i+2)<<8)|byte(off+4*i+3);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))|0;}let [b,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t1=(j+(r(f,6)^r(f,11)^r(f,25))+((f&g)^((~f)&h))+K[i]+w[i])|0;const t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))|0;j=h;h=g;g=f;f=(e+t1)|0;e=d;d=c;c=b;b=(t1+t2)|0;}for(const [i,v]of[b,c,d,e,f,g,h,j].entries())H[i]=(H[i]+v)|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,'0')).join('');};
const sha1=input=>{const a=typeof input==='string'?utf8(input):(typeof input.length==='number'?input:Uint8Array.from(input)),n=a.length,total=Math.ceil((n+9)/64)*64;const hi=Math.floor(n/536870912),lo=(n*8)>>>0,byte=i=>i<n?a[i]:i===n?128:i<total-8?0:i<total-4?(hi>>>(8*(total-5-i)))&255:(lo>>>(8*(total-1-i)))&255;let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,n)=>(x<<n)|(x>>>(32-n));const w=new Int32Array(80);for(let off=0;off<total;off+=64){for(let i=0;i<16;i++)w[i]=(byte(off+4*i)<<24)|(byte(off+4*i+1)<<16)|(byte(off+4*i+2)<<8)|byte(off+4*i+3);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[b,c,d,e,f]=H;for(let i=0;i<80;i++){const q=i<20?(c&d)|(~c&e):i<40?c^d^e:i<60?(c&d)|(c&e)|(d&e):c^d^e,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(b,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=b;b=t;}H=H.map((x,i)=>(x+[b,c,d,e,f][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,'0')).join('');};
return {utf8,sha256,sha1};
})();h.gitBlob=s=>{const b=h.utf8(s),p=h.utf8('blob '+b.length+'\0'),a=new Uint8Array(p.length+b.length);a.set(p);a.set(b,p.length);return h.sha1(a);};return h;}
function readinessStringIntegrityCache(base) {
 const maxEntries=512,maxBytes=32*1024*1024,cache=new Map();
 const metrics={schema:"manager257-readiness-string-cache-v1",max_entries:maxEntries,max_utf8_bytes:maxBytes,entries:0,retained_utf8_bytes:0,peak_entries:0,peak_retained_utf8_bytes:0,hits:0,misses:0,hit_utf8_bytes:0,computed_utf8_bytes:0,evictions:0};
 function stringIntegrity(s){
  if(typeof s!=="string")throw Error("Exact immutable string required for readiness integrity cache");
  const old=cache.get(s);
  if(old!==undefined){cache.delete(s);cache.set(s,old);metrics.hits++;metrics.hit_utf8_bytes+=old.bytes;return old;}
  const bytes=base.utf8(s),value=Object.freeze({bytes:bytes.length,sha256:base.sha256(bytes)});
  metrics.misses++;metrics.computed_utf8_bytes+=bytes.length;
  if(value.bytes<=maxBytes){
   while(cache.size>=maxEntries||metrics.retained_utf8_bytes+value.bytes>maxBytes){
    const key=cache.keys().next().value,prior=cache.get(key);cache.delete(key);metrics.retained_utf8_bytes-=prior.bytes;metrics.evictions++;
   }
   cache.set(s,value);metrics.retained_utf8_bytes+=value.bytes;metrics.entries=cache.size;
   metrics.peak_entries=Math.max(metrics.peak_entries,cache.size);metrics.peak_retained_utf8_bytes=Math.max(metrics.peak_retained_utf8_bytes,metrics.retained_utf8_bytes);
  }
  return value;
 }
 return {...base,stringIntegrity,cacheReceipt:()=>({...metrics}),clearCache:()=>{cache.clear();metrics.entries=0;metrics.retained_utf8_bytes=0;}};
}
