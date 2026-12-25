function decodeBase64Lines(raw, expectedSize) {
  const chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const lookup = new Int16Array(128); lookup.fill(-1);
  for (let i=0;i<64;i++) lookup[chars.charCodeAt(i)] = i;
  if (!raw.endsWith("\n")) throw Error("base64 final newline");
  const out=new Uint8Array(expectedSize); let at=0, seenPadding=false;
  for (const line of raw.split("\n").slice(0,-1)) {
    if (!line.length || line.length>65536 || line.length%4) throw Error("base64 line");
    for (let i=0;i<line.length;i+=4) {
      if (seenPadding) throw Error("base64 trailing bytes");
      const c0=line.charCodeAt(i),c1=line.charCodeAt(i+1),c2=line.charCodeAt(i+2),c3=line.charCodeAt(i+3);
      const a=lookup[c0]??-1,b=lookup[c1]??-1;
      if(a<0||b<0)throw Error("base64 alphabet");
      const p2=c2===61,p3=c3===61;
      const c=p2?0:(lookup[c2]??-1),d=p3?0:(lookup[c3]??-1);
      if(c<0||d<0||p2&&!p3||p2&&(b&15)||p3&&!p2&&(c&3))throw Error("base64 padding");
      const v=(a<<18)|(b<<12)|(c<<6)|d;
      for(const shift of p2?[16]:p3?[16,8]:[16,8,0]) { if(at>=out.length)throw Error("base64 bound");out[at++]=(v>>>shift)&255; }
      if(p2||p3)seenPadding=true;
    }
  }
  if(at!==expectedSize)throw Error("base64 size");return out;
}
function crc32Bytes(bytes) {
  let crc=0xffffffff;
  for (const x of bytes) { crc^=x;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0); }
  return (crc^0xffffffff)>>>0;
}
function gunzipExact(bytes, expectedSize) {
  if(bytes.length<18||bytes[0]!==31||bytes[1]!==139||bytes[2]!==8||bytes[3]!==0)throw Error("gzip header");
  if(bytes.slice(4,8).some(x=>x!==0))throw Error("gzip mtime");
  const end=bytes.length-8,out=new Uint8Array(expectedSize);let pos=80,at=0,blocks=0;
  const u32=p=>(bytes[p]|(bytes[p+1]<<8)|(bytes[p+2]<<16)|(bytes[p+3]<<24))>>>0;
  if(u32(end+4)!==expectedSize)throw Error("gzip declared size");
  function bits(n){let v=0;for(let j=0;j<n;j++){if(pos>=end*8)throw Error("deflate eof");v|=((bytes[pos>>>3]>>>(pos&7))&1)<<j;pos++;}return v;}
  function tree(lengths) {
    const count=new Uint16Array(16),next=new Uint32Array(16);let max=0;
    for(const n of lengths){if(n<0||n>15)throw Error("huffman length");if(n){count[n]++;max=Math.max(max,n);}}
    let left=1,code=0;
    for(let n=1;n<=15;n++){left=left*2-count[n];if(left<0)throw Error("oversubscribed huffman");code=(code+count[n-1])<<1;next[n]=code;}
    const tables=Array.from({length:max+1},()=>new Map());
    lengths.forEach((n,sym)=>{if(n){let x=next[n]++,rev=0;for(let j=0;j<n;j++){rev=(rev<<1)|(x&1);x>>>=1;}if(tables[n].has(rev))throw Error("duplicate huffman");tables[n].set(rev,sym);}});
    return {tables,max};
  }
  function symbol(t){let v=0;for(let n=1;n<=t.max;n++){v|=bits(1)<<(n-1);if(t.tables[n].has(v))return t.tables[n].get(v);}throw Error("invalid huffman code");}
  const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  while(!final) {
    if(++blocks>100000)throw Error("block bound");final=bits(1);const kind=bits(2);
    if(kind===0) {
      pos=(pos+7)&~7;const n=bits(16),inverse=bits(16);if((n^65535)!==inverse||at+n>out.length)throw Error("stored block");
      for(let j=0;j<n;j++)out[at++]=bits(8);continue;
    }
    if(kind===3)throw Error("reserved deflate block");
    let lit,dist;
    if(kind===1) {
      lit=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));
      dist=tree(Array(32).fill(5));
    } else {
      const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4;
      if(nl>286)throw Error("dynamic literal count");
      const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);
      for(let j=0;j<nc;j++)cl[order[j]]=bits(3);
      const ct=tree(cl),lens=[];
      while(lens.length<nl+nd) {
        const s=symbol(ct);let value=s,repeat=1;
        if(s===16){if(!lens.length)throw Error("repeat missing predecessor");value=lens[lens.length-1];repeat=bits(2)+3;}
        else if(s===17){value=0;repeat=bits(3)+3;}
        else if(s===18){value=0;repeat=bits(7)+11;}
        else if(s>15)throw Error("invalid code length");
        if(lens.length+repeat>nl+nd)throw Error("code length count");
        for(let j=0;j<repeat;j++)lens.push(value);
      }
      if(lens[256]===0)throw Error("missing end symbol");lit=tree(lens.slice(0,nl));dist=tree(lens.slice(nl));
    }
    while(true) {
      const s=symbol(lit);if(s===256)break;
      if(s<256){if(at>=out.length)throw Error("literal bound");out[at++]=s;continue;}
      if(s<257||s>285)throw Error("reserved length");
      const ix=s-257,n=lengthBase[ix]+bits(lengthExtra[ix]),d=symbol(dist);
      if(d>=30)throw Error("reserved distance");const distance=distBase[d]+bits(distExtra[d]);
      if(distance<1||distance>at||distance>32768||at+n>out.length)throw Error("distance bound");
      for(let j=0;j<n;j++){out[at]=out[at-distance];at++;}
    }
  }
  if(at!==expectedSize||Math.ceil(pos/8)!==end)throw Error("gzip end");
  const crc=crc32Bytes(out);if(crc!==u32(end))throw Error("gzip CRC");
  return {bytes:out,blocks,crc32:crc.toString(16).padStart(8,"0")};
}

function sha256Bytes(input) {
 const bytes=Array.from(input);
 const bits=bytes.length*8;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let s=24;s>=0;s-=8)bytes.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)bytes.push((lo>>>s)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<bytes.length;p+=64){
  const w=new Uint32Array(64);for(let i=0;i<16;i++)w[i]=(bytes[p+4*i]<<24)|(bytes[p+4*i+1]<<16)|(bytes[p+4*i+2]<<8)|bytes[p+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(r(a,7)^r(a,18)^(a>>>3))+w[i-7]+(r(b,17)^r(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const s1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
  const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return H.map(n=>n.toString(16).padStart(8,"0")).join("");
}