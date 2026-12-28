function originalObjectByteDecoder(){
  function fail(message){throw Error(message);}
  function b64(text){
    const s=text.replace(/\s/g,"");
    if(s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))fail("base64 shape");
    const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    const map=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)map[alphabet.charCodeAt(i)]=i;
    const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
    const out=new Uint8Array(s.length/4*3-pad);let p=0;
    for(let i=0;i<s.length;i+=4){
      const a=map[s.charCodeAt(i)],b=map[s.charCodeAt(i+1)],c=s[i+2]==="="?0:map[s.charCodeAt(i+2)],d=s[i+3]==="="?0:map[s.charCodeAt(i+3)];
      if(a<0||b<0||c<0||d<0)fail("base64 digit");
      const n=(a<<18)|(b<<12)|(c<<6)|d;
      if(p<out.length)out[p++]=n>>>16;
      if(p<out.length)out[p++]=n>>>8;
      if(p<out.length)out[p++]=n;
    }
    return out;
  }
  const crcTable=new Uint32Array(256);
  for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=(c&1)?0xedb88320^(c>>>1):c>>>1;crcTable[n]=c>>>0;}
  function crc32(a){let c=0xffffffff;for(let i=0;i<a.length;i++)c=crcTable[(c^a[i])&255]^(c>>>8);return(c^0xffffffff)>>>0;}
  function u32(a,p){return(a[p]|a[p+1]<<8|a[p+2]<<16|a[p+3]<<24)>>>0;}
  function gunzip(a,expected){
    if(a.length<18||a[0]!==31||a[1]!==139||a[2]!==8||a[3]!==0)fail("gzip header");
    if(!Number.isInteger(expected)||expected<=0||expected>33554432)fail("object bound");
    if(u32(a,a.length-4)!==(expected>>>0))fail("gzip length trailer");
    const end=a.length-8;let pos=10,buf=0,bits=0,used=0,ops=0;
    const out=new Uint8Array(expected);
    function read(n){while(bits<n){if(pos>=end)fail("truncated deflate");buf|=a[pos++]<<bits;bits+=8;}const v=buf&((1<<n)-1);buf>>>=n;bits-=n;return v;}
    function huffman(lengths){
      const counts=new Uint16Array(16);for(const n of lengths){if(n<0||n>15)fail("code length");counts[n]++;}
      counts[0]=0;const next=new Uint16Array(16);let code=0,left=1;
      for(let n=1;n<=15;n++){left=left*2-counts[n];if(left<0)fail("oversubscribed tree");code=(code+counts[n-1])<<1;next[n]=code;}
      const tables=Array.from({length:16},()=>new Map());
      for(let symbol=0;symbol<lengths.length;symbol++){const n=lengths[symbol];if(!n)continue;let k=next[n]++,reversed=0;for(let j=0;j<n;j++){reversed=(reversed<<1)|(k&1);k>>>=1;}tables[n].set(reversed,symbol);}
      return tables;
    }
    function symbol(tree){let code=0;for(let n=1;n<=15;n++){code|=read(1)<<(n-1);const v=tree[n].get(code);if(v!==undefined)return v;}fail("invalid Huffman symbol");}
    const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
    const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
    const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
    const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
    let final=0;
    do{
      final=read(1);const kind=read(2);
      if(kind===0){bits=0;buf=0;const len=read(16),inv=read(16);if((len^inv)!==65535||used+len>expected)fail("stored block");for(let i=0;i<len;i++)out[used++]=read(8);continue;}
      if(kind===3)fail("reserved block");
      let lit,dist;
      if(kind===1){const l=new Array(288).fill(0);for(let i=0;i<288;i++)l[i]=i<144?8:i<256?9:i<280?7:8;lit=huffman(l);dist=huffman(new Array(32).fill(5));}
      else{
        const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;
        const proper=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
        const cl=new Array(19).fill(0);for(let i=0;i<nc;i++)cl[proper[i]]=read(3);
        const ct=huffman(cl),lengths=[];
        while(lengths.length<nl+nd){const v=symbol(ct);if(v<16)lengths.push(v);else{let repeat,value;if(v===16){if(!lengths.length)fail("repeat without previous");repeat=read(2)+3;value=lengths[lengths.length-1];}else if(v===17){repeat=read(3)+3;value=0;}else if(v===18){repeat=read(7)+11;value=0;}else fail("length code");if(lengths.length+repeat>nl+nd)fail("length overflow");for(let j=0;j<repeat;j++)lengths.push(value);}}
        if(!lengths[256])fail("missing end code");lit=huffman(lengths.slice(0,nl));dist=huffman(lengths.slice(nl));
      }
      for(;;){if(++ops>100000000)fail("operation cap");const v=symbol(lit);if(v<256){if(used>=expected)fail("output overflow");out[used++]=v;}else if(v===256)break;else{if(v<257||v>285)fail("length symbol");const n=lb[v-257]+read(le[v-257]),d=symbol(dist);if(d>=30)fail("distance symbol");const back=db[d]+read(de[d]);if(back>used||used+n>expected)fail("copy bound");for(let j=0;j<n;j++){out[used]=out[used-back];used++;}}}
    }while(!final);
    if(used!==expected||pos!==end)fail("deflate extent");
    const crc=crc32(out);if(crc!==u32(a,a.length-8))fail("gzip CRC");
    return{bytes:out,crc32:crc.toString(16).padStart(8,"0"),compressed_bytes:a.length,deflate_symbols:ops};
  }
  return{base64:b64,gunzip,crc32};
}
function sha256Bytes(data){const unused=0,rotr=(x,n)=>(x>>>n)|(x<<(32-n));const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const len=data.length,words=[],n=((len+9+63)>>6)*16;for(let i=0;i<len;i++)words[i>>2]=(words[i>>2]||0)|(data[i]<<(24-(i%4)*8));words[len>>2]=(words[len>>2]||0)|(0x80<<(24-(len%4)*8));for(let i=0;i<n;i++)words[i]=words[i]||0;words[n-2]=Math.floor(len/0x20000000);words[n-1]=(len*8)>>>0;for(let off=0;off<n;off+=16){const w=words.slice(off,off+16);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=rotr(x,7)^rotr(x,18)^(x>>>3),s1=rotr(y,17)^rotr(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+k[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
