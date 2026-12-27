function createIntegrityHelper() {
  const utf8 = text => {
    let length=0;
    for(const ch of text){const n=ch.codePointAt(0);length+=n<0x80?1:n<0x800?2:n<0x10000?3:4;}
    const out=new Uint8Array(length);let i=0;
    for(const ch of text){
      let n=ch.codePointAt(0);if(n>=0xD800&&n<=0xDFFF)n=0xFFFD;
      if(n<0x80)out[i++]=n;
      else if(n<0x800){out[i++]=0xC0|(n>>>6);out[i++]=0x80|(n&63);}
      else if(n<0x10000){out[i++]=0xE0|(n>>>12);out[i++]=0x80|((n>>>6)&63);out[i++]=0x80|(n&63);}
      else{out[i++]=0xF0|(n>>>18);out[i++]=0x80|((n>>>12)&63);out[i++]=0x80|((n>>>6)&63);out[i++]=0x80|(n&63);}
    }
    return out;
  };
  const padded = bytes => {
    const n=bytes.length,length=Math.ceil((n+9)/64)*64,a=new Uint8Array(length);
    a.set(bytes);a[n]=128;
    const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;
    for(let j=0;j<4;j++)a[length-8+j]=(hi>>>(24-8*j))&255;
    for(let j=0;j<4;j++)a[length-4+j]=(lo>>>(24-8*j))&255;
    return a;
  };
  const hex = x => (x>>>0).toString(16).padStart(8,"0");
  const rol = (x,n)=>(x<<n)|(x>>>(32-n));
  const ror = (x,n)=>(x>>>n)|(x<<(32-n));
  function sha1Bytes(bytes) {
    const a=padded(bytes), h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
    for(let p=0;p<a.length;p+=64){
      const w=new Array(80);
      for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];
      for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);
      let [x0,x1,x2,x3,x4]=h;
      for(let j=0;j<80;j++){
        const f=j<20?((x1&x2)|(~x1&x3)):j<40?(x1^x2^x3):j<60?((x1&x2)|(x1&x3)|(x2&x3)):(x1^x2^x3);
        const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;
        const t=(rol(x0,5)+f+x4+k+w[j])|0;
        x4=x3;x3=x2;x2=rol(x1,30);x1=x0;x0=t;
      }
      const v=[x0,x1,x2,x3,x4];
      for(let j=0;j<5;j++)h[j]=(h[j]+v[j])|0;
    }
    return h.map(hex).join("");
  }
  function sha256Bytes(bytes) {
    const ks=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
    const a=padded(bytes),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    for(let p=0;p<a.length;p+=64){
      const w=new Array(64);
      for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];
      for(let j=16;j<64;j++){
        const x=w[j-15],y=w[j-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);
        w[j]=(w[j-16]+s0+w[j-7]+s1)|0;
      }
      let [x0,x1,x2,x3,x4,x5,x6,x7]=h;
      for(let j=0;j<64;j++){
        const s1=ror(x4,6)^ror(x4,11)^ror(x4,25),ch=(x4&x5)^(~x4&x6);
        const t1=(x7+s1+ch+ks[j]+w[j])|0;
        const s0=ror(x0,2)^ror(x0,13)^ror(x0,22),maj=(x0&x1)^(x0&x2)^(x1&x2),t2=(s0+maj)|0;
        x7=x6;x6=x5;x5=x4;x4=(x3+t1)|0;x3=x2;x2=x1;x1=x0;x0=(t1+t2)|0;
      }
      const v=[x0,x1,x2,x3,x4,x5,x6,x7];
      for(let j=0;j<8;j++)h[j]=(h[j]+v[j])|0;
    }
    return h.map(hex).join("");
  }
  function pin(text) {
    const bytes=utf8(text),header=utf8("blob "+bytes.length+"\0"),withHeader=new Uint8Array(header.length+bytes.length);
    withHeader.set(header);withHeader.set(bytes,header.length);
    return {git_blob:sha1Bytes(withHeader),bytes:bytes.length,sha256:sha256Bytes(bytes)};
  }
  return {utf8,sha1Bytes,sha256Bytes,pin};
}
