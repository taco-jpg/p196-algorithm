function sha1Bytes(input) {
  const b=Uint8Array.from(input), n=b.length;
  const padded=new Uint8Array(Math.ceil((n+9)/64)*64);
  padded.set(b); padded[n]=128;
  const bits=BigInt(n)*8n;
  for(let i=0;i<8;i++) padded[padded.length-1-i]=Number((bits>>BigInt(8*i))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(v,n)=>(v<<n)|(v>>>(32-n)),w=new Uint32Array(80);
  for(let k=0;k<padded.length;k+=64){
    for(let i=0;i<16;i++)w[i]=((padded[k+i*4]<<24)|(padded[k+i*4+1]<<16)|(padded[k+i*4+2]<<8)|padded[k+i*4+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b1=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,t;
      if(i<20){f=(b1&c)|((~b1)&d);t=0x5a827999;}
      else if(i<40){f=b1^c^d;t=0x6ed9eba1;}
      else if(i<60){f=(b1&c)|(b1&d)|(c&d);t=0x8f1bbcdc;}
      else{f=b1^c^d;t=0xca62c1d6;}
      const q=(rol(a,5)+f+e+t+w[i])>>>0;
      e=d;d=c;c=rol(b1,30)>>>0;b1=a;a=q;
    }
    h0=(h0+a)>>>0;h1=(h1+b1)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobSha1Bytes(bytes) {
 const header=Array.from("blob "+bytes.length+"\0",c=>c.charCodeAt(0)),input=new Uint8Array(header.length+bytes.length);
 input.set(header);input.set(bytes,header.length);return sha1Bytes(input);
}
