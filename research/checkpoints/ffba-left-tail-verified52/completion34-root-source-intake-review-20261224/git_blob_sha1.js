function gitBlobSha1(text) {
 const encoded=encodeURIComponent(text), data=[];
 for(let i=0;i<encoded.length;i++){if(encoded[i]==="%"){data.push(parseInt(encoded.slice(i+1,i+3),16));i+=2;}else data.push(encoded.charCodeAt(i));}
 const prefix="blob "+data.length+"\0", bytes=Array.from(prefix,c=>c.charCodeAt(0)).concat(data),bitLength=bytes.length*8;
 bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const high=Math.floor(bitLength/4294967296),low=bitLength>>>0;
 for(let s=24;s>=0;s-=8)bytes.push((high>>>s)&255);
 for(let s=24;s>=0;s-=8)bytes.push((low>>>s)&255);
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 for(let start=0;start<bytes.length;start+=64){const w=new Array(80);for(let j=0;j<16;j++){const o=start+4*j;w[j]=(bytes[o]<<24)|(bytes[o+1]<<16)|(bytes[o+2]<<8)|bytes[o+3];}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){let v,k;if(j<20){v=(b&c)|((~b)&d);k=0x5a827999;}else if(j<40){v=b^c^d;k=0x6ed9eba1;}else if(j<60){v=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{v=b^c^d;k=0xca62c1d6;}const next=(rot(a,5)+v+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=next;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}
 return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
