function canonicalBase64Bytes(s) {
 const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/', out=[];
 if(typeof s!=='string'||s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error('Invalid canonical base64');
 for(let i=0;i<s.length;i+=4){const a=abc.indexOf(s[i]),b=abc.indexOf(s[i+1]),c=s[i+2]==='='?0:abc.indexOf(s[i+2]),d=s[i+3]==='='?0:abc.indexOf(s[i+3]);out.push((a<<2)|(b>>>4));if(s[i+2]!=='=')out.push(((b&15)<<4)|(c>>>2));if(s[i+3]!=='=')out.push(((c&3)<<6)|d);if(s[i+2]==='='&&(b&15))throw Error('Noncanonical base64');if(s[i+3]==='='&&s[i+2]!=='='&&(c&3))throw Error('Noncanonical base64');} return out;
}
function gitBlobId(bytes) {
 const prefix=Array.from('blob '+bytes.length+'\0',c=>c.charCodeAt(0)), a=prefix.concat(Array.from(bytes)), bitLength=a.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(bitLength/4294967296),lo=bitLength>>>0;
 for(let s=24;s>=0;s-=8)a.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)a.push((lo>>>s)&255);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let p=0;p<a.length;p+=64){const w=Array(80);
 for(let t=0;t<16;t++)w[t]=(a[p+4*t]<<24)|(a[p+4*t+1]<<16)|(a[p+4*t+2]<<8)|a[p+4*t+3];
 for(let t=16;t<80;t++)w[t]=rot(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
 let x=h0,y=h1,z=h2,u=h3,v=h4;for(let t=0;t<80;t++){let f,k;if(t<20){f=(y&z)|(~y&u);k=0x5a827999;}else if(t<40){f=y^z^u;k=0x6ed9eba1;}else if(t<60){f=(y&z)|(y&u)|(z&u);k=0x8f1bbcdc;}else{f=y^z^u;k=0xca62c1d6;}const temp=(rot(x,5)+f+v+k+w[t])|0;v=u;u=z;z=rot(y,30);y=x;x=temp;}
 h0=(h0+x)|0;h1=(h1+y)|0;h2=(h2+z)|0;h3=(h3+u)|0;h4=(h4+v)|0;}
 return [h0,h1,h2,h3,h4].map(n=>(n>>>0).toString(16).padStart(8,'0')).join('');
}