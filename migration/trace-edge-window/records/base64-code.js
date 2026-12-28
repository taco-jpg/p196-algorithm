return function base64Codec(){
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function encode(a){let out="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);out+=A[n>>>18&63]+A[n>>>12&63]+(i+1<a.length?A[n>>>6&63]:"=")+(i+2<a.length?A[n&63]:"=");}return out;}
 function decode(s){const clean=s.replace(/[ \t\r\n]/g,"");if(clean.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(clean))throw Error("Invalid base64");const bytes=new Uint8Array(clean.length/4*3-(clean.endsWith("==")?2:clean.endsWith("=")?1:0));let o=0;for(let i=0;i<clean.length;i+=4){let n=0;for(let j=0;j<4;j++){const c=clean[i+j],v=c==="="?0:A.indexOf(c);if(v<0)throw Error("Invalid base64 alphabet");n=(n<<6)|v;}for(const sh of [16,8,0])if(o<bytes.length)bytes[o++]=(n>>>sh)&255;}if(encode(bytes)!==clean)throw Error("Noncanonical base64 padding");return bytes;}
 return {encode,decode};
};