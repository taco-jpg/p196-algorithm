
function bytes(s){return Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function padded(data){const a=data.slice(),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const bits=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(bits/2**(8*i))&255:(bits/2**(8*i))&255);return a;}
function sha256(s){
 const a=padded(Array.isArray(s)?s:bytes(s));
 const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,I]=h;for(let j=0;j<64;j++){const t1=(I+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;I=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}for(const [j,v]of [A,B,C,D,E,F,G,I].entries())h[j]=(h[j]+v)|0;}return hex(h);
}
function sha1(s){const a=padded(Array.isArray(s)?s:bytes(s)),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<a.length;o+=64){const w=new Array(80);for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [A,B,C,D,E]=h;for(let j=0;j<80;j++){const f=j<20?((B&C)|(~B&D)):j<40?(B^C^D):j<60?((B&C)|(B&D)|(C&D)):(B^C^D),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(A,5)+f+E+k+w[j])|0;E=D;D=C;C=rot(B,30);B=A;A=t;}for(const[j,v]of[A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h);}
function gitBlob(s){const a=bytes(s);return sha1(bytes("blob "+a.length+"\0").concat(a));}
function describe(s){return{git_blob:gitBlob(s),sha256:sha256(s),bytes:bytes(s).length};}
