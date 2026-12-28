(function(){
const utf8=eval(load("RootRecoveryUtilitiesSource")).utf8;
function padded(v){const n=v.length,m=((n+9+63)>>6)<<6,a=new Uint8Array(m);a.set(v);a[n]=128;const bits=n*8;for(let j=0;j<8;j++)a[m-1-j]=Math.floor(bits/2**(8*j))&255;return a;}
function hex(v){return v.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(v){const a=padded(v),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++){let j=o+4*i;w[i]=(a[j]<<24)|(a[j+1]<<16)|(a[j+2]<<8)|a[j+3];}for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}[A,B,C,D,E].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}
function objectHash(type,b){const h=utf8(type+" "+b.length+"\0"),v=new Uint8Array(h.length+b.length);v.set(h);v.set(b,h.length);return sha1(v);}
function textPin(s){const b=utf8(s);return{git_blob:objectHash("blob",b),sha256:eval(load("RootRecoveryUtilitiesSource")).sha256(b),bytes:b.length};}
function treeHash(es){const a=[];for(const e of[...es].sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;})){a.push(...utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)a.push(parseInt(e.sha.slice(i,i+2),16));}return objectHash("tree",new Uint8Array(a));}
return{sha1,textPin,treeHash,objectHash};})()
