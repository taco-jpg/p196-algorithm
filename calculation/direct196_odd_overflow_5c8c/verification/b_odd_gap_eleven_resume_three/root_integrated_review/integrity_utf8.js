function utf8IntegrityTools(){
const B=(function byteIntegrityTools(){
 function asciiByteLength(s){if(/[^\x00-\xff]/.test(s))throw Error("Byte integrity helper requires byte input");return s.length;}
 function at(s,i,n,total){if(i<n)return s.charCodeAt(i);if(i===n)return 128;if(i<total-8)return 0;return Math.floor(n*8/Math.pow(256,total-1-i))%256;}
 const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
 const rr=(x,n)=>(x>>>n)|(x<<(32-n)),rl=(x,n)=>(x<<n)|(x>>>(32-n));
 function sha256(s){const blen=asciiByteLength(s),plen=Math.ceil((blen+9)/64)*64,K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298],H=[1779033703,3144134277,1013904242,2773480762,1359893119,2600822924,528734635,1541459225],w=new Uint32Array(64);
 for(let o=0;o<plen;o+=64){for(let i=0;i<16;i++)w[i]=(at(s,o+4*i,blen,plen)<<24)|(at(s,o+4*i+1,blen,plen)<<16)|(at(s,o+4*i+2,blen,plen)<<8)|at(s,o+4*i+3,blen,plen);for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0,u=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t)>>>0;e=d;d=c;c=a;a=(t+u)>>>0;}const z=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+z[i])>>>0;}return hex(H);}
 function sha1(s){const blen=asciiByteLength(s),plen=Math.ceil((blen+9)/64)*64,H=[1732584193,4023233417,2562383102,271733878,3285377520],w=new Uint32Array(80);for(let o=0;o<plen;o+=64){for(let i=0;i<16;i++)w[i]=(at(s,o+4*i,blen,plen)<<24)|(at(s,o+4*i+1,blen,plen)<<16)|(at(s,o+4*i+2,blen,plen)<<8)|at(s,o+4*i+3,blen,plen);for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=H;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=1518500249;}else if(i<40){q=c^d^e;k=1859775393;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=2400959708;}else{q=c^d^e;k=3395469782;}const t=(rl(a,5)+q+f+k+w[i])>>>0;f=e;e=d;d=rl(c,30);c=a;a=t;}const z=[a,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+z[i])>>>0;}return hex(H);}
 return{bytes:s=>asciiByteLength(s),sha256,sha1,git:s=>sha1("blob "+asciiByteLength(s)+"\0"+s)};
}
)();
const bytes=s=>encodeURIComponent(s).replace(/%([0-9A-F]{2})/g,(_,h)=>String.fromCharCode(parseInt(h,16)));
return{bytes:s=>bytes(s).length,sha256:s=>B.sha256(bytes(s)),git:s=>B.git(bytes(s))};
}

