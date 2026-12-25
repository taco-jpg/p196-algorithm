
function check(ok,s){if(!ok)throw Error(s)}
function b64decode(s){
 s=s.replace(/\s+/g,"");check(s.length%4===0&&/^[A-Za-z0-9+/]*={0,2}$/.test(s),"base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
 const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;
 for(let i=0;i<s.length;i+=4){const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];check(a>=0&&b>=0&&c>=0&&d>=0,"digit");const v=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=v>>>16;if(p<out.length)out[p++]=v>>>8;if(p<out.length)out[p++]=v;}check(p===out.length,"base64 size");return out;
}
function crc32(a){const t=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=c&1?0xedb88320^(c>>>1):c>>>1;t[i]=c>>>0;}let c=0xffffffff;for(const b of a)c=t[(c^b)&255]^(c>>>8);return(c^0xffffffff)>>>0;}
function ascii(a){let s="";for(const b of a){check(b<128,"non-ASCII original");s+=String.fromCharCode(b);}return s;}


function inflateRaw(a,size){
 check(Number.isInteger(size)&&size>=0&&size<=1048576,"output bound");const o=new Uint8Array(size);let p=0,b=0,n=0,u=0,blocks=0;
 function read(k){while(n<k){check(p<a.length,"truncated deflate");b|=a[p++]<<n;n+=8;}const v=b&((1<<k)-1);b>>>=k;n-=k;return v;}
 function tree(ls){const counts=new Uint16Array(16),maps=Array.from({length:16},()=>new Map());let max=0;for(const k of ls){check(k>=0&&k<=15&&Number.isInteger(k),"code length");if(k){counts[k]++;max=Math.max(max,k);}}let left=1;for(let k=1;k<=15;k++){left=(left<<1)-counts[k];check(left>=0,"oversubscribed tree");}const next=new Uint32Array(16);let code=0;for(let k=1;k<=15;k++){code=(code+counts[k-1])<<1;next[k]=code;}ls.forEach((k,s)=>{if(k)maps[k].set(next[k]++,s)});return{maps,max};}
 function symbol(t){let v=0;for(let k=1;k<=t.max;k++){v=(v<<1)|read(1);if(t.maps[k].has(v))return t.maps[k].get(v);}throw Error("invalid symbol");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=false;
 while(!final){check(++blocks<=4096,"block bound");final=read(1)===1;const kind=read(2);
  if(kind===0){b=0;n=0;check(p+4<=a.length,"stored header");const len=a[p]|a[p+1]<<8,inv=a[p+2]|a[p+3]<<8;p+=4;check((len^inv)===65535&&p+len<=a.length&&u+len<=size,"stored bounds");o.set(a.subarray(p,p+len),u);p+=len;u+=len;continue;}
  check(kind===1||kind===2,"reserved block");let lit,dist;
  if(kind===1){lit=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=tree(Array(32).fill(5));}
  else{const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;check(nl<=286&&nd<=32,"alphabet bounds");const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=read(3);const ct=tree(cl),ls=[];
   while(ls.length<nl+nd){const s=symbol(ct);if(s<=15)ls.push(s);else{let k,v;if(s===16){check(ls.length>0,"previous length absent");k=read(2)+3;v=ls[ls.length-1];}else if(s===17){k=read(3)+3;v=0;}else if(s===18){k=read(7)+11;v=0;}else throw Error("repeat code");check(ls.length+k<=nl+nd,"length overflow");for(let i=0;i<k;i++)ls.push(v);}}
   check(ls[256]!==0,"end code absent");lit=tree(ls.slice(0,nl));dist=tree(ls.slice(nl));
  }
  for(;;){const s=symbol(lit);if(s<256){check(u<size,"literal overflow");o[u++]=s;continue;}if(s===256)break;check(s>=257&&s<=285,"length symbol");const i=s-257,len=lb[i]+read(le[i]),j=symbol(dist);check(j>=0&&j<30,"distance symbol");const back=db[j]+read(de[j]);check(back<=u&&u+len<=size,"copy bounds");for(let k=0;k<len;k++){o[u]=o[u-back];u++;}}
 }
 check(u===size&&p===a.length&&n<8,"deflate terminal consumption");return o;
}


function zipIndex(a,count){
 const d=new DataView(a.buffer,a.byteOffset,a.byteLength),u16=p=>{check(p>=0&&p+2<=a.length,"u16 bounds");return d.getUint16(p,true)},u32=p=>{check(p>=0&&p+4<=a.length,"u32 bounds");return d.getUint32(p,true)};
 let e=-1;for(let p=a.length-22;p>=Math.max(0,a.length-65557);p--)if(u32(p)===0x06054b50&&p+22+u16(p+20)===a.length){e=p;break;}
 check(e>=0&&u16(e+4)===0&&u16(e+6)===0,"ZIP end/disks");const n=u16(e+10),offset=u32(e+16),len=u32(e+12);check(n===count&&u16(e+8)===n&&offset+len===e,"directory bounds");
 const entries=new Map();let p=offset;
 for(let i=0;i<n;i++){check(u32(p)===0x02014b50&&p+46<=e,"central header");const ns=u16(p+28),xs=u16(p+30),cs=u16(p+32);check(p+46+ns+xs+cs<=e&&u16(p+34)===0,"central bounds");const name=ascii(a.subarray(p+46,p+46+ns));check(name&&!name.startsWith("/")&&!name.includes("\\")&&name.split("/").every(x=>x&&x!=="."&&x!=="..")&&!entries.has(name),"member path/duplicate");const r={name,flags:u16(p+8),method:u16(p+10),crc:u32(p+16),compressed:u32(p+20),size:u32(p+24),local:u32(p+42)};check(!(r.flags&1)&&r.local<offset&&r.compressed<0xffffffff&&r.size<0xffffffff,"encryption/ZIP64");entries.set(name,r);p+=46+ns+xs+cs;}
 check(p===offset+len,"directory consumption");return{entries,offset,u16,u32};
}
function zipMember(a,index,name,size){
 const r=index.entries.get(name);check(r&&r.size===size,"member/size");const p=r.local,{u16,u32}=index;check(u32(p)===0x04034b50&&u16(p+6)===r.flags&&u16(p+8)===r.method,"local header");const ns=u16(p+26),xs=u16(p+28),begin=p+30+ns+xs;check(ascii(a.subarray(p+30,p+30+ns))===name&&begin+r.compressed<=index.offset,"local name/bounds");const packed=a.subarray(begin,begin+r.compressed),out=r.method===0?packed.slice():r.method===8?inflateRaw(packed,size):null;check(out&&out.length===size&&crc32(out)===r.crc,"CRC/length");return{bytes:out,metadata:r};
}

function sha256bytes(s) {
 if(!(s instanceof Uint8Array)) throw new Error("Byte array required");
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const a=new Uint8Array(Math.ceil((s.length+9)/64)*64);a.set(s);a[s.length]=128;const bits=s.length*8;for(let i=0;i<4;i++)a[a.length-1-i]=(bits>>>(i*8))&255;
 const R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let pos=0;pos<a.length;pos+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=((a[pos+4*i]<<24)|(a[pos+4*i+1]<<16)|(a[pos+4*i+2]<<8)|a[pos+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;const t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}const t=[a0,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+t[i])>>>0;}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}