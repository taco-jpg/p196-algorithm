function utf8Bytes(t){const e=encodeURIComponent(t),b=[];for(let i=0;i<e.length;i++){if(e[i]==="%"){b.push(parseInt(e.slice(i+1,i+3),16));i+=2;}else b.push(e.charCodeAt(i));}return b;}
function metadataBinarySha256(t){const B=Array.from(t),L=B.length*8;B.push(128);while(B.length%64!==56)B.push(0);for(const v of [Math.floor(L/4294967296),L>>>0])for(let n=3;n>=0;n--)B.push((v>>>(8*n))&255);
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
for(let o=0;o<B.length;o+=64){const w=new Array(64);for(let i=0;i<16;i++){let j=o+4*i;w[i]=((B[j]<<24)|(B[j+1]<<16)|(B[j+2]<<8)|B[j+3])>>>0;}for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const p=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,q=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+p)>>>0;d=c;c=b;b=a;a=(p+q)>>>0;}for(const[i,x]of[a,b,c,d,e,f,g,h].entries())H[i]=(H[i]+x)>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function archiveNeed(ok,msg){if(!ok)throw Error(msg);}
function archiveBase64(text){
 const s=text.replace(/\s/g,"");archiveNeed(s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s),"base64 syntax");
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<s.length;i+=4){const a=abc.indexOf(s[i]),b=abc.indexOf(s[i+1]),c=s[i+2]==="="?0:abc.indexOf(s[i+2]),d=s[i+3]==="="?0:abc.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);if(s[i+2]==="=")archiveNeed((b&15)===0,"base64 pad");else if(s[i+3]==="=")archiveNeed((c&3)===0,"base64 pad");}
 return Uint8Array.from(out);
}
function archiveU16(b,p){archiveNeed(p>=0&&p+2<=b.length,"u16 bounds");return b[p]+256*b[p+1];}
function archiveU32(b,p){archiveNeed(p>=0&&p+4<=b.length,"u32 bounds");return (b[p]+256*b[p+1]+65536*b[p+2]+16777216*b[p+3])>>>0;}
function archiveAscii(b){let s="";for(const x of b){archiveNeed(x>0&&x<128,"ASCII only");s+=String.fromCharCode(x);}return s;}
function archiveCRC32(b){let c=0xffffffff;for(const x of b){c^=x;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);}return (c^0xffffffff)>>>0;}
function archiveInflate(b,expected){
 archiveNeed(Number.isSafeInteger(expected)&&expected>=0&&expected<=8*1024*1024,"inflate bound");
 let pos=0,n=0;const out=new Uint8Array(expected);
 function bits(k){archiveNeed(pos+k<=b.length*8,"deflate input end");let v=0;for(let j=0;j<k;j++,pos++)v|=((b[pos>>>3]>>>(pos&7))&1)<<j;return v;}
 function put(v){archiveNeed(n<expected,"deflate output bound");out[n++]=v;}
 function tree(lens){const count=Array(16).fill(0);for(const k of lens){archiveNeed(k>=0&&k<=15,"huffman length");if(k)count[k]++;}const next=Array(16).fill(0);let c=0;for(let k=1;k<=15;k++){c=(c+count[k-1])*2;next[k]=c;archiveNeed(c+count[k]<=2**k,"oversubscribed huffman");}const map=new Map();for(let s=0;s<lens.length;s++){const k=lens[s];if(!k)continue;let v=next[k]++,r=0;for(let j=0;j<k;j++)r=(r<<1)|((v>>>j)&1);map.set(k*65536+r,s);}return map;}
 function sym(t){let c=0;for(let k=1;k<=15;k++){c|=bits(1)<<(k-1);const v=t.get(k*65536+c);if(v!==undefined)return v;}throw Error("invalid huffman symbol");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=0;
 do{final=bits(1);const mode=bits(2);archiveNeed(mode!==3,"reserved deflate mode");
  if(mode===0){pos=(pos+7)&~7;const len=bits(16),inv=bits(16);archiveNeed((len^65535)===inv,"stored length");for(let j=0;j<len;j++)put(bits(8));continue;}
  let lt,dt;
  if(mode===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(Array(32).fill(5));}
  else{const nl=257+bits(5),nd=1+bits(5),nc=4+bits(4),order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let j=0;j<nc;j++)cl[order[j]]=bits(3);const ct=tree(cl),lens=[];while(lens.length<nl+nd){const v=sym(ct);if(v<=15)lens.push(v);else{let x=0,k;if(v===16){archiveNeed(lens.length>0,"repeat missing prior");x=lens.at(-1);k=3+bits(2);}else if(v===17)k=3+bits(3);else{archiveNeed(v===18,"code repeat");k=11+bits(7);}archiveNeed(lens.length+k<=nl+nd,"repeat length");for(let j=0;j<k;j++)lens.push(x);}}archiveNeed(lens[256]>0,"end symbol absent");lt=tree(lens.slice(0,nl));dt=tree(lens.slice(nl));}
  for(;;){const s=sym(lt);if(s<256){put(s);continue;}if(s===256)break;archiveNeed(s>=257&&s<=285,"length symbol");const k=s-257,len=lb[k]+bits(le[k]),ds=sym(dt);archiveNeed(ds<30,"distance symbol");const dist=db[ds]+bits(de[ds]);archiveNeed(dist<=n,"distance outside output");for(let j=0;j<len;j++)put(out[n-dist]);}
 }while(!final);
 archiveNeed(n===expected,"inflated size");archiveNeed(Math.ceil(pos/8)===b.length,"deflate trailing bytes");return out;
}
function archiveGunzip(b,expected){archiveNeed(b.length>=18&&b[0]===31&&b[1]===139&&b[2]===8,"gzip header");const f=b[3];archiveNeed((f&224)===0,"gzip reserved flags");let p=10;if(f&4){const n=archiveU16(b,p);p+=2+n;}for(const bit of [8,16])if(f&bit){while(p<b.length-8&&b[p]!==0)p++;archiveNeed(p<b.length-8,"gzip string");p++;}if(f&2)p+=2;archiveNeed(p<b.length-8,"gzip data");const out=archiveInflate(b.slice(p,-8),expected);archiveNeed(archiveU32(b,b.length-4)===expected,"gzip size");archiveNeed(archiveCRC32(out)===archiveU32(b,b.length-8),"gzip CRC");return out;}
function archiveUnzip(b){
 let end=-1;for(let p=b.length-22;p>=Math.max(0,b.length-65557);p--)if(archiveU32(b,p)===0x06054b50&&p+22+archiveU16(b,p+20)===b.length){end=p;break;}
 archiveNeed(end>=0,"zip end");archiveNeed(archiveU16(b,end+4)===0&&archiveU16(b,end+6)===0,"zip disk");const count=archiveU16(b,end+10);archiveNeed(count===archiveU16(b,end+8)&&count<=1000,"zip count");let p=archiveU32(b,end+16);const cdend=p+archiveU32(b,end+12);archiveNeed(cdend===end,"zip central end");const rows=[],names=new Set();let total=0;
 for(let i=0;i<count;i++){archiveNeed(archiveU32(b,p)===0x02014b50,"central header");const flags=archiveU16(b,p+8),method=archiveU16(b,p+10),crc=archiveU32(b,p+16),cs=archiveU32(b,p+20),us=archiveU32(b,p+24),nl=archiveU16(b,p+28),el=archiveU16(b,p+30),cl=archiveU16(b,p+32),local=archiveU32(b,p+42);archiveNeed((flags&1)===0&&(method===0||method===8),"zip encoding");const name=archiveAscii(b.slice(p+46,p+46+nl));archiveNeed(!name.startsWith("/")&&!name.includes("\\")&&!name.split("/").some(x=>x==="."||x===".."||x==="")&&!names.has(name),"unsafe zip member");names.add(name);archiveNeed(archiveU32(b,local)===0x04034b50,"local header");archiveNeed(archiveU16(b,local+6)===flags&&archiveU16(b,local+8)===method,"local metadata");const lnl=archiveU16(b,local+26),lel=archiveU16(b,local+28);archiveNeed(archiveAscii(b.slice(local+30,local+30+lnl))===name,"local filename");const start=local+30+lnl+lel;archiveNeed(start+cs<=archiveU32(b,end+16),"member range");const compressed=b.slice(start,start+cs);const data=method===8?archiveInflate(compressed,us):compressed;archiveNeed(data.length===us&&archiveCRC32(data)===crc,"member bytes/CRC");total+=us;archiveNeed(total<=16*1024*1024,"archive expansion bound");rows.push({name,data,bytes:us,compressed_bytes:cs,crc32:crc});p+=46+nl+el+cl;}
 archiveNeed(p===cdend,"central consumed");return rows;
}
