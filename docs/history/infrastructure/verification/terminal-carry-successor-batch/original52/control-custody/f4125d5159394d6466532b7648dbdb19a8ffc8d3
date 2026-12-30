
function decodeBase64(s){
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const rev=Object.fromEntries([...abc].map((c,i)=>[c,i]));const out=[];let acc=0,bits=0;
  for(const c of s.replace(/\s/g,"")){if(c==="=")break;if(rev[c]===undefined)throw Error("Invalid base64");acc=(acc<<6)|rev[c];bits+=6;if(bits>=8){bits-=8;out.push((acc>>bits)&255);}}
  return Uint8Array.from(out);
}
function inflateZlib(bytes,maxOut){
  if(bytes.length<6||((bytes[0]<<8)+bytes[1])%31!==0||(bytes[0]&15)!==8||(bytes[1]&32))throw Error("Invalid zlib header");
  let pos=16;const out=[];
  function bits(n){if(pos+n>(bytes.length-4)*8)throw Error("Truncated deflate");let v=0;for(let i=0;i<n;i++,pos++)v|=((bytes[pos>>3]>>(pos&7))&1)<<i;return v;}
  function tree(lengths){let max=Math.max(...lengths),count=Array(max+1).fill(0),next=Array(max+1).fill(0),tabs=Array.from({length:max+1},()=>new Map());for(const n of lengths)if(n)count[n]++;let code=0;for(let n=1;n<=max;n++){code=(code+(count[n-1]||0))<<1;next[n]=code;}for(let s=0;s<lengths.length;s++){const n=lengths[s];if(!n)continue;let c=next[n]++,r=0;for(let j=0;j<n;j++){r=(r<<1)|(c&1);c>>=1;}tabs[n].set(r,s);}return {max,tabs};}
  function symbol(t){let c=0;for(let n=1;n<=t.max;n++){c|=bits(1)<<(n-1);if(t.tabs[n].has(c))return t.tabs[n].get(c);}throw Error("Invalid Huffman symbol");}
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  do{final=bits(1);let type=bits(2),lit,dist;
    if(type===0){pos=(pos+7)&~7;let n=bits(16),inv=bits(16);if((n^inv)!==65535)throw Error("Stored length mismatch");for(let i=0;i<n;i++)out.push(bits(8));}
    else{
      if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<=143?8:i<=255?9:i<=279?7:8));dist=tree(Array(32).fill(5));}
      else if(type===2){const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=bits(3);let ct=tree(cl),lens=[];while(lens.length<nl+nd){const s=symbol(ct);if(s<=15)lens.push(s);else{let n,v;if(s===16){if(!lens.length)throw Error("No repeated length");n=bits(2)+3;v=lens.at(-1);}else if(s===17){n=bits(3)+3;v=0;}else if(s===18){n=bits(7)+11;v=0;}else throw Error("Bad length symbol");for(let j=0;j<n;j++)lens.push(v);}if(lens.length>nl+nd)throw Error("Length overrun");}lit=tree(lens.slice(0,nl));dist=tree(lens.slice(nl));}
      else throw Error("Reserved block");
      while(true){const s=symbol(lit);if(s<256)out.push(s);else if(s===256)break;else{const l=s-257;if(l<0||l>=lb.length)throw Error("Bad length");const n=lb[l]+bits(le[l]),d=symbol(dist);if(d>=db.length)throw Error("Bad distance");const distance=db[d]+bits(de[d]);if(distance>out.length)throw Error("Distance before start");for(let j=0;j<n;j++)out.push(out[out.length-distance]);}if(out.length>maxOut)throw Error("Output bound exceeded");}
    }if(out.length>maxOut)throw Error("Output bound exceeded");
  }while(!final);
  if(Math.ceil(pos/8)!==bytes.length-4)throw Error("Trailing deflate data");
  let a=1,b=0;for(const c of out){a=(a+c)%65521;b=(b+a)%65521;}const adler=(((b<<16)|a)>>>0),n=bytes.length,stored=((bytes[n-4]*16777216)+(bytes[n-3]<<16)+(bytes[n-2]<<8)+bytes[n-1])>>>0;if(adler!==stored)throw Error("Adler mismatch");return Uint8Array.from(out);
}
function utf8String(a){
  const out=[];for(let i=0;i<a.length;){const c=a[i++];let n,v,min;if(c<128){out.push(String.fromCharCode(c));continue;}if(c>=194&&c<=223){n=1;v=c&31;min=128;}else if(c>=224&&c<=239){n=2;v=c&15;min=2048;}else if(c>=240&&c<=244){n=3;v=c&7;min=65536;}else throw Error("Invalid UTF8 lead");if(i+n>a.length)throw Error("Truncated UTF8");for(let j=0;j<n;j++){let d=a[i++];if((d&192)!==128)throw Error("Invalid UTF8 continuation");v=(v<<6)|(d&63);}if(v<min||v>1114111||(v>=55296&&v<=57343))throw Error("Invalid UTF8 codepoint");out.push(String.fromCodePoint(v));}return out.join("");
}

function utf8Bytes(s){const b=[];for(let i=0;i<s.length;i++){let c=s.codePointAt(i);if(c>65535)i++;if(c<128)b.push(c);else if(c<2048)b.push(192|(c>>6),128|(c&63));else if(c<65536)b.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else b.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return b;}
function byteLength(s){return utf8Bytes(s).length;}
function sha256Bytes(s){let b=Array.from(s),bits=b.length*8;b.push(128);while(b.length%64!==56)b.push(0);for(let k=7;k>=0;k--)b.push(k>=4?(Math.floor(bits/4294967296)>>>(8*(k-4)))&255:(bits>>>(8*k))&255);const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298];let H=[1779033703,3144134277,1013904242,2773480762,1359893119,2600822924,528734635,1541459225];const R=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<b.length;p+=64){let w=[];for(let j=0;j<16;j++)w[j]=(b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let [a,c,d,e,f,g,h,l]=H;for(let j=0;j<64;j++){let t1=(l+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[j]+w[j])|0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))|0;l=h;h=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}H=H.map((v,j)=>(v+[a,c,d,e,f,g,h,l][j])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

function sha1Bytes(input){
 const b=Array.from(input),bits=b.length*8;b.push(128);while(b.length%64!==56)b.push(0);for(let k=7;k>=0;k--)b.push(k>=4?(Math.floor(bits/4294967296)>>>(8*(k-4)))&255:(bits>>>(8*k))&255);
 let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;
 for(let offset=0;offset<b.length;offset+=64){let w=Array(80);for(let i=0;i<16;i++)w[i]=((b[offset+i*4]<<24)|(b[offset+i*4+1]<<16)|(b[offset+i*4+2]<<8)|b[offset+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let fn,k;if(i<20){fn=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){fn=c^d^e;k=0x6ed9eba1;}else if(i<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}const tmp=(rol(a,5)+fn+f+k+w[i])>>>0;f=e;e=d;d=rol(c,30);c=a;a=tmp;}h=[(h[0]+a)>>>0,(h[1]+c)>>>0,(h[2]+d)>>>0,(h[3]+e)>>>0,(h[4]+f)>>>0];}return h.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobBytes(b){const p=utf8Bytes("blob "+b.length+"\x00");return sha1Bytes(p.concat(Array.from(b)));}

function inflateRawDeflate(bytes,maxOut){
  let pos=0;const out=[];
  function bits(n){if(pos+n>bytes.length*8)throw Error("Truncated deflate");let v=0;for(let i=0;i<n;i++,pos++)v|=((bytes[pos>>3]>>(pos&7))&1)<<i;return v;}
  function tree(lengths){let max=Math.max(...lengths),count=Array(max+1).fill(0),next=Array(max+1).fill(0),tabs=Array.from({length:max+1},()=>new Map());for(const n of lengths)if(n)count[n]++;let code=0;for(let n=1;n<=max;n++){code=(code+(count[n-1]||0))<<1;next[n]=code;}for(let s=0;s<lengths.length;s++){const n=lengths[s];if(!n)continue;let c=next[n]++,r=0;for(let j=0;j<n;j++){r=(r<<1)|(c&1);c>>=1;}tabs[n].set(r,s);}return {max,tabs};}
  function symbol(t){let c=0;for(let n=1;n<=t.max;n++){c|=bits(1)<<(n-1);if(t.tabs[n].has(c))return t.tabs[n].get(c);}throw Error("Invalid Huffman symbol");}
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  do{final=bits(1);let type=bits(2),lit,dist;
    if(type===0){pos=(pos+7)&~7;let n=bits(16),inv=bits(16);if((n^inv)!==65535)throw Error("Stored length mismatch");for(let i=0;i<n;i++)out.push(bits(8));}
    else{
      if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<=143?8:i<=255?9:i<=279?7:8));dist=tree(Array(32).fill(5));}
      else if(type===2){const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=bits(3);let ct=tree(cl),lens=[];while(lens.length<nl+nd){const s=symbol(ct);if(s<=15)lens.push(s);else{let n,v;if(s===16){if(!lens.length)throw Error("No repeated length");n=bits(2)+3;v=lens.at(-1);}else if(s===17){n=bits(3)+3;v=0;}else if(s===18){n=bits(7)+11;v=0;}else throw Error("Bad length symbol");for(let j=0;j<n;j++)lens.push(v);}if(lens.length>nl+nd)throw Error("Length overrun");}lit=tree(lens.slice(0,nl));dist=tree(lens.slice(nl));}
      else throw Error("Reserved block");
      while(true){const s=symbol(lit);if(s<256)out.push(s);else if(s===256)break;else{const l=s-257;if(l<0||l>=lb.length)throw Error("Bad length");const n=lb[l]+bits(le[l]),d=symbol(dist);if(d>=db.length)throw Error("Bad distance");const distance=db[d]+bits(de[d]);if(distance>out.length)throw Error("Distance before start");for(let j=0;j<n;j++)out.push(out[out.length-distance]);}if(out.length>maxOut)throw Error("Output bound exceeded");}
    }if(out.length>maxOut)throw Error("Output bound exceeded");
  }while(!final);
  if(Math.ceil(pos/8)!==bytes.length)throw Error("Trailing deflate data");
  return Uint8Array.from(out);
}

function crc32(bytes){let crc=0xffffffff;for(const b of bytes){crc^=b;for(let i=0;i<8;i++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}return (crc^0xffffffff)>>>0;}
function parseZip(bytes){
 const u16=(o)=>{if(o<0||o+2>bytes.length)throw Error("ZIP range");return bytes[o]|bytes[o+1]<<8;};
 const u32=(o)=>{if(o<0||o+4>bytes.length)throw Error("ZIP range");return (bytes[o]|bytes[o+1]<<8|bytes[o+2]<<16|bytes[o+3]<<24)>>>0;};
 let e=-1;for(let p=bytes.length-22;p>=Math.max(0,bytes.length-65557);p--)if(u32(p)===0x06054b50&&p+22+u16(p+20)===bytes.length){e=p;break;}
 if(e<0||u16(e+4)!==0||u16(e+6)!==0||u16(e+8)!==u16(e+10))throw Error("Unsupported ZIP EOCD");
 const count=u16(e+10),size=u32(e+12),start=u32(e+16);
 if(count===65535||size===0xffffffff||start===0xffffffff)throw Error("ZIP64 central directory unsupported");
 if(start+size!==e)throw Error("Central directory bounds");
 const members=[];let p=start;
 for(let i=0;i<count;i++){
  if(u32(p)!==0x02014b50)throw Error("Central signature");
  const flags=u16(p+8),method=u16(p+10),crc=u32(p+16),compressed=u32(p+20),uncompressed=u32(p+24),nl=u16(p+28),el=u16(p+30),cl=u16(p+32),disk=u16(p+34),offset=u32(p+42);
  if(flags&1||disk!==0||compressed===0xffffffff||uncompressed===0xffffffff||offset===0xffffffff||![0,8].includes(method))throw Error("Unsupported ZIP member");
  const name=utf8String(bytes.slice(p+46,p+46+nl));if(!name||name.startsWith("/")||name.includes("\\")||name.split("/").includes(".."))throw Error("Unsafe ZIP name");
  if(u32(offset)!==0x04034b50||u16(offset+6)!==flags||u16(offset+8)!==method)throw Error("Local header mismatch");
  const lnl=u16(offset+26),lel=u16(offset+28),localname=utf8String(bytes.slice(offset+30,offset+30+lnl));
  if(localname!==name)throw Error("Local filename mismatch");
  const dataOffset=offset+30+lnl+lel;
  if(dataOffset+compressed>start)throw Error("Member data bounds");
  members.push({name,method,crc32:crc.toString(16).padStart(8,"0"),compressed,uncompressed,offset,dataOffset,flags});
  p+=46+nl+el+cl;
 }
 if(p!==start+size||new Set(members.map(x=>x.name)).size!==count)throw Error("Central count or duplicate");
 return {count,central_start:start,central_size:size,members};
}
function extractZipMember(bytes,m,expected){
 if(m.name!==expected.zip_member.original_zip_name||m.uncompressed!==expected.bytes||m.crc32!==expected.zip_member.crc32||m.method!==expected.zip_member.compression)throw Error("Member versus frozen FILE_INDEX");
 const compressed=bytes.slice(m.dataOffset,m.dataOffset+m.compressed);
 const raw=m.method===0?compressed:inflateRawDeflate(compressed,expected.bytes);
 if(raw.length!==expected.bytes||crc32(raw).toString(16).padStart(8,"0")!==m.crc32||sha256Bytes(raw)!==expected.sha256||gitBlobBytes(raw)!==expected.git_blob)throw Error("Extracted content identity mismatch "+m.name);
 return raw;
}
