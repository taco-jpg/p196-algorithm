"use strict";
// Pure JavaScript bounded zlib/DEFLATE and text transport helpers.
// No network, filesystem, Node, process, Lean, controller or provider execution.
// inflate expectedLength is exact and at most64MiB; compressed/base64 inputs at most65MiB.
function p196ByteInput(value,limit,label){
 if(!(value instanceof Uint8Array)&&!Array.isArray(value))throw Error(label+": byte array required");
 if(value.length>limit)throw Error(label+": input bound");
 if(Array.isArray(value))for(const b of value)if(!Number.isInteger(b)||b<0||b>255)throw Error(label+": invalid byte");
 return value;
}
function inflateP196Zlib(input,expectedLength){
 const expected=expectedLength;if(!Number.isSafeInteger(expected)||expected<0||expected>67108864)throw Error("Invalid bounded output length");
 input=p196ByteInput(input,68157440,"zlib input");
 if(input.length<6||((input[0]<<8)+input[1])%31!==0||(input[0]&15)!==8||(input[0]>>>4)>7||(input[1]&32))throw Error("zlib header");
 let pos=2,buf=0,nb=0,outpos=0;const out=new Uint8Array(expected),end=input.length-4;
 function bits(n){while(nb<n){if(pos>=end)throw Error("deflate truncated");buf|=input[pos++]<<nb;nb+=8;}const v=buf&((1<<n)-1);buf>>>=n;nb-=n;return v;}
 function tree(lengths,kind){
  const counts=new Array(16).fill(0),next=new Array(16).fill(0),maps=Array.from({length:16},()=>new Map());let max=0;
  for(const n of lengths){if(!Number.isInteger(n)||n<0||n>15)throw Error("huffman length");if(n){counts[n]++;max=Math.max(max,n);}}
  if(max===0){if(kind!=="dist")throw Error("empty huffman");return maps;}
  let left=1;for(let n=1;n<=15;n++){left=(left<<1)-counts[n];if(left<0)throw Error("oversubscribed huffman");}
  if(left>0&&(kind==="codes"||max!==1))throw Error("incomplete huffman");
  let code=0;for(let n=1;n<=15;n++){code=(code+counts[n-1])<<1;next[n]=code;}
  for(let s=0;s<lengths.length;s++){const n=lengths[s];if(n)maps[n].set(next[n]++,s);}return maps;
 }
 function symbol(t){let c=0;for(let n=1;n<=15;n++){c=(c<<1)|bits(1);const v=t[n].get(c);if(v!==undefined)return v;}throw Error("invalid huffman symbol");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const clorder=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
 let final=0;while(!final){final=bits(1);const type=bits(2);if(type===0){buf=0;nb=0;const n=bits(16),inv=bits(16);if((n^65535)!==inv||outpos+n>expected)throw Error("stored block");for(let i=0;i<n;i++)out[outpos++]=bits(8);continue;}
 let lit,dist;if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<=143?8:i<=255?9:i<=279?7:8),"lit");dist=tree(new Array(32).fill(5),"dist");}
 else if(type===2){const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,cs=new Array(19).fill(0);if(nl>286)throw Error("reserved HLIT count");for(let i=0;i<nc;i++)cs[clorder[i]]=bits(3);const ct=tree(cs,"codes"),ls=[];while(ls.length<nl+nd){const s=symbol(ct);if(s<16)ls.push(s);else{let n,v;if(s===16){if(!ls.length)throw Error("repeat without prior");n=bits(2)+3;v=ls[ls.length-1];}else if(s===17){n=bits(3)+3;v=0;}else if(s===18){n=bits(7)+11;v=0;}else throw Error("length symbol");if(ls.length+n>nl+nd)throw Error("repeat overflow");while(n--)ls.push(v);}}if(ls[256]===0)throw Error("missing end code");lit=tree(ls.slice(0,nl),"lit");dist=tree(ls.slice(nl),"dist");}
 else throw Error("reserved block type");
 for(;;){const s=symbol(lit);if(s===256)break;if(s<256){if(outpos>=expected)throw Error("output overflow");out[outpos++]=s;}else{const k=s-257;if(k<0||k>=lb.length)throw Error("length code");const n=lb[k]+bits(le[k]),d=symbol(dist);if(d>=db.length)throw Error("distance code");const back=db[d]+bits(de[d]);if(back>outpos||back>(1<<((input[0]>>>4)+8))||outpos+n>expected)throw Error("backref bounds");for(let i=0;i<n;i++){out[outpos]=out[outpos-back];outpos++;}}}
 }
 if(outpos!==expected||pos!==end)throw Error("deflate extent");let a=1,b=0;for(const x of out){a=(a+x)%65521;b=(b+a)%65521;}const ad=(((b<<16)>>>0)+a)>>>0,stored=((input[end]*16777216)+(input[end+1]<<16)+(input[end+2]<<8)+input[end+3])>>>0;if(ad!==stored)throw Error("adler mismatch");return out;
}
function decodeP196Utf8(bytes){bytes=p196ByteInput(bytes,67108864,"UTF8 input");let s="",chunk=[];const emit=c=>{if(c<=65535)chunk.push(c);else{c-=65536;chunk.push(55296+(c>>10),56320+(c&1023));}if(chunk.length>8190){s+=String.fromCharCode(...chunk);chunk=[];}};for(let i=0;i<bytes.length;){let c=bytes[i++],n=0,min=0;if(c<128){emit(c);continue;}if(c>=194&&c<=223){n=1;c&=31;min=128;}else if(c>=224&&c<=239){n=2;c&=15;min=2048;}else if(c>=240&&c<=244){n=3;c&=7;min=65536;}else throw Error("invalid utf8 lead");for(let j=0;j<n;j++){if(i>=bytes.length||(bytes[i]&192)!==128)throw Error("invalid utf8 continuation");c=(c<<6)|(bytes[i++]&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("invalid utf8 scalar");emit(c);}return s+String.fromCharCode(...chunk);}
function encodeP196Base64(b){b=p196ByteInput(b,68157440,"base64 input");const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let result="",part="";for(let i=0;i<b.length;i+=3){const n=(b[i]<<16)|((b[i+1]||0)<<8)|(b[i+2]||0);part+=a[(n>>>18)&63]+a[(n>>>12)&63]+(i+1<b.length?a[(n>>>6)&63]:"=")+(i+2<b.length?a[n&63]:"=");if(part.length>=8192){result+=part;part="";}}return result+part;}

function recoveryBase64(text){
 if(typeof text!=="string"||text.length%4!==0||text.length>90876588)throw Error("Invalid bounded base64 length");
 if(text.length===0)return new Uint8Array(0);
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
 const pads=text.endsWith("==")?2:text.endsWith("=")?1:0,len=text.length/4*3-pads;
 if(len>68157440)throw Error("Base64 decoded bound");
 const out=new Uint8Array(len);let at=0;
 const digit=i=>{const c=text.charCodeAt(i);if(c>=128||table[c]<0)throw Error("Invalid base64 alphabet");return table[c];};
 for(let i=0;i<text.length;i+=4){
  const last=i+4===text.length,a=digit(i),b=digit(i+1),p2=text[i+2]==="=",p3=text[i+3]==="=";
  if((p2||p3)&&!last||p2&&!p3)throw Error("Invalid base64 padding");
  const c=p2?0:digit(i+2),d=p3?0:digit(i+3);
  if(p2&&(b&15)||p3&&!p2&&(c&3))throw Error("Noncanonical base64 pad bits");
  out[at++]=(a<<2)|(b>>4);if(!p2)out[at++]=((b&15)<<4)|(c>>2);if(!p3)out[at++]=((c&3)<<6)|d;
 }
 if(at!==len)throw Error("Base64 extent");return out;
}
