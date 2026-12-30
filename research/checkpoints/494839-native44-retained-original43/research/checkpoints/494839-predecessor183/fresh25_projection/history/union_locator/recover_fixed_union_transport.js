function recoverFixedUnionTransport(transport, parts, H) {
"use strict";
const start=Date.now(), demand=(ok,msg)=>{if(!ok)throw new Error(msg);};
const budget=()=>demand(Date.now()-start<=15000,"RECOVERY_WALL_LIMIT");
const pinBytes=a=>{const h=H.utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:H.sha1Bytes(b),bytes:a.length,sha256:H.sha256Bytes(a)};};
const eqPin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
demand(transport.schema==="p196-lossless-gzip-base64-transport-v1","TRANSPORT_SCHEMA");
demand(transport.whole.git_blob==="4b40428a6be8a601808bd2d45e1eb72901f4c3cd"&&transport.whole.bytes===987678,"FIXED_WHOLE");
demand(transport.gzip.git_blob==="fb1638f383f534a7923e0e6794bcede9b32457cc"&&transport.gzip.bytes===105025,"FIXED_GZIP");
demand(parts.length===4&&transport.parts.length===4,"FOUR_FIXED_PARTS");
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
function decode64(text){
 demand(text.endsWith("\n")&&!text.endsWith("\n\n"),"PART_NEWLINE");
 const s=text.slice(0,-1);demand(s.length%4===0&&/^[A-Za-z0-9+/]*={0,2}$/.test(s),"BASE64_FORM");
 const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let j=0;
 for(let i=0;i<s.length;i+=4){
  const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];
  demand(a>=0&&b>=0&&c>=0&&d>=0,"BASE64_SYMBOL");
  const n=(a<<18)|(b<<12)|(c<<6)|d;
  if(j<out.length)out[j++]=(n>>>16)&255;if(j<out.length)out[j++]=(n>>>8)&255;if(j<out.length)out[j++]=n&255;
 }
 if(pad===2)demand((table[s.charCodeAt(s.length-3)]&15)===0,"BASE64_PADDING_BITS");
 if(pad===1)demand((table[s.charCodeAt(s.length-2)]&3)===0,"BASE64_PADDING_BITS");
 return out;
}
const gz=new Uint8Array(105025);let written=0;
for(let i=0;i<4;i++){
 const expected=transport.parts[i],part=parts[i];demand(eqPin(H.pin(part.text),expected),"PART_IDENTITY");
 const bytes=decode64(part.text);demand(expected.start===written&&expected.end-expected.start===bytes.length,"PART_RANGE");
 gz.set(bytes,written);written+=bytes.length;
}
demand(written===gz.length&&eqPin(pinBytes(gz),transport.gzip),"GZIP_WHOLE_IDENTITY");budget();
demand(gz[0]===31&&gz[1]===139&&gz[2]===8&&gz[3]===0,"FIXED_GZIP_HEADER");
const end=gz.length-8,le32=p=>(gz[p]|gz[p+1]<<8|gz[p+2]<<16|gz[p+3]<<24)>>>0;
demand(le32(end+4)===987678,"GZIP_DECLARED_SIZE");
let pos=10,bits=0,count=0;
function read(n){
 while(count<n){demand(pos<end,"DEFLATE_INPUT_BOUND");bits|=gz[pos++]<<count;count+=8;}
 const value=bits&((1<<n)-1);bits>>>=n;count-=n;return value;
}
function tree(lengths){
 const counts=new Uint16Array(16);let max=0;
 for(const n of lengths){demand(Number.isInteger(n)&&n>=0&&n<=15,"HUFFMAN_LENGTH");if(n){counts[n]++;if(n>max)max=n;}}
 let left=1;for(let n=1;n<=15;n++){left=2*left-counts[n];demand(left>=0,"HUFFMAN_OVERSUBSCRIBED");}
 const next=new Uint16Array(16),tables=Array.from({length:16},()=>new Map());let code=0;
 for(let n=1;n<=15;n++){code=(code+counts[n-1])<<1;next[n]=code;}
 for(let symbol=0;symbol<lengths.length;symbol++){
  const n=lengths[symbol];if(!n)continue;let v=next[n]++,rev=0;for(let j=0;j<n;j++){rev=(rev<<1)|(v&1);v>>>=1;}
  demand(!tables[n].has(rev),"HUFFMAN_DUPLICATE");tables[n].set(rev,symbol);
 }
 return{max,tables};
}
function symbol(t){
 let code=0;for(let n=1;n<=t.max;n++){code|=read(1)<<(n-1);if(t.tables[n].has(code))return t.tables[n].get(code);}
 throw new Error("HUFFMAN_SYMBOL");
}
const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const out=new Uint8Array(987678);let size=0,blocks=0,final=0;
while(!final){
 budget();demand(++blocks<=4096,"DEFLATE_BLOCK_LIMIT");final=read(1);const type=read(2);
 if(type===0){
  bits=0;count=0;const len=read(16),inverse=read(16);demand((len^65535)===inverse,"STORED_LENGTH");
  demand(size+len<=out.length,"OUTPUT_BOUND");for(let i=0;i<len;i++)out[size++]=read(8);continue;
 }
 demand(type===1||type===2,"DEFLATE_BLOCK_TYPE");let literal,distance;
 if(type===1){
  literal=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));
  distance=tree(Array(32).fill(5));
 }else{
  const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;demand(nl<=286&&nd<=32,"DYNAMIC_SIZE");
  const codeOrder=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);
  for(let i=0;i<nc;i++)cl[codeOrder[i]]=read(3);
  const ct=tree(cl),lens=[];
  while(lens.length<nl+nd){
   const v=symbol(ct);if(v<=15)lens.push(v);
   else{
    let n,value;if(v===16){demand(lens.length>0,"REPEAT_WITHOUT_PREVIOUS");n=read(2)+3;value=lens[lens.length-1];}
    else if(v===17){n=read(3)+3;value=0;}else{demand(v===18,"CODE_LENGTH_SYMBOL");n=read(7)+11;value=0;}
    demand(lens.length+n<=nl+nd,"CODE_LENGTH_OVERFLOW");for(let j=0;j<n;j++)lens.push(value);
   }
  }
  demand(lens[256]>0,"END_CODE_MISSING");literal=tree(lens.slice(0,nl));distance=tree(lens.slice(nl));
 }
 let operations=0;
 for(;;){
  if((++operations&4095)===0)budget();const v=symbol(literal);
  if(v<256){demand(size<out.length,"OUTPUT_BOUND");out[size++]=v;}
  else if(v===256)break;
  else{
   demand(v>=257&&v<=285,"LENGTH_SYMBOL");const i=v-257,len=lengthBase[i]+read(lengthExtra[i]),ds=symbol(distance);
   demand(ds<30,"DISTANCE_SYMBOL");const dist=distanceBase[ds]+read(distanceExtra[ds]);
   demand(dist<=size&&dist>0&&size+len<=out.length,"MATCH_BOUND");
   for(let j=0;j<len;j++){out[size]=out[size-dist];size++;}
  }
 }
}
demand(size===out.length&&pos===end,"EXACT_DEFLATE_END");
let crc=0xffffffff;for(let i=0;i<out.length;i++){crc^=out[i];for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}
demand(((crc^0xffffffff)>>>0)===le32(end),"GZIP_CRC32");
const observed=pinBytes(out);demand(eqPin(observed,transport.whole),"RAW_WHOLE_IDENTITY");
let text="";for(let i=0;i<out.length;i+=4096){const chunk=out.subarray(i,Math.min(i+4096,out.length));demand(chunk.every(x=>x<128),"FIXED_ASCII_METADATA");text+=String.fromCharCode(...chunk);}
demand(eqPin(H.pin(text),transport.whole),"UTF8_WHOLE_IDENTITY");budget();
return{text,pin:observed,receipt:{schema:"p196-fixed-union-transport-recovery-v1",status:"EXACT_ORIGINAL_BYTES_RECOVERED",raw:observed,gzip:transport.gzip,parts:transport.parts,elapsed_ms:Date.now()-start,blocks,mathematical_evaluations:0,graph_reconstruction:0,host_probes:0}};
}
