
function recoverPinnedGzipAscii(parts,T,H){
const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
const pin=b=>{const h=H.utf8("blob "+b.length+"\0"),a=new Uint8Array(h.length+b.length);a.set(h);a.set(b,h.length);return{git_blob:H.sha1Bytes(a),bytes:b.length,sha256:H.sha256Bytes(b)};};
ck("parts_count",parts.length===T.parts.length);let b64="";
for(let i=0;i<parts.length;i++){let t=parts[i],r=T.parts[i];ck("part_pin."+i,JSON.stringify(H.pin(t))===JSON.stringify(r.pin));ck("part_newline."+i,t.endsWith("\n")&&!t.endsWith("\n\n"));ck("part_length."+i,t.length-1===r.characters_without_newline);b64+=t.slice(0,-1);}
ck("base64_grammar",/^[A-Za-z0-9+/]*={0,2}$/.test(b64)&&b64.length%4===0);
const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",m={};for(let i=0;i<64;i++)m[alpha[i]]=i;
const clen=b64.length/4*3-(b64.endsWith("==")?2:b64.endsWith("=")?1:0),gz=new Uint8Array(clen);let gi=0;
for(let i=0;i<b64.length;i+=4){const n=(m[b64[i]]<<18)|(m[b64[i+1]]<<12)|((m[b64[i+2]]||0)<<6)|(m[b64[i+3]]||0);if(gi<clen)gz[gi++]=n>>>16;if(gi<clen)gz[gi++]=n>>>8;if(gi<clen)gz[gi++]=n;}
const gp=pin(gz);ck("gzip_pin",JSON.stringify(gp)===JSON.stringify(T.gzip));ck("gzip_header",gz[0]===31&&gz[1]===139&&gz[2]===8&&(gz[3]&224)===0);
const flags=gz[3],end=gz.length-8;let pos=10;if(flags&4){const n=gz[pos]|gz[pos+1]<<8;pos+=2+n;}for(const bit of[8,16])if(flags&bit){while(pos<end&&gz[pos]!==0)pos++;pos++;}if(flags&2)pos+=2;ck("header_bound",pos<=end);
const raw=new Uint8Array(T.raw.bytes);let at=0,buf=0,nb=0,blocks=0;
function bits(n){while(nb<n){if(pos>=end)throw Error("deflate truncated");buf|=gz[pos++]<<nb;nb+=8;}const x=buf&((1<<n)-1);buf>>>=n;nb-=n;return x;}
function hf(lens){const counts=new Uint32Array(16),next=new Uint32Array(16),tables=Array.from({length:16},()=>new Map());let max=0;for(const n of lens){if(n<0||n>15)throw Error("code length");if(n){counts[n]++;max=Math.max(max,n);}}let code=0;for(let n=1;n<=15;n++){code=(code+counts[n-1])<<1;next[n]=code;if(code+counts[n]>(1<<n))throw Error("oversubscribed Huffman");}lens.forEach((n,s)=>{if(n)tables[n].set(next[n]++,s);});return{max,tables};}
function sym(h){let c=0;for(let n=1;n<=h.max;n++){c=(c<<1)|bits(1);const v=h.tables[n].get(c);if(v!==undefined)return v;}throw Error("Huffman symbol");}

const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
let final=0;while(!final){
 final=bits(1);const type=bits(2);if(++blocks>100000)throw Error("block limit");
 if(type===0){buf=0;nb=0;const len=bits(16),nlen=bits(16);if((len^nlen)!==65535||at+len>raw.length)throw Error("stored block");for(let j=0;j<len;j++)raw[at++]=bits(8);continue;}
 if(type===3)throw Error("reserved block");let lh,dh;
 if(type===1){lh=hf(Array.from({length:288},(_,i)=>i<=143?8:i<=255?9:i<=279?7:8));dh=hf(Array(32).fill(5));}
 else{
  const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);
  for(let j=0;j<nc;j++)cl[order[j]]=bits(3);const ch=hf(cl),ls=[];
  while(ls.length<nl+nd){const s=sym(ch);if(s<=15)ls.push(s);else{let count,value;if(s===16){if(!ls.length)throw Error("repeat without prior");count=bits(2)+3;value=ls.at(-1);}else if(s===17){count=bits(3)+3;value=0;}else if(s===18){count=bits(7)+11;value=0;}else throw Error("length symbol");if(ls.length+count>nl+nd)throw Error("repeat bound");for(let j=0;j<count;j++)ls.push(value);}}
  if(ls[256]===0)throw Error("missing end");lh=hf(ls.slice(0,nl));dh=hf(ls.slice(nl));
 }
 for(;;){const s=sym(lh);if(s<256){if(at===raw.length)throw Error("raw limit");raw[at++]=s;continue;}if(s===256)break;if(s>285)throw Error("length code");const li=s-257,len=lb[li]+bits(le[li]),di=sym(dh);if(di>29)throw Error("distance code");const dist=db[di]+bits(de[di]);if(dist>at||at+len>raw.length)throw Error("back reference");for(let j=0;j<len;j++){raw[at]=raw[at-dist];at++;}}
}
ck("exact_member_boundary",pos===end);
const u32=i=>(gz[i]|gz[i+1]<<8|gz[i+2]<<16|gz[i+3]<<24)>>>0;ck("raw_length",at===T.raw.bytes&&u32(end+4)===at);
const table=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=c&1?0xedb88320^(c>>>1):c>>>1;table[i]=c>>>0;}let crc=0xffffffff;for(const b of raw)crc=table[(crc^b)&255]^(crc>>>8);ck("gzip_crc32",((crc^0xffffffff)>>>0)===u32(end));
const rp=pin(raw);ck("complete_original_raw_pin",JSON.stringify(rp)===JSON.stringify(T.raw));
let ascii=true;for(const b of raw)if(b>127){ascii=false;break;}ck("ascii_json",ascii);const chunks=[];for(let j=0;j<raw.length;j+=32768)chunks.push(String.fromCharCode(...raw.subarray(j,j+32768)));
return{text:chunks.join(""),raw_pin:rp,gzip_pin:gp,checks,blocks,qualification:"Lossless immutable original input recovery only; no consumed attempt, result, recurrence or classifier access."};
}
