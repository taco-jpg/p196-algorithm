return function(){
 const need=(v,c)=>{if(!v)throw Error(c);};
 function base64(raw){const s=raw.replace(/[\r\n]/g,""),alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  need(s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s),"BASE64_SYNTAX");
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let p=0;
  for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]),v=(a<<18)|(b<<12)|(c<<6)|d;
   if(p<out.length)out[p++]=v>>>16;if(p<out.length)out[p++]=v>>>8&255;if(p<out.length)out[p++]=v&255;
   if(i+4===s.length){if(pad===2)need((b&15)===0,"BASE64_PAD_BITS");if(pad===1)need((c&3)===0,"BASE64_PAD_BITS");}}
  return out;
 }
 function utf8(a){let p=0,part=[],result="";while(p<a.length){const x=a[p++];let cp,n,min;if(x<128){cp=x;n=0;min=0;}else if(x>=194&&x<=223){cp=x&31;n=1;min=128;}else if(x>=224&&x<=239){cp=x&15;n=2;min=2048;}else if(x>=240&&x<=244){cp=x&7;n=3;min=65536;}else throw Error("UTF8_LEAD");
   need(p+n<=a.length,"UTF8_LENGTH");for(let j=0;j<n;j++){const y=a[p++];need((y&192)===128,"UTF8_CONTINUATION");cp=(cp<<6)|(y&63);}
   need(cp>=min&&cp<=1114111&&!(cp>=55296&&cp<=57343),"UTF8_CODEPOINT");part.push(String.fromCodePoint(cp));if(part.length===4096){result+=part.join("");part=[];}}
  return result+part.join("");
 }
 const crcTable=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=c&1?(c>>>1)^0xedb88320:c>>>1;crcTable[i]=c>>>0;}
 function crc32(a){let c=0xffffffff;for(const b of a)c=(c>>>8)^crcTable[(c^b)&255];return(c^0xffffffff)>>>0;}
 function huffman(lengths){const counts=new Int32Array(16),next=new Int32Array(16),map=new Int32Array(65536);map.fill(-1);let maximum=0;
  for(const n of lengths){need(Number.isInteger(n)&&n>=0&&n<=15,"HUFFMAN_LENGTH");if(n){counts[n]++;maximum=Math.max(maximum,n);}}
  let left=1,code=0;for(let n=1;n<=15;n++){left=left*2-counts[n];need(left>=0,"HUFFMAN_OVERSUBSCRIBED");code=(code+counts[n-1])<<1;next[n]=code;}
  for(let symbol=0;symbol<lengths.length;symbol++){const n=lengths[symbol];if(n){const k=(1<<n)|next[n]++;need(map[k]===-1,"HUFFMAN_DUPLICATE");map[k]=symbol;}}
  return{map,maximum};
 }
 const LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
 const LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const DB=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 const DE=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const ORDER=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
 function gunzip(a,expected,cap=33554432){need(a instanceof Uint8Array&&a.length>=18,"GZIP_BODY");need(Number.isInteger(expected)&&expected>=0&&expected<=cap,"GZIP_OUTPUT_CAP");need(a[0]===31&&a[1]===139&&a[2]===8&&a[3]===0,"GZIP_OWNED_HEADER");
  const end=a.length-8,word=p=>(a[p]|a[p+1]<<8|a[p+2]<<16|a[p+3]<<24)>>>0;need(word(end+4)===expected,"GZIP_ISIZE");
  const out=new Uint8Array(expected);let p=10,buf=0,bits=0,pos=0,blocks=0;
  const read=n=>{while(bits<n){need(p<end,"DEFLATE_INPUT_BOUND");buf|=a[p++]<<bits;bits+=8;}const v=buf&((1<<n)-1);buf>>>=n;bits-=n;return v;};
  const symbol=t=>{let k=1;for(let n=1;n<=t.maximum;n++){k=(k<<1)|read(1);if(t.map[k]>=0)return t.map[k];}throw Error("HUFFMAN_SYMBOL");};
  let final=0;while(!final){need(++blocks<=a.length*8,"DEFLATE_BLOCK_BOUND");final=read(1);const kind=read(2);
   if(kind===0){if(bits%8)read(bits%8);const len=read(16),inv=read(16);need((len^inv)===65535&&pos+len<=expected,"STORED_BLOCK_LENGTH");for(let i=0;i<len;i++)out[pos++]=read(8);continue;}
   need(kind===1||kind===2,"DEFLATE_BLOCK_TYPE");let lit,dist;
   if(kind===1){lit=huffman(Array.from({length:288},(_,n)=>n<=143?8:n<=255?9:n<=279?7:8));dist=huffman(Array(32).fill(5));}
   else{const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;need(nl<=286&&nd<=32,"DYNAMIC_COUNTS");const cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[ORDER[i]]=read(3);const codes=huffman(cl),lengths=[];
    while(lengths.length<nl+nd){const v=symbol(codes);if(v<=15)lengths.push(v);else{let count,value;if(v===16){need(lengths.length>0,"REPEAT_PREDECESSOR");count=read(2)+3;value=lengths[lengths.length-1];}else if(v===17){count=read(3)+3;value=0;}else if(v===18){count=read(7)+11;value=0;}else throw Error("CODE_LENGTH_SYMBOL");need(lengths.length+count<=nl+nd,"REPEAT_BOUND");for(let j=0;j<count;j++)lengths.push(value);}}
    need(lengths[256]>0,"END_SYMBOL");lit=huffman(lengths.slice(0,nl));dist=huffman(lengths.slice(nl));}
   while(true){const v=symbol(lit);if(v<256){need(pos<expected,"LITERAL_OUTPUT_BOUND");out[pos++]=v;}else if(v===256)break;else{need(v>=257&&v<=285,"LENGTH_SYMBOL");const index=v-257,length=LB[index]+read(LE[index]),ds=symbol(dist);need(ds<30,"DISTANCE_SYMBOL");const distance=DB[ds]+read(DE[ds]);need(distance>0&&distance<=pos&&distance<=32768&&pos+length<=expected,"MATCH_BOUNDS");for(let j=0;j<length;j++){out[pos]=out[pos-distance];pos++;}}}
  }
  need(p===end&&pos===expected,"DEFLATE_EXACT_CONSUMPTION");need(crc32(out)===word(end),"GZIP_CRC32");return out;
 }
 return{base64,utf8,crc32,gunzip};
};