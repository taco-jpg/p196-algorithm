function decodeZlibBase64Portable(text, expectedBytes) {
  const compact=text.replace(/\s+/g,"");
  if(compact.length%4!==0 || !/^[A-Za-z0-9+/]*={0,2}$/.test(compact))throw Error("Invalid base64");
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const pad=compact.endsWith("==")?2:compact.endsWith("=")?1:0;
  const packed=new Uint8Array(compact.length/4*3-pad);
  let wp=0;
  for(let i=0;i<compact.length;i+=4){
    const a=abc.indexOf(compact[i]),b=abc.indexOf(compact[i+1]),c=compact[i+2]==="="?0:abc.indexOf(compact[i+2]),d=compact[i+3]==="="?0:abc.indexOf(compact[i+3]);
    const n=(a<<18)|(b<<12)|(c<<6)|d;
    if(wp<packed.length)packed[wp++]=(n>>>16)&255;
    if(wp<packed.length)packed[wp++]=(n>>>8)&255;
    if(wp<packed.length)packed[wp++]=n&255;
  }
  if(packed.length<6 || (packed[0]&15)!==8 || (packed[0]>>>4)>7 || ((packed[0]<<8)+packed[1])%31!==0 || (packed[1]&32))throw Error("Unsupported zlib header");
  if(!Number.isSafeInteger(expectedBytes)||expectedBytes<0||expectedBytes>32*1024*1024)throw Error("Output size limit");
  const out=new Uint8Array(expectedBytes);
  let bit=16,pos=0;
  const read=n=>{
    let v=0;
    for(let i=0;i<n;i++){
      if(bit>=8*(packed.length-4))throw Error("Truncated deflate");
      v|=((packed[bit>>>3]>>>(bit&7))&1)<<i;bit++;
    }
    return v;
  };
  const huffman=lengths=>{
    const count=new Array(16).fill(0),next=new Array(16).fill(0),tables=Array.from({length:16},()=>new Map());
    for(const n of lengths){if(n<0||n>15)throw Error("Code length");if(n)count[n]++;}
    let code=0;
    for(let n=1;n<=15;n++){code=(code+count[n-1])*2;if(code+count[n]>(1<<n))throw Error("Oversubscribed tree");next[n]=code;}
    for(let sym=0;sym<lengths.length;sym++){const n=lengths[sym];if(n)tables[n].set(next[n]++,sym);}
    return ()=>{let c=0;for(let n=1;n<=15;n++){c=(c<<1)|read(1);if(tables[n].has(c))return tables[n].get(c);}throw Error("Invalid Huffman code");};
  };
  const put=v=>{if(pos>=out.length)throw Error("Inflated output exceeds pin");out[pos++]=v;};
  const lenBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lenExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let last=0;
  do {
    last=read(1);const type=read(2);
    if(type===0){
      bit=(bit+7)&~7;const len=read(16),nlen=read(16);
      if((len^nlen)!==65535)throw Error("Stored length mismatch");
      for(let n=0;n<len;n++)put(read(8));
      continue;
    }
    let lit,dist;
    if(type===1){
      lit=huffman(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));
      dist=huffman(new Array(32).fill(5));
    } else if(type===2){
      const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;
      const canonicalOrder=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
      const cl=new Array(19).fill(0);
      for(let n=0;n<nc;n++)cl[canonicalOrder[n]]=read(3);
      const code=huffman(cl),lens=[];
      while(lens.length<nl+nd){
        const sym=code();
        if(sym<16)lens.push(sym);
        else {
          let repeat,val;
          if(sym===16){if(!lens.length)throw Error("Repeat without predecessor");repeat=read(2)+3;val=lens[lens.length-1];}
          else if(sym===17){repeat=read(3)+3;val=0;}
          else if(sym===18){repeat=read(7)+11;val=0;}
          else throw Error("Bad length symbol");
          if(lens.length+repeat>nl+nd)throw Error("Length repeat overflow");
          while(repeat--)lens.push(val);
        }
      }
      if(lens[256]===0)throw Error("Missing end code");
      lit=huffman(lens.slice(0,nl));dist=huffman(lens.slice(nl));
    } else throw Error("Reserved block type");
    while(true){
      const sym=lit();
      if(sym<256){put(sym);continue;}
      if(sym===256)break;
      if(sym<257||sym>285)throw Error("Invalid length symbol");
      const ix=sym-257,length=lenBase[ix]+read(lenExtra[ix]),ds=dist();
      if(ds>29)throw Error("Invalid distance symbol");
      const distance=distBase[ds]+read(distExtra[ds]);
      if(distance>pos)throw Error("Invalid backward distance");
      for(let n=0;n<length;n++)put(out[pos-distance]);
    }
  } while(!last);
  const end=(bit+7)>>>3;
  if(end+4!==packed.length||pos!==expectedBytes)throw Error("Size/trailer mismatch");
  let a=1,b=0;
  for(let i=0;i<out.length;i++){a=(a+out[i])%65521;b=(b+a)%65521;}
  const adler=((b<<16)|a)>>>0;
  const recorded=((packed[end]<<24)|(packed[end+1]<<16)|(packed[end+2]<<8)|packed[end+3])>>>0;
  if(adler!==recorded)throw Error("Adler mismatch");
  return Array.from(out);
}
