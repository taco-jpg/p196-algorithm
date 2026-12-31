function decodeOriginalGzip(data, expectedBytes) {
  if (!(expectedBytes >= 0 && expectedBytes <= 33554432) || data.length < 18) throw Error("GZIP_SIZE");
  if (data[0] !== 31 || data[1] !== 139 || data[2] !== 8 || data[3] !== 0) throw Error("GZIP_HEADER_SCOPE");
  let pos=10, bits=0, available=0, written=0;
  const end=data.length-8, out=new Uint8Array(expectedBytes);
  function take(n) {
    while (available<n) { if(pos>=end) throw Error("DEFLATE_TRUNCATED"); bits|=data[pos++]<<available; available+=8; }
    const v=bits&((1<<n)-1); bits>>>=n; available-=n; return v;
  }
  function tree(lengths) {
    const counts=new Array(16).fill(0), next=new Array(16).fill(0), map=new Map();
    let maximum=0, code=0;
    for (const n of lengths) { if(n<0||n>15) throw Error("HUFFMAN_LENGTH"); if(n) {counts[n]++;maximum=Math.max(maximum,n);} }
    for(let n=1;n<=15;n++) {code=(code+counts[n-1])<<1; next[n]=code; if(code+counts[n]>(1<<n)) throw Error("HUFFMAN_OVERSUBSCRIBED");}
    for(let symbol=0;symbol<lengths.length;symbol++) {const n=lengths[symbol];if(n) map.set(n*65536+next[n]++,symbol);}
    return {map,maximum};
  }
  function symbol(t) {
    let code=0;
    for(let n=1;n<=t.maximum;n++) {code=(code<<1)|take(1);const v=t.map.get(n*65536+code);if(v!==undefined)return v;}
    throw Error("HUFFMAN_SYMBOL");
  }
  function emit(value) {if(written>=out.length)throw Error("DEFLATE_OUTPUT_LIMIT");out[written++]=value;}
  const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
  let last;
  do {
    last=take(1);const kind=take(2);
    if(kind===0) {bits=0;available=0;const n=take(16),inverse=take(16);if((n^inverse)!==65535)throw Error("STORED_LENGTH");for(let i=0;i<n;i++)emit(take(8));continue;}
    if(kind===3)throw Error("DEFLATE_RESERVED");
    let literals,distances;
    if(kind===1) {literals=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));distances=tree(new Array(32).fill(5));}
    else {
      const nl=take(5)+257,nd=take(5)+1,nc=take(4)+4,cl=new Array(19).fill(0);
      for(let i=0;i<nc;i++)cl[order[i]]=take(3);
      const ct=tree(cl),all=[];
      while(all.length<nl+nd) {
        const v=symbol(ct);
        if(v<=15)all.push(v);
        else {
          let n,value=0;
          if(v===16){if(!all.length)throw Error("REPEAT_WITHOUT_PREVIOUS");n=take(2)+3;value=all[all.length-1];}
          else if(v===17)n=take(3)+3;
          else if(v===18)n=take(7)+11;
          else throw Error("CODE_LENGTH_SYMBOL");
          if(all.length+n>nl+nd)throw Error("CODE_LENGTH_OVERFLOW");
          while(n--)all.push(value);
        }
      }
      if(!all[256])throw Error("MISSING_END_SYMBOL");
      literals=tree(all.slice(0,nl));distances=tree(all.slice(nl));
    }
    for(;;) {
      const s=symbol(literals);
      if(s<256){emit(s);continue;}
      if(s===256)break;
      if(s<257||s>285)throw Error("LENGTH_SYMBOL");
      const n=lengthBase[s-257]+take(lengthExtra[s-257]),ds=symbol(distances);
      if(ds>29)throw Error("DISTANCE_SYMBOL");
      const distance=distanceBase[ds]+take(distanceExtra[ds]);
      if(distance>written||written+n>out.length)throw Error("DEFLATE_BACKREFERENCE");
      for(let i=0;i<n;i++)emit(out[written-distance]);
    }
  } while(!last);
  if(written!==expectedBytes||pos!==end)throw Error("GZIP_EXACT_LENGTH");
  const u32=i=>(data[i]|data[i+1]<<8|data[i+2]<<16|data[i+3]<<24)>>>0;
  if(u32(data.length-4)!==expectedBytes)throw Error("GZIP_ISIZE");
  const table=new Uint32Array(256);
  for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=(c&1)?(0xedb88320^(c>>>1)):(c>>>1);table[n]=c>>>0;}
  let crc=0xffffffff;for(const byte of out)crc=table[(crc^byte)&255]^(crc>>>8);
  if(((crc^0xffffffff)>>>0)!==u32(end))throw Error("GZIP_CRC");
  return out;
}
