function decodePinnedGzipBase64(text, expectedCompressedBytes, expectedRawBytes) {
  "use strict";
  if (!Number.isSafeInteger(expectedCompressedBytes) || expectedCompressedBytes < 18 ||
      expectedCompressedBytes > 1048576 || !Number.isSafeInteger(expectedRawBytes) ||
      expectedRawBytes < 0 || expectedRawBytes > 16777216) throw Error("Invalid declared bounds");
  const encoded = text.endsWith("\n") ? text.slice(0,-1) : text;
  if (!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(encoded))
    throw Error("Noncanonical base64 syntax");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const bytes=new Uint8Array(expectedCompressedBytes);let n=0;
  for(let i=0;i<encoded.length;i+=4) {
    const a=alphabet.indexOf(encoded[i]),b=alphabet.indexOf(encoded[i+1]);
    const c=encoded[i+2]==="="?0:alphabet.indexOf(encoded[i+2]);
    const d=encoded[i+3]==="="?0:alphabet.indexOf(encoded[i+3]);
    if(encoded[i+2]==="=" && (b&15))throw Error("Nonzero base64 padding");
    if(encoded[i+3]==="=" && encoded[i+2]!=="=" && (c&3))throw Error("Nonzero base64 padding");
    const v=(a<<18)|(b<<12)|(c<<6)|d;
    const group=[(v>>>16)&255];if(encoded[i+2]!=="=")group.push((v>>>8)&255);
    if(encoded[i+3]!=="=")group.push(v&255);
    for(const x of group){if(n>=bytes.length)throw Error("Compressed overflow");bytes[n++]=x;}
  }
  if(n!==bytes.length)throw Error("Compressed length mismatch");
  if(bytes[0]!==31||bytes[1]!==139||bytes[2]!==8||bytes[3]!==0)
    throw Error("Expected single gzip member with no optional header");
  const end=bytes.length-8;let bit=80,used=0,blocks=0;
  const output=new Uint8Array(expectedRawBytes);
  function take(k){let v=0;for(let j=0;j<k;j++){
    if(bit>=end*8)throw Error("Truncated deflate");
    v|=((bytes[bit>>>3]>>>(bit&7))&1)<<j;bit++;
  }return v;}
  function put(x){if(used>=output.length)throw Error("Raw overflow");output[used++]=x;}
  function tree(lengths,allowEmpty=false){
    const counts=new Array(16).fill(0),maps=Array.from({length:16},()=>new Map());
    let max=0;for(const l of lengths){if(!Number.isInteger(l)||l<0||l>15)throw Error("Code length");if(l){counts[l]++;max=Math.max(max,l);}}
    if(!max&&!allowEmpty)throw Error("Empty Huffman tree");
    let left=1;for(let k=1;k<=15;k++){left=left*2-counts[k];if(left<0)throw Error("Oversubscribed Huffman tree");}
    const next=new Array(16).fill(0);let code=0;
    for(let k=1;k<=15;k++){code=(code+counts[k-1])<<1;next[k]=code;}
    lengths.forEach((l,sym)=>{if(l)maps[l].set(next[l]++,sym);});
    return {maps,max};
  }
  function symbol(t){let code=0;for(let k=1;k<=t.max;k++){
    code=(code<<1)|take(1);if(t.maps[k].has(code))return t.maps[k].get(code);
  }throw Error("Invalid Huffman code");}
  const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  do {
    if(++blocks>100000)throw Error("Block bound");
    final=take(1);const kind=take(2);
    if(kind===0){
      bit=(bit+7)&~7;const count=take(16),inverse=take(16);
      if((count^inverse)!==65535)throw Error("Stored block length complement");
      for(let i=0;i<count;i++)put(take(8));
      continue;
    }
    if(kind===3)throw Error("Reserved deflate block");
    let lit,dist;
    if(kind===1){
      lit=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));
      dist=tree(new Array(32).fill(5));
    } else {
      const nl=take(5)+257,nd=take(5)+1,nc=take(4)+4;
      if(nl>286||nd>32)throw Error("Dynamic alphabet bounds");
      const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=new Array(19).fill(0);
      for(let j=0;j<nc;j++)cl[order[j]]=take(3);
      const ct=tree(cl),all=[];
      while(all.length<nl+nd){
        const s=symbol(ct);let count=1,value=s;
        if(s===16){if(!all.length)throw Error("Repeat without predecessor");count=take(2)+3;value=all[all.length-1];}
        else if(s===17){count=take(3)+3;value=0;}
        else if(s===18){count=take(7)+11;value=0;}
        else if(s>15)throw Error("Invalid code-length symbol");
        if(all.length+count>nl+nd)throw Error("Code-length overflow");
        for(let j=0;j<count;j++)all.push(value);
      }
      if(all[256]===0)throw Error("Missing end-of-block");
      lit=tree(all.slice(0,nl));dist=tree(all.slice(nl),true);
    }
    for(;;){
      const s=symbol(lit);if(s<256){put(s);continue;}if(s===256)break;
      if(s<257||s>285)throw Error("Reserved length symbol");
      const li=s-257,len=lengthBase[li]+take(lengthExtra[li]),ds=symbol(dist);
      if(ds>29)throw Error("Reserved distance symbol");
      const distance=distanceBase[ds]+take(distanceExtra[ds]);
      if(distance<1||distance>used)throw Error("Invalid backward distance");
      for(let j=0;j<len;j++)put(output[used-distance]);
    }
  } while(!final);
  if(((bit+7)>>>3)!==end)throw Error("Trailing deflate data or extra gzip member");
  if(used!==expectedRawBytes)throw Error("Raw length mismatch");
  const u32=p=>(bytes[p]|(bytes[p+1]<<8)|(bytes[p+2]<<16)|(bytes[p+3]<<24))>>>0;
  if(u32(end+4)!==(used>>>0))throw Error("Gzip ISIZE mismatch");
  let crc=0xffffffff;
  for(const b of output){crc^=b;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}
  crc=(crc^0xffffffff)>>>0;if(crc!==u32(end))throw Error("Gzip CRC mismatch");
  let raw="";for(let i=0;i<output.length;i+=8192){
    const chunk=output.subarray(i,Math.min(i+8192,output.length));
    for(const b of chunk)if(b>127)throw Error("Expected ASCII JSON");
    raw+=String.fromCharCode(...chunk);
  }
  return {raw,compressed_bytes:Array.from(bytes),blocks,crc32:crc,raw_bytes:used};
}
