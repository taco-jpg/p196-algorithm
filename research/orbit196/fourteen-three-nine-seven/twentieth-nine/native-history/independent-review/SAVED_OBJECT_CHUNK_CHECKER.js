function fingerprintSavedObjectChunks(files,carrier,H) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
  let offset=0;const parts=[];
  for(let i=0;i<carrier.chunks.length;i++){
    const c=carrier.chunks[i],s=files[c.path],p=H.fingerprint(s);
    if(c.index!==i||c.offset!==offset||s.length!==c.characters||!["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===c[k]))throw Error("Saved chunk differs "+c.path);
    parts.push(s);offset+=s.length;
  }
  const s=parts.join("");if(offset!==carrier.base64_characters||s.length%4)throw Error("Saved base64 length");
  let pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
  const bytes=new Uint8Array(s.length/4*3-pad);let out=0;
  for(let i=0;i<s.length;i+=4){
    const a=s.charCodeAt(i),b=s.charCodeAt(i+1),c=s.charCodeAt(i+2),d=s.charCodeAt(i+3),last=i+4===s.length;
    const x=a<128?table[a]:-1,y=b<128?table[b]:-1,z=c===61?0:c<128?table[c]:-1,w=d===61?0:d<128?table[d]:-1;
    if(x<0||y<0||z<0||w<0||((c===61||d===61)&&!last)||(c===61&&d!==61)||(c===61&&(y&15))||(d===61&&c!==61&&(z&3)))throw Error("Noncanonical saved base64 quartet");
    const n=(x<<18)|(y<<12)|(z<<6)|w;bytes[out++]=(n>>>16)&255;if(c!==61)bytes[out++]=(n>>>8)&255;if(d!==61)bytes[out++]=n&255;
  }
  if(out!==bytes.length)throw Error("Object decode length");
  const crcTable=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=(c&1)?(0xedb88320^(c>>>1)):(c>>>1);crcTable[n]=c>>>0;}
  let crc=0xffffffff;for(const b of bytes)crc=crcTable[(crc^b)&255]^(crc>>>8);
  const header=H.utf8("blob "+bytes.length+"\0"),git=new Uint8Array(header.length+bytes.length);git.set(header);git.set(bytes,header.length);
  const result={bytes:bytes.length,sha256:H.sha256bytes(bytes),git_blob_sha1:H.sha1bytes(git),crc32:((crc^0xffffffff)>>>0).toString(16).padStart(8,"0")};
  for(const k of ["bytes","sha256","git_blob_sha1","crc32"])if(result[k]!==carrier.original[k])throw Error("Complete saved object mismatch "+k);
  return {schema:1,status:"PASS_COMPLETE_SAVED_OBJECT_CHUNKS",chunk_count:carrier.chunks.length,base64_characters:s.length,object:result,scope:"Plain base64 reconstruction of already-decoded saved object chunks only; no gzip/DEFLATE, compact decoder, original provider, verifier or project execution."};
}
