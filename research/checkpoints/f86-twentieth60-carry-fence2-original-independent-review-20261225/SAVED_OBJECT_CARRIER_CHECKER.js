function reconstructSavedObject(files, index, H) {
  const checks = [];
  function check(name, pass) { checks.push({check:name,passed:!!pass}); if (!pass) throw new Error(name); }
  check("twelve ordered saved text chunks", index.chunk_count === 12 && index.chunks.length === 12);
  const parts = [];
  for (let n=0;n<index.chunks.length;n++) {
    const row=index.chunks[n], text=files[row.path], pin=H.fingerprint(text);
    check("chunk "+n+" exact index/path", row.index===n && row.path==="object_base64/"+String(n).padStart(4,"0")+".txt");
    check("chunk "+n+" complete text fingerprint", pin.bytes===row.bytes && pin.sha256===row.sha256 && pin.git_blob_sha1===row.git_blob_sha1);
    parts.push(text);
  }
  const s=parts.join("");
  check("exact joined character count",s.length===index.base64_characters && s.length===9317484 && s.length%4===0);
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const map=new Int16Array(128); map.fill(-1);
  for(let i=0;i<alphabet.length;i++) map[alphabet.charCodeAt(i)]=i;
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
  const count=s.length/4*3-pad, bytes=new Uint8Array(count);
  check("bounded decoded size",count===index.original_object.bytes && count===6988112);
  let k=0;
  for(let p=0;p<s.length;p+=4) {
    const last=p+4===s.length;
    const a=map[s.charCodeAt(p)],b=map[s.charCodeAt(p+1)];
    const c=s[p+2]==="="?64:map[s.charCodeAt(p+2)];
    const d=s[p+3]==="="?64:map[s.charCodeAt(p+3)];
    if(!(a>=0&&a<64&&b>=0&&b<64&&c>=0&&c<=64&&d>=0&&d<=64)) throw new Error("invalid base64 quartet "+p);
    if((c===64||d===64)&&!last) throw new Error("interior base64 padding");
    if(c===64&&(d!==64||(b&15)!==0)) throw new Error("noncanonical two-byte padding");
    if(c!==64&&d===64&&(c&3)!==0) throw new Error("noncanonical one-byte padding");
    bytes[k++]=(a<<2)|(b>>4);
    if(c!==64) bytes[k++]=((b&15)<<4)|(c>>2);
    if(d!==64) bytes[k++]=((c&3)<<6)|d;
  }
  check("strict quartets and exact decoded position",k===count);
  const header=H.utf8("blob "+count+"\0"), gitInput=new Uint8Array(header.length+bytes.length);
  gitInput.set(header);gitInput.set(bytes,header.length);
  const table=new Uint32Array(256);
  for(let i=0;i<256;i++){let c=i;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);table[i]=c>>>0;}
  let crc=0xffffffff;for(const b of bytes)crc=(crc>>>8)^table[(crc^b)&255];
  const result={bytes:count,sha256:H.sha256bytes(bytes),git_blob_sha1:H.sha1bytes(gitInput),crc32:((crc^0xffffffff)>>>0).toString(16).padStart(8,"0")};
  check("complete binary SHA256",result.sha256===index.original_object.sha256);
  check("complete binary Git blob",result.git_blob_sha1===index.original_object.git_blob_sha1);
  check("complete binary CRC32",result.crc32===index.original_object.crc32);
  return {schema:1,status:"PASS_SAVED_BASE64_OBJECT_RECONSTRUCTION",object:result,checks,check_count:checks.length,failed:[],saved_chunk_count:12,standalone_base64_reconstructions:1,compact_decoder_invocations:0,original_provider_requests:0,project_executions:0};
}
