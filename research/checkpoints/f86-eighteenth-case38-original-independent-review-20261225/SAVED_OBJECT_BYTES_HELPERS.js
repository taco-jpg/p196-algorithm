function savedBase64Bytes(s){
 if(typeof s!=="string"||s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("noncanonical saved base64 alphabet");
 const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",lut=new Int16Array(128);lut.fill(-1);
 for(let i=0;i<64;i++)lut[alphabet.charCodeAt(i)]=i;
 const n=s.length/4*3-pad,out=new Uint8Array(n);let k=0;
 for(let i=0;i<s.length;i+=4){
  const a=lut[s.charCodeAt(i)],b=lut[s.charCodeAt(i+1)],c=s[i+2]==="="?0:lut[s.charCodeAt(i+2)],d=s[i+3]==="="?0:lut[s.charCodeAt(i+3)];
  if(a<0||b<0||c<0||d<0)throw Error("invalid saved base64");
  if(i+4===s.length&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0)))throw Error("nonzero base64 padding bits");
  const v=(a<<18)|(b<<12)|(c<<6)|d;
  if(k<n)out[k++]=(v>>>16)&255;if(k<n)out[k++]=(v>>>8)&255;if(k<n)out[k++]=v&255;
 }
 if(k!==n)throw Error("saved base64 size");
 return out;
}
function savedCRC32(bytes){
 const table=new Uint32Array(256);
 for(let i=0;i<256;i++){let v=i;for(let j=0;j<8;j++)v=(v>>>1)^((v&1)?0xedb88320:0);table[i]=v>>>0;}
 let c=0xffffffff;for(const b of bytes)c=(c>>>8)^table[(c^b)&255];
 return ((c^0xffffffff)>>>0).toString(16).padStart(8,"0");
}
function verifySavedPrivate38Object(carrier,chunks,H){
 const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 let offset=0;
 for(const row of carrier.chunks){const body=chunks[row.path],p=H.fingerprint(body);check("whole_chunk:"+row.path,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1&&body.length===row.characters&&row.offset===offset);offset+=body.length;}
 const joined=carrier.chunks.map(r=>chunks[r.path]).join("");
 check("exact_chunk_count",carrier.chunks.length===14);
 check("exact_base64_join",joined.length===carrier.base64_characters&&joined.length===14342936&&offset===joined.length);
 const bytes=savedBase64Bytes(joined),head=H.utf8("blob "+bytes.length+"\0"),gitBytes=new Uint8Array(head.length+bytes.length);gitBytes.set(head);gitBytes.set(bytes,head.length);
 const pin={bytes:bytes.length,sha256:H.sha256bytes(bytes),git_blob_sha1:H.sha1bytes(gitBytes),crc32:savedCRC32(bytes)};
 check("complete_original_object",pin.bytes===10757200&&pin.bytes===carrier.original_bytes&&pin.sha256===carrier.original_sha256&&pin.git_blob_sha1===carrier.original_git_blob_sha1&&pin.crc32==="c5ad5117");
 return{schema:1,status:"PASS_COMPLETE_SAVED_PRIVATE38_OBJECT_BYTES",checks,count:checks.length,failed:[],object:pin,method:"Reassemble14 already-saved base64 text chunks; no gzip/compact decoding or original-provider acquisition.",original_provider_requests:0,compact_decoder_invocations:0};
}
