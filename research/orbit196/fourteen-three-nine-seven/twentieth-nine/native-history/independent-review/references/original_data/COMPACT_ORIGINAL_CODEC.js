"use strict";
/* Bounded single-member gzip DATA decoder. Own RFC1951/RFC1952 implementation.
   No filesystem, network, subprocess, project code or Lean execution. */
function compactNeed(ok,message){if(!ok)throw Error(message);}
function compactU32(a,p){return(a[p]|a[p+1]<<8|a[p+2]<<16|a[p+3]<<24)>>>0;}
function compactCRC32(a){
 const table=new Uint32Array(256);
 for(let n=0;n<256;n++){let c=n;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);table[n]=c>>>0;}
 let c=0xffffffff;for(let i=0;i<a.length;i++)c=(c>>>8)^table[(c^a[i])&255];return(c^0xffffffff)>>>0;
}
function compactBase64Decode(s,maxBytes){
 compactNeed(typeof s==="string"&&s.length%4===0&&s.length<=4*Math.ceil(maxBytes/3),"base64 length");
 compactNeed(s.length===0||s.length>=4,"base64 quartet bound");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const padding=s.endsWith("==")?2:s.endsWith("=")?1:0,length=s.length/4*3-padding;
 compactNeed(length>=0&&length<=maxBytes,"base64 bound");
 const out=new Uint8Array(length);let p=0;
 for(let i=0;i<s.length;i+=4){
  const x=alphabet.indexOf(s[i]),y=alphabet.indexOf(s[i+1]),z=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),w=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
  compactNeed((s[i+2]!=="="||(i+4===s.length&&s[i+3]==="="))&&(s[i+3]!=="="||i+4===s.length),"base64 padding placement");
  compactNeed(x>=0&&y>=0&&z>=0&&w>=0,"base64 code");
  if(p<length)out[p++]=(x<<2)|(y>>4);
  if(p<length)out[p++]=((y&15)<<4)|(z>>2);
  if(p<length)out[p++]=((z&3)<<6)|w;
 }
 if(padding===2)compactNeed((alphabet.indexOf(s[s.length-3])&15)===0,"base64 padding bits");
 if(padding===1)compactNeed((alphabet.indexOf(s[s.length-2])&3)===0,"base64 padding bits");
 return out;
}
function compactBase64Encode(a){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",parts=[];let part="";
 for(let i=0;i<a.length;i+=3){const x=a[i],y=i+1<a.length?a[i+1]:0,z=i+2<a.length?a[i+2]:0;part+=alphabet[x>>2]+alphabet[((x&3)<<4)|(y>>4)]+(i+1<a.length?alphabet[((y&15)<<2)|(z>>6)]:"=")+(i+2<a.length?alphabet[z&63]:"=");if(part.length>=16384){parts.push(part);part="";}}
 parts.push(part);return parts.join("");
}
function compactBytesFingerprint(a,H){
 const header=H.utf8("blob "+a.length+"\0"),gitInput=new Uint8Array(header.length+a.length);gitInput.set(header);gitInput.set(a,header.length);
 return {bytes:a.length,sha256:H.sha256bytes(a),git_blob_sha1:H.sha1bytes(gitInput)};
}
function compactUTF8(a){
 const pieces=[];let part="";
 for(let i=0;i<a.length;){
  const first=a[i++];let code,more,min;
  if(first<128){code=first;more=0;min=0;}
  else if(first>=194&&first<=223){code=first&31;more=1;min=128;}
  else if(first>=224&&first<=239){code=first&15;more=2;min=2048;}
  else if(first>=240&&first<=244){code=first&7;more=3;min=65536;}
  else throw Error("invalid UTF8 lead");
  compactNeed(i+more<=a.length,"truncated UTF8");
  for(let j=0;j<more;j++){const b=a[i++];compactNeed((b&192)===128,"invalid UTF8 continuation");code=(code<<6)|(b&63);}
  compactNeed(code>=min&&code<=0x10ffff&&!(code>=0xd800&&code<=0xdfff),"invalid UTF8 scalar");
  part+=String.fromCodePoint(code);if(part.length>=8192){pieces.push(part);part="";}
 }
 pieces.push(part);return pieces.join("");
}
function gunzipCompactBounded(a,expectedBytes,maxRawBytes=16*1024*1024,maxCompressedBytes=4*1024*1024){
 compactNeed(a instanceof Uint8Array&&a.length>=20&&a.length<=maxCompressedBytes,"gzip compressed bound");
 compactNeed(Number.isInteger(expectedBytes)&&expectedBytes>=0&&expectedBytes<=maxRawBytes,"gzip raw bound");
 compactNeed(a[0]===31&&a[1]===139&&a[2]===8&&a[3]===0,"gzip exporter header");
 const end=a.length-8,expectedCRC=compactU32(a,end),isize=compactU32(a,end+4);
 compactNeed(isize===expectedBytes,"gzip ISIZE");
 let pos=10,buffer=0,bits=0,outPos=0,blockCount=0;
 const out=new Uint8Array(expectedBytes),blockTypes=[0,0,0],stats={literal_bytes:0,backreferences:0,max_distance:0,max_length:0};
 function read(n){compactNeed(n>=0&&n<=16,"bit read width");while(bits<n){compactNeed(pos<end,"truncated deflate");buffer|=a[pos++]<<bits;bits+=8;}const value=buffer&((1<<n)-1);buffer>>>=n;bits-=n;return value;}
 function huffman(lengths){
  const counts=new Uint16Array(16),next=new Uint16Array(16),tables=Array.from({length:16},()=>new Map());let max=0;
  for(const n of lengths){compactNeed(Number.isInteger(n)&&n>=0&&n<=15,"Huffman length");if(n){counts[n]++;max=Math.max(max,n);}}
  let remaining=1,code=0;
  for(let n=1;n<=15;n++){remaining=(remaining<<1)-counts[n];compactNeed(remaining>=0,"oversubscribed Huffman tree");code=(code+(n===1?0:counts[n-1]))<<1;next[n]=code;}
  for(let symbol=0;symbol<lengths.length;symbol++){const n=lengths[symbol];if(!n)continue;let c=next[n]++,reversed=0;for(let j=0;j<n;j++){reversed=(reversed<<1)|(c&1);c>>>=1;}tables[n].set(reversed,symbol);}
  return {max,tables};
 }
 function symbol(tree){let code=0;for(let n=1;n<=tree.max;n++){code|=read(1)<<(n-1);const value=tree.tables[n].get(code);if(value!==undefined)return value;}throw Error("invalid Huffman symbol");}
 const lengthBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
 const lengthExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const distanceBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 const distanceExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
 let last=0;
 do{
  compactNeed(++blockCount<=65536,"deflate block bound");last=read(1);const type=read(2);compactNeed(type!==3,"reserved deflate block");blockTypes[type]++;
  if(type===0){
   buffer=0;bits=0;const length=read(16),inverse=read(16);
   compactNeed((length^inverse)===65535&&outPos+length<=out.length,"stored block bound");
   for(let j=0;j<length;j++)out[outPos++]=read(8);stats.literal_bytes+=length;continue;
  }
  let lit,dist;
  if(type===1){
   lit=huffman(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=huffman(Array(32).fill(5));
  }else{
   const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;compactNeed(nl<=286&&nd<=32,"dynamic alphabet bound");
   const cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=read(3);
   const ct=huffman(cl),lengths=[];
   while(lengths.length<nl+nd){
    const x=symbol(ct);if(x<=15){lengths.push(x);continue;}
    let n,value=0;
    if(x===16){compactNeed(lengths.length>0,"repeat without predecessor");n=read(2)+3;value=lengths[lengths.length-1];}
    else if(x===17)n=read(3)+3;
    else if(x===18)n=read(7)+11;
    else throw Error("invalid code-length symbol");
    compactNeed(lengths.length+n<=nl+nd,"code-length repeat overflow");
    for(let j=0;j<n;j++)lengths.push(value);
   }
   compactNeed(lengths[256]>0,"missing end-of-block code");lit=huffman(lengths.slice(0,nl));dist=huffman(lengths.slice(nl));
  }
  while(true){
   const x=symbol(lit);
   if(x<256){compactNeed(outPos<out.length,"literal output overflow");out[outPos++]=x;stats.literal_bytes++;continue;}
   if(x===256)break;
   compactNeed(x>=257&&x<=285,"reserved length symbol");
   const i=x-257,length=lengthBase[i]+read(lengthExtra[i]),d=symbol(dist);compactNeed(d>=0&&d<30,"reserved distance symbol");
   const distance=distanceBase[d]+read(distanceExtra[d]);
   compactNeed(distance>=1&&distance<=32768&&distance<=outPos&&outPos+length<=out.length,"invalid backreference");
   stats.backreferences++;stats.max_distance=Math.max(stats.max_distance,distance);stats.max_length=Math.max(stats.max_length,length);
   for(let j=0;j<length;j++){out[outPos]=out[outPos-distance];outPos++;}
  }
 }while(!last);
 compactNeed(outPos===expectedBytes&&pos===end,"gzip exact stream boundary");
 const crc=compactCRC32(out);compactNeed(crc===expectedCRC,"gzip CRC32");
 return {bytes:out,crc32:crc.toString(16).padStart(8,"0"),blocks:blockTypes,block_count:blockCount,...stats};
}
function decodeCompactProjection(log,H,expected){
 compactNeed(typeof log==="string"&&log.length<=10*1024*1024,"compact log bound");
 compactNeed(expected&&Array.isArray(expected.paths)&&expected.paths.length===9&&new Set(expected.paths).size===9,"exact nine-path expectation");
 const prefix="P196_EVIDENCE_JSON ",records=[];let echoes=0;
 for(const line of log.split("\n")){const i=line.indexOf(prefix);if(i<0)continue;const body=line.slice(i+prefix.length).trimStart();if(!body.startsWith("{")){echoes++;continue;}records.push(JSON.parse(body));}
 const errors=records.filter(r=>r.kind==="projection_error"),ends=records.filter(r=>r.kind==="complete");
 compactNeed(errors.length===0&&ends.length===1,"projection incomplete or failed");
 const end=ends[0],schema="p196-evidence-gzip-base64-v1";
 compactNeed(end.projection_schema===schema&&end.scope==="POST_PRESERVATION_BYTE_PROJECTION"&&end.transport_complete===true,"compact projection schema");
 compactNeed(end.native_acceptance_claimed===false&&end.projected_partial_objects_are_not_accepted===true,"projection cannot admit objects");
 for(const key of ["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"])compactNeed(end[key]===0,"projection action counter");
 compactNeed(H.canon(end.expected_paths)===H.canon(expected.paths.slice().sort()),"projection expected paths");
 compactNeed(["success","failure","cancelled"].includes(end.recorded_job_status),"recorded job state");
 const descriptors=records.filter(r=>r.kind==="file"),chunks=records.filter(r=>r.kind==="chunk");
 compactNeed(records.length===descriptors.length+chunks.length+1,"unexpected projection records");
 const names=new Set(),out=[],missing=end.missing_files;
 compactNeed(Array.isArray(end.files)&&Array.isArray(missing)&&new Set(missing.map(r=>r.path)).size===missing.length,"complete path domains");
 let rawTotal=0,compressedTotal=0;
 for(const d of descriptors){
  compactNeed(typeof d.path==="string"&&expected.paths.includes(d.path)&&!names.has(d.path),"file domain or duplicate");names.add(d.path);
  compactNeed(!d.path.startsWith("/")&&!d.path.includes("\\")&&!d.path.includes("\0")&&!d.path.split("/").some(x=>["",".",".."].includes(x)),"unsafe projected path");
  compactNeed(d.encoding==="gzip+base64"&&Number.isInteger(d.bytes)&&d.bytes>=0&&d.bytes<=16*1024*1024,"raw file bound");
  compactNeed(Number.isInteger(d.compressed_bytes)&&d.compressed_bytes>=20&&d.compressed_bytes<=4*1024*1024,"compressed file bound");
  compactNeed(/^[0-9a-f]{64}$/.test(d.sha256)&&/^[0-9a-f]{64}$/.test(d.compressed_sha256)&&/^[0-9a-f]{8}$/.test(d.crc32),"digest syntax");
  rawTotal+=d.bytes;compressedTotal+=d.compressed_bytes;
  compactNeed(rawTotal<=16*1024*1024&&compressedTotal<=4*1024*1024,"total projection bound");
  compactNeed(d.chunks===Math.ceil(d.compressed_bytes/24576),"chunk count");
  const parts=chunks.filter(r=>r.path===d.path).sort((a,b)=>a.index-b.index);
  compactNeed(parts.length===d.chunks,"missing chunks");
  const packed=new Uint8Array(d.compressed_bytes);let offset=0;
  for(let i=0;i<parts.length;i++){
   const r=parts[i];compactNeed(r.index===i&&r.offset===offset&&r.offset===i*24576,"chunk order");
   const bytes=compactBase64Decode(r.base64,24576);
   compactNeed(r.bytes===bytes.length&&bytes.length===Math.min(24576,d.compressed_bytes-offset)&&H.sha256bytes(bytes)===r.sha256,"chunk bytes and digest");
   packed.set(bytes,offset);offset+=bytes.length;
  }
  compactNeed(offset===packed.length&&H.sha256bytes(packed)===d.compressed_sha256,"compressed whole digest");
  const decoded=gunzipCompactBounded(packed,d.bytes),fp=compactBytesFingerprint(decoded.bytes,H);
  compactNeed(fp.sha256===d.sha256&&decoded.crc32===d.crc32,"raw whole digest and CRC");
  compactNeed(Number.isInteger(d.original_zip_mode_raw)&&d.original_zip_mode_raw>=0&&d.original_zip_mode_raw<=65535&&[0,32768].includes(d.original_zip_mode_raw&61440),"regular original ZIP mode");
  compactNeed(d.original_permission_mode===(d.original_zip_mode_raw&4095)&&d.original_zip_mode===d.original_permission_mode,"original ZIP permissions");
  if(expected.bindings&&expected.bindings[d.path])for(const k of ["bytes","sha256"])compactNeed(fp[k]===expected.bindings[d.path][k],"fixed expected member "+d.path);
  const descriptor=Object.fromEntries(Object.entries(d).filter(([k])=>k!=="kind"));
  compactNeed(end.files.filter(r=>H.canon(r)===H.canon(descriptor)).length===1,"complete descriptor join");
  out.push({path:d.path,...fp,crc32:decoded.crc32,original_zip_mode:d.original_zip_mode,original_zip_mode_raw:d.original_zip_mode_raw,original_permission_mode:d.original_permission_mode,base64:compactBase64Encode(decoded.bytes),gzip_blocks:decoded.blocks});
 }
 compactNeed(end.files.length===out.length&&chunks.every(c=>names.has(c.path)),"complete file domain");
 compactNeed(missing.every(r=>expected.paths.includes(r.path)&&!names.has(r.path)&&r.reason==="absent_from_preserved_original"),"missing path declaration");
 compactNeed(names.size+missing.length===expected.paths.length,"complete presence partition");
 compactNeed(end.all_expected_members_present===(missing.length===0),"presence flag");
 if(end.recorded_job_status==="success")compactNeed(missing.length===0,"successful job missing evidence");
 compactNeed(end.raw_bytes===rawTotal&&end.compressed_bytes===compressedTotal,"transport total bindings");
 compactNeed(end.original_inner_archive&&Number.isInteger(end.original_inner_archive.bytes)&&end.original_inner_archive.bytes>0&&/^[0-9a-f]{64}$/.test(end.original_inner_archive.sha256),"sealed archive binding");
 return {receipt:{schema:1,status:"PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA",projection_schema:schema,files:out.map(({base64,...r})=>r),file_count:out.length,chunk_count:chunks.length,raw_bytes:rawTotal,compressed_bytes:compressedTotal,echoes,missing_files:missing,recorded_job_status:end.recorded_job_status,original_inner_archive:end.original_inner_archive,native_acceptance:false,Lean_execution:0,provider_requests:0},files:out};
}
