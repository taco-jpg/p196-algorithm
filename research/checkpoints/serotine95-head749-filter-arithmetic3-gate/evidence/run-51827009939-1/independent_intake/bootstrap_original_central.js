"use strict";
function bootstrapOriginalCentral(expected, tail, tailOffset, manifestPin, manifest, recovered, U) {
 const need=(x,m)=>{if(!x)throw Error(m);},safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x===""||x==="."||x==="..")&&!/^[A-Za-z]:/.test(p);
 need(tail instanceof Uint8Array&&tail.length<=2097152&&tailOffset+tail.length===expected.bytes&&expected.bytes<=67108864,"BOUNDED_FINAL_CHUNK");
 const v=new DataView(tail.buffer,tail.byteOffset,tail.byteLength),u16=p=>v.getUint16(p,true),u32=p=>v.getUint32(p,true);
 let end=-1;
 for(let i=tail.length-22;i>=Math.max(0,tail.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===tail.length){end=i;break;}
 need(end>=0&&u16(end+4)===0&&u16(end+6)===0&&u16(end+8)===u16(end+10),"SINGLE_DISK_END");
 const count=u16(end+10),size=u32(end+12),central=u32(end+16);
 need(count>0&&count<=240&&size!==0xffffffff&&central!==0xffffffff&&central>=tailOffset&&central+size===tailOffset+end,"CENTRAL_EXTENT_AND_CAP");
 const members={};let at=central-tailOffset,total=0;
 for(let i=0;i<count;i++){
  need(at+46<=end&&u32(at)===0x02014b50,"CENTRAL_SIGNATURE");
  const flags=u16(at+8),compression=u16(at+10),crc32=u32(at+16).toString(16).padStart(8,"0"),compressed_bytes=u32(at+20),bytes=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),disk=u16(at+34),attrs=u32(at+38),local_offset=u32(at+42);
  need(at+46+nl+el+cl<=end,"CENTRAL_FIELD_BOUND");
  const path=U.utf8decode(tail.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
  need(safe(path)&&!members[path]&&!disk&&!(flags&1)&&[0,8].includes(compression)&&[0,0o100000].includes(type),"SAFE_UNIQUE_CENTRAL_MEMBER");
  need(bytes<=67108864&&compressed_bytes!==0xffffffff&&local_offset<central,"MEMBER_CAP");
  const pin=path==="artifact-bindings.json"?manifestPin:manifest.files[path],prior=recovered["members/"+path];
  need(pin&&pin.bytes===bytes&&/^[a-f0-9]{64}$/.test(pin.sha256),"ORIGINAL_MANIFEST_SIZE_SHA_PIN");
  if(prior)need(prior.bytes===pin.bytes&&prior.sha256===pin.sha256&&/^[a-f0-9]{40}$/.test(prior.git_blob),"RECOVERED_MEMBER_BINDING");
  members[path]={bytes,compressed_bytes,compression,crc32,sha256:pin.sha256,git_blob:prior?prior.git_blob:null,git_binding:prior?"RECORDED_ORIGINAL_GIT_BLOB":"COMPUTE_FROM_AUTHENTICATED_ORIGINAL_MEMBER",local_offset,flags,carrier_path:prior?"members/"+path:null};
  total+=bytes;need(total<=268435456,"TOTAL_EXPANSION_CAP");at+=46+nl+el+cl;
 }
 need(at===end&&Object.keys(manifest.files).length+1===count&&Object.keys(manifest.files).every(p=>members[p])&&members["artifact-bindings.json"],"COMPLETE_MANIFEST_DIRECTORY");
 return{schema:"p196-original-central-bootstrap-v1",member_count:count,manifest_pin_count:count-1,uncompressed_bytes:total,original_manifest_sha256:manifestPin.sha256,central_offset:central,central_bytes:size,members,provenance:"Derived from the original ZIP final chunk and separately pinned original manifest; whole-ZIP SHA/Git verification is mandatory before any intake acceptance."};
}
