
return function verifySavedTransducerArchive() {
 const H=new Function(load("root275BoundedHashHelperSource"))();
 const S=new Function(load("streamingHashHelperSource"))();
 const B=new Function(load("base64HelperSource"))();
 const Z=new Function(load("zipHelperSource"))();
 const manifest=load("transducer_courier_DATA_file_original.zip.parts.json").doc;
 const expected=manifest.whole, archive=new Uint8Array(expected.bytes), whole=S.createBlobHasher(expected.bytes), rows=[];
 const assert=(ok,label)=>{if(!ok)throw Error(label);};
 assert(expected.bytes===25696175&&manifest.parts.length===25&&manifest.part_count===25&&manifest.decoded_part_cap===1048576,"fixed archive envelope");
 let offset=0;
 for(let i=0;i<manifest.parts.length;i++){
   const part=manifest.parts[i],record=load("transducer_courier_DATA_file_"+part.name),body=record.body;
   assert(part.index===i+1&&part.offset===offset&&part.name==="original.zip.part-"+String(i+1).padStart(4,"0")+".b64","part order");
   assert(body.endsWith("\n")&&!/[\r\t ]/.test(body)&&body.slice(0,-1).indexOf("\n")<0,"canonical base64 framing");
   assert(record.pin.git_blob===part.stored.git_blob&&record.pin.sha256===part.stored.sha256&&record.pin.bytes===part.stored.bytes,"stored part");
   const bytes=B(body),hash=S.createBlobHasher(bytes.length);hash.updateBytes(bytes);const pin=hash.digest();
   assert(pin.bytes===part.decoded.bytes&&pin.bytes<=1048576&&pin.git_blob===part.decoded.git_blob&&pin.sha256===part.decoded.sha256,"decoded part");
   archive.set(bytes,offset);whole.updateBytes(bytes);rows.push({index:part.index,offset,stored:record.pin,decoded:pin});offset+=bytes.length;
 }
 const actual=whole.digest();
 assert(offset===expected.bytes&&actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===expected.git_blob,"whole compressed archive");
 const u16=i=>archive[i]|archive[i+1]<<8,u32=i=>(archive[i]|archive[i+1]<<8|archive[i+2]<<16|archive[i+3]<<24)>>>0;
 let end=-1;
 for(let p=archive.length-22;p>=Math.max(0,archive.length-65557);p--)if(u32(p)===0x06054b50&&p+22+u16(p+20)===archive.length){end=p;break;}
 assert(end>=0&&u16(end+4)===0&&u16(end+6)===0&&u16(end+8)===u16(end+10),"classic single disk EOCD");
 const count=u16(end+10),size=u32(end+12),start=u32(end+16);
 assert(count!==65535&&count<=512&&size!==4294967295&&size<=2097152&&start!==4294967295&&start+size<=end,"central bounds");
 const saved=load("transducer_courier_DATA_file_zip-directory.json").doc,entries=[],selected=[],names=new Set();
 let pos=start,declared=0;
 function ascii(a){let s="";for(const b of a){assert(b<128,"observed ASCII member name");s+=String.fromCharCode(b);}return s;}
 for(let i=0;i<count;i++){
   assert(pos+46<=start+size&&u32(pos)===0x02014b50,"central header");
   const flags=u16(pos+8),method=u16(pos+10),crc=u32(pos+16),compressed=u32(pos+20),expanded=u32(pos+24),n=u16(pos+28),x=u16(pos+30),c=u16(pos+32),disk=u16(pos+34),offset=u32(pos+42);
   assert(pos+46+n+x+c<=start+size&&disk===0&&compressed!==4294967295&&expanded!==4294967295&&offset!==4294967295,"central entry bounds");
   const name=ascii(archive.slice(pos+46,pos+46+n));assert(!names.has(name),"duplicate member");names.add(name);declared+=expanded;
   const evidence=saved.entries[i];assert(evidence.path===name&&evidence.bytes===expanded&&evidence.compressed_bytes===compressed&&evidence.method===method&&evidence.crc32_declared===crc,"saved central metadata");
   const entry={path:name,flags,method,crc,compressed,expanded,offset};entries.push(entry);
   if(["publication.json","cache-publication-phase.json","cache-publication-phase.log"].includes(name)){
     assert(expanded<=262144&&u32(offset)===0x04034b50,"selected local bounds");
     const localName=ascii(archive.slice(offset+30,offset+30+u16(offset+26)));assert(localName===name,"local name");
     const bytes=Z.member(archive,0,entry),hash=S.createBlobHasher(bytes.length);hash.updateBytes(bytes);const pin=hash.digest(),stored=load("transducer_courier_DATA_file_"+name),expectedBytes=H.utf8(stored.body);
     assert(bytes.length===expectedBytes.length&&bytes.every((b,k)=>b===expectedBytes[k]),"exact selected payload bytes");
     assert(pin.git_blob===stored.pin.git_blob&&pin.sha256===stored.pin.sha256&&pin.bytes===stored.pin.bytes,"selected identity");
     selected.push({path:name,identity:pin,crc32:Z.crc32(bytes),central_index:i,local_offset:offset});
   }
   pos+=46+n+x+c;
 }
 assert(pos===start+size&&count===saved.entries.length&&selected.length===3&&declared===saved.declared_expanded_bytes&&declared<=134217728,"directory closure");
 return {schema:"p196.transducer-sync.tail-recovery.root-saved-archive-verification.v1",status:"PASS_WHOLE_COMPRESSED_ARCHIVE_AND_THREE_EXACT_SELECTED_PAYLOADS",parts:rows,archive:actual,directory:{offset:start,bytes:size,entries:count,declared_expanded_bytes:declared},selected,unselected_members_inflated:0,unselected_member_crc_or_payload_verification:false,original_requests:0,native_invocations:0};
};
