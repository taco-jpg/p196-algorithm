return function(H,Z,UTF,zip,expectedArchive) {
 const need=(v,c)=>{if(!v)throw Error(c);};
 need(zip instanceof Uint8Array&&zip.length>=22&&zip.length<=16777216,"ZIP_BOUND");
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 if(expectedArchive)need(same(H.identity(zip),expectedArchive),"ZIP_IDENTITY");
 const u16=p=>{need(p>=0&&p+2<=zip.length,"U16_BOUND");return zip[p]+256*zip[p+1];};
 const u32=p=>{need(p>=0&&p+4<=zip.length,"U32_BOUND");return (zip[p]+256*zip[p+1]+65536*zip[p+2]+16777216*zip[p+3])>>>0;};
 const u64=p=>{const v=u32(p)+4294967296*u32(p+4);need(Number.isSafeInteger(v),"U64_SAFE");return v;};
 let end=-1;for(let p=zip.length-22;p>=Math.max(0,zip.length-65557);p--){if(u32(p)===0x06054b50&&p+22+u16(p+20)===zip.length){end=p;break;}}
 need(end>=0&&u16(end+4)===0&&u16(end+6)===0,"EOCD");
 let count=u16(end+10),size=u32(end+12),offset=u32(end+16),centralEnd=end;
 need(u16(end+8)===count,"ENTRY_DISKS");
 if(count===65535||size===0xffffffff||offset===0xffffffff){
  need(end>=20&&u32(end-20)===0x07064b50&&u32(end-16)===0&&u32(end-4)===1,"ZIP64_LOCATOR");
  const q=u64(end-12);need(u32(q)===0x06064b50&&u64(q+4)>=44&&q+12+u64(q+4)===end-20,"ZIP64_EOCD");
  need(u32(q+16)===0&&u32(q+20)===0&&u64(q+24)===u64(q+32),"ZIP64_DISKS");
  count=u64(q+32);size=u64(q+40);offset=u64(q+48);centralEnd=q;
 }
 need(count===3&&offset>=0&&size>=46*count&&offset+size===centralEnd,"CENTRAL_BOUNDS");
 const allowed=new Set(["evidence.tar.gz","log-transport.json","publication.json"]),entries=[];let p=offset,total=0;
 for(let i=0;i<count;i++){
  need(p+46<=centralEnd&&u32(p)===0x02014b50,"CENTRAL_HEADER");
  const flags=u16(p+8),method=u16(p+10),crc=u32(p+16),n=u16(p+28),extra=u16(p+30),comment=u16(p+32);
  need(!(flags&65)&&[0,8].includes(method)&&u16(p+34)===0,"MEMBER_FLAGS");
  const next=p+46+n+extra+comment;need(n>0&&next<=centralEnd,"CENTRAL_ROW_BOUND");
  const name=UTF(zip.slice(p+46,p+46+n));need(allowed.has(name)&&!entries.some(e=>e.name===name),"MEMBER_NAME");
  const mode=u32(p+38)>>>16;need((mode&0xf000)===0||(mode&0xf000)===0x8000,"MEMBER_REGULAR");
  let expanded=u32(p+24),compressed=u32(p+20),local=u32(p+42);
  if(expanded===0xffffffff||compressed===0xffffffff||local===0xffffffff){
   let q=p+46+n,found=false;
   while(q<p+46+n+extra){need(q+4<=p+46+n+extra,"EXTRA_HEADER");const tag=u16(q),len=u16(q+2),last=q+4+len;need(last<=p+46+n+extra,"EXTRA_BOUND");
    if(tag===1){let z=q+4;if(expanded===0xffffffff){need(z+8<=last,"EXPANDED64");expanded=u64(z);z+=8;}if(compressed===0xffffffff){need(z+8<=last,"COMPRESSED64");compressed=u64(z);z+=8;}if(local===0xffffffff){need(z+8<=last,"OFFSET64");local=u64(z);z+=8;}found=true;}q=last;
   }need(found,"ZIP64_EXTRA_REQUIRED");
  }
  total+=expanded;need(expanded<=16777216&&total<=33554432&&local>=0&&local+30<=offset,"MEMBER_SIZE_BOUND");
  need(u32(local)===0x04034b50,"LOCAL_SIGNATURE");
  const localName=u16(local+26),localExtra=u16(local+28),start=local+30+localName+localExtra;
  need(start+compressed<=offset&&UTF(zip.slice(local+30,local+30+localName))===name,"LOCAL_NAME_BOUND");
  need(entries.every(e=>start+compressed<=e.local||local>=e.data_end),"NONOVERLAP");
  const e={name,flags,method,crc,compressed,expanded,offset:local,local,data_end:start+compressed};
  const bytes=Z.member(zip,0,e);need(bytes.length===expanded,"EXPANDED_IDENTITY");
  entries.push({...e,identity:H.identity(bytes),bytes});p=next;
 }
 need(p===centralEnd&&entries.length===allowed.size,"COMPLETE_CENTRAL_DIRECTORY");
 return {archive_identity:H.identity(zip),central_directory:{offset,size,count},entries,archive_members_executed:false};
};