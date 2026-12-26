function extractPublishedZipMember(zip, row, inflateRaw) {
  const u16=p=>zip[p]+256*zip[p+1];
  const u32=p=>(zip[p]+256*zip[p+1]+65536*zip[p+2]+16777216*zip[p+3])>>>0;
  const p=row.offset;
  if(u32(p)!==0x04034b50 || u16(p+6)!==row.flags || u16(p+8)!==row.method) throw Error("local ZIP header mismatch "+row.name);
  if(row.flags!==0 || row.method!==8 || row.bytes>8*1024*1024) throw Error("unsupported bounded ZIP member");
  const nameBytes=zip.slice(p+30,p+30+u16(p+26));
  let localName=""; for(const x of nameBytes){if(x>127)throw Error("non-ASCII member");localName+=String.fromCharCode(x);}
  if(localName!==row.name || u32(p+14)!==row.crc || u32(p+18)!==row.compressed || u32(p+22)!==row.bytes) throw Error("central/local mismatch "+row.name);
  const start=p+30+u16(p+26)+u16(p+28);
  if(start+row.compressed>zip.length)throw Error("member range");
  const raw=inflateRaw(zip.slice(start,start+row.compressed));
  if(raw.length!==row.bytes)throw Error("expanded size mismatch");
  let crc=0xffffffff;
  for(const x of raw){crc^=x;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}
  if(((crc^0xffffffff)>>>0)!==row.crc)throw Error("CRC mismatch "+row.name);
  return raw;
}
