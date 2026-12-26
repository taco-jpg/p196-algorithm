
function inspectZip(data, decodeUTF8) {
 const view=new DataView(data.buffer,data.byteOffset,data.byteLength),n=data.length,rows=[],seen=new Set();
 const u16=o=>{if(o<0||o+2>n)throw Error("ZIP16 bound");return view.getUint16(o,true);};
 const u32=o=>{if(o<0||o+4>n)throw Error("ZIP32 bound");return view.getUint32(o,true);};
 let e=-1;for(let i=n-22;i>=Math.max(0,n-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===n){e=i;break;}
 if(e<0||u16(e+4)!==0||u16(e+6)!==0||u16(e+8)!==u16(e+10))throw Error("ZIP EOCD/single volume");
 const count=u16(e+10),size=u32(e+12),begin=u32(e+16);if(count<1||count>4096||begin+size!==e)throw Error("ZIP central bounds");
 let off=begin,total=0;
 for(let k=0;k<count;k++){
  if(u32(off)!==0x02014b50)throw Error("ZIP central signature");
  const flags=u16(off+8),method=u16(off+10),crc=u32(off+16),compressed=u32(off+20),bytes=u32(off+24),nameLen=u16(off+28),extra=u16(off+30),comment=u16(off+32),disk=u16(off+34),external=u32(off+38),local=u32(off+42);
  if(off+46+nameLen+extra+comment>e||compressed>67108864||bytes>33554432||disk!==0||flags&1||![0,8].includes(method)||local>=begin)throw Error("ZIP recordbounds/type");
  const nameBytes=data.subarray(off+46,off+46+nameLen),path=decodeUTF8(nameBytes);
  if(!path||path.startsWith("/")||path.includes("\\")||path.includes(":")||path.split("/").some(p=>p===""||p==="."||p===".."||p.toUpperCase()==="TRANSFER_PRIVATE.JSON")||seen.has(path)||[...path].some(c=>c.charCodeAt(0)<32||c.charCodeAt(0)===127))throw Error("ZIP unsafe path");
  seen.add(path);const mode=external>>>16;if((mode&61440)!==0&&(mode&61440)!==32768)throw Error("ZIP nonregular mode");
  if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method||u16(local+26)!==nameLen)throw Error("ZIP local/central metadata");
  const dataStart=local+30+nameLen+u16(local+28);if(dataStart+compressed>begin||decodeUTF8(data.subarray(local+30,local+30+nameLen))!==path)throw Error("ZIP local name/bounds");
  if(!(flags&8)&&(u32(local+14)!==crc||u32(local+18)!==compressed||u32(local+22)!==bytes))throw Error("ZIP local sizes/CRC");
  total+=bytes;if(total>268435456)throw Error("ZIP expansionbound");
  rows.push({path,flags,method,crc32:crc.toString(16).padStart(8,"0"),compressed_bytes:compressed,bytes,original_zip_mode:mode&4095,local_offset:local,data_offset:dataStart});
  off+=46+nameLen+extra+comment;
 }
 if(off!==e)throw Error("ZIP incomplete central stream");
 const sorted=[...rows].sort((a,b)=>a.local_offset-b.local_offset);for(let i=1;i<sorted.length;i++)if(sorted[i-1].data_offset+sorted[i-1].compressed_bytes>sorted[i].local_offset)throw Error("ZIP overlapping payloads");
 return {count,expanded_bytes:total,central_offset:begin,central_bytes:size,eocd_offset:e,rows};
}
function inflateMember(archive,row,pako,crc32) {
 let out;
 if(row.method===0){if(row.bytes!==row.compressed_bytes)throw Error("Stored size mismatch");out=archive.slice(row.data_offset,row.data_offset+row.bytes);}
 else {out=new Uint8Array(row.bytes);let wrote=0;const z=new pako.Inflate({raw:true,chunkSize:65536});z.onData=function(part){if(wrote+part.length>row.bytes)throw Error("Deflate expansion exceeded declared bound");out.set(part,wrote);wrote+=part.length;};z.push(archive.subarray(row.data_offset,row.data_offset+row.compressed_bytes),true);if(z.err!==0||!z.ended||wrote!==row.bytes||z.strm.total_in!==row.compressed_bytes)throw Error("Incomplete rawDeflate member");}
 if(crc32(out)!==row.crc32)throw Error("Original member CRC mismatch "+row.path);return out;
}
