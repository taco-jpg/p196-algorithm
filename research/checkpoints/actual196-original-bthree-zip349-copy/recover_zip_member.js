module.exports = function recoverZipMember(a,spec,U,inflate) {
const vp=new DataView(a.buffer,a.byteOffset,a.byteLength),u16=i=>vp.getUint16(i,true),u32=i=>vp.getUint32(i,true);
const archive=U.pin(a);for(const k of["bytes","sha256","git_blob"])if(archive[k]!==spec.archive[k])throw Error("archive pin");
let end=-1;for(let i=a.length-22;i>=Math.max(0,a.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===a.length){end=i;break;}
if(end<0||u16(end+4)||u16(end+6)||u16(end+8)!==u16(end+10))throw Error("end");
const count=u16(end+10),size=u32(end+12),start=u32(end+16);if(count>1024||start+size!==end)throw Error("directory");
let off=start,total=0,selected=null;const seen=new Set();
for(let i=0;i<count;i++){if(off+46>end||u32(off)!==0x02014b50)throw Error("entry");const nl=u16(off+28),el=u16(off+30),cl=u16(off+32),last=off+46+nl+el+cl;if(last>end)throw Error("name");const name=U.decodeUtf8(a.slice(off+46,off+46+nl));if(seen.has(name))throw Error("duplicate");seen.add(name);const r={name,flags:u16(off+8),method:u16(off+10),crc:u32(off+16),compressed:u32(off+20),raw:u32(off+24),local:u32(off+42)};if(r.flags&1||r.raw>16777216)throw Error("member");total+=r.raw;if(total>134217728)throw Error("total");if(name===spec.object_member.path)selected=r;off=last;}
if(off!==end||!selected)throw Error("selection");const z=selected,l=z.local;if(u32(l)!==0x04034b50||u16(l+6)!==z.flags||u16(l+8)!==z.method)throw Error("local");
if(U.decodeUtf8(a.slice(l+30,l+30+u16(l+26)))!==z.name||z.raw!==spec.object_member.bytes)throw Error("member identity");
const dataStart=l+30+u16(l+26)+u16(l+28);if(dataStart+z.compressed>start)throw Error("compressed bound");
const compressed=a.slice(dataStart,dataStart+z.compressed),raw=z.method===0?compressed:z.method===8?inflate(compressed,z.raw):null;if(!raw)throw Error("method");const pin=U.pin(raw);for(const k of["bytes","sha256","git_blob"])if(pin[k]!==spec.object_member[k])throw Error("object "+k);
let crc=0xffffffff;for(const b of raw){crc^=b;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;if(crc!==z.crc)throw Error("CRC");
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",chunks=[];for(let i=0;i<raw.length;i+=3){const x=(raw[i]<<16)|((raw[i+1]||0)<<8)|(raw[i+2]||0);chunks.push(alphabet[x>>>18&63]+alphabet[x>>>12&63]+(i+1<raw.length?alphabet[x>>>6&63]:"=")+(i+2<raw.length?alphabet[x&63]:"="));}
return{base64:chunks.join(""),report:{status:"EXACT_ACCEPTED_OBJECT_BYTES_RECOVERED",archive,parts:spec.parts,member:spec.object_member,central_entries:count,total_uncompressed_bytes:total,selected_record:z,object:pin,crc32:crc,provider_compiles:0,provider_replays:0,qualification:spec.qualification}};
};
