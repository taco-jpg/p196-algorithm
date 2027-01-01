return function(H,B,parts,envelopeRaw,inventoryRaw,publishedRaw){
const env=JSON.parse(envelopeRaw),inv=JSON.parse(inventoryRaw),archive=new Uint8Array(env.binary.bytes);
for(const p of env.parts)archive.set(B.base64(parts[p.role].slice(0,-1)),p.offset);
const u16=o=>archive[o]+archive[o+1]*256,u32=o=>(archive[o]+archive[o+1]*256+archive[o+2]*65536+archive[o+3]*16777216)>>>0;
let end=-1;for(let i=archive.length-22;i>=Math.max(0,archive.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===archive.length){end=i;break;}
if(end<0||u16(end+4)!==0||u16(end+6)!==0||u16(end+8)!==679||u16(end+10)!==679||u32(end+12)+u32(end+16)!==end)throw Error("EXACT_ZIP_CENTRAL_DOMAIN");
const table=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=c&1?0xedb88320^(c>>>1):c>>>1;table[n]=c>>>0;}
const crc=bytes=>{let c=0xffffffff;for(const x of bytes)c=table[(c^x)&255]^(c>>>8);return(c^0xffffffff)>>>0;};
const inventory=Object.fromEntries(inv.members.map(x=>[x.path,x])),members={},central=[];let pos=u32(end+16);
for(let n=0;n<679;n++){
 if(u32(pos)!==0x02014b50)throw Error("CENTRAL_SIGNATURE");
 const nameLen=u16(pos+28),extra=u16(pos+30),comment=u16(pos+32),path=B.utf8(archive.slice(pos+46,pos+46+nameLen)),entry=inventory[path],body=publishedRaw["members/"+path],flags=u16(pos+8),method=u16(pos+10),compressed=u32(pos+20),bytes=u32(pos+24),checksum=u32(pos+16),local=u32(pos+42);
 if(!entry||typeof body!=="string"||Object.hasOwn(members,path)||entry.directory||entry.compressed_bytes!==compressed||entry.crc32!==checksum||entry.identity.bytes!==bytes||crc(H.utf8(body))!==checksum)throw Error("CENTRAL_MEMBER "+path);
 if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method||B.utf8(archive.slice(local+30,local+30+u16(local+26)))!==path||local+30+u16(local+26)+u16(local+28)+compressed>u32(end+16))throw Error("LOCAL_MEMBER "+path);
 members[path]=body;central.push({path,method,flags,crc32:checksum,bytes,compressed_bytes:compressed,local_offset:local});pos+=46+nameLen+extra+comment;
}
if(pos!==end||Object.keys(inventory).length!==679||Object.values(members).reduce((n,s)=>n+H.utf8(s).length,0)!==14442132)throw Error("COMPLETE_ZIP_CENSUS");
return {members,central,report:{schema:"p196.Root.common03.original-central-directory-join.v1",status:"PASS_ALL_679_CENTRAL_LOCAL_HEADERS_AND_PRESERVED_MEMBER_CRCS",archive:env.binary,central_entries:679,whole_member_bodies:679,expanded_bytes:14442132,Root_reinflation_performed:false,original_reader_all_member_CRCs_read:inv.all_regular_member_CRCs_read,new_original_requests:0,native_acceptance:false}};
};