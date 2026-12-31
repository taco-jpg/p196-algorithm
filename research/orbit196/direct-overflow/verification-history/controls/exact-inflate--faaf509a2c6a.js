return function inflateExact(Pako,D,B,record,limit){
function need(x,m){if(!x)throw Error(m)}
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
need(Number.isSafeInteger(limit)&&limit>0&&limit<=16777216,"Invalid raw bound");
need(record.original&&Number.isSafeInteger(record.original.bytes)&&record.original.bytes>=0&&record.original.bytes<=limit,"Original exceeds bound");
need(record.compressed&&Number.isSafeInteger(record.compressed.bytes)&&record.compressed.bytes>=0&&record.compressed.bytes<=262144,"Compressed exceeds bound");
need(Array.isArray(record.parts)&&record.parts.length<=128,"Invalid compressed parts");
const packed=new Uint8Array(record.compressed.bytes);let z=0;
for(const part of record.parts){need(typeof part==="string"&&part.length<=65536,"Oversize base64 part");const a=D.base64(part);need(z+a.length<=packed.length,"Compressed overflow");packed.set(a,z);z+=a.length;}
need(z===packed.length&&same(B.pinBytes(packed),record.compressed),"Compressed identity mismatch");
const bytes=new Uint8Array(record.original.bytes);let used=0;const inflator=new Pako.Inflate({chunkSize:32768});
inflator.onData=chunk=>{need(used+chunk.length<=bytes.length,"Inflated output exceeds exact original size");bytes.set(chunk,used);used+=chunk.length;};
need(inflator.push(packed,true)===true&&inflator.err===0&&inflator.ended,"Invalid or incomplete zlib");
need(used===bytes.length&&same(B.pinBytes(bytes),record.original),"Original identity mismatch");
return bytes;
};