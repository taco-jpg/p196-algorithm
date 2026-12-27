function loadActual376IndependentInput(manifest,parts,U){
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const read=w=>{U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),norm(w.record),"whole saved input wrapper");return JSON.parse(w.body);};
const m=read(manifest);if(m.schema!=="p196-actual376-independent-input-manifest-v1"||!Array.isArray(parts)||parts.length!==m.parts.length||parts.length!==14||m.complete_input_record.bytes>33554432)throw Error("Complete input bounds");
const out=new Uint8Array(m.complete_input_record.bytes);let offset=0;
for(let i=0;i<parts.length;i++){U.assertIdentity(norm(parts[i].record),norm(m.parts[i].record),"exact saved part");const p=read(parts[i]);if(p.schema!=="p196-actual376-independent-input-part-v1"||p.index!==i+1||p.total_parts!==14||p.offset!==offset)throw Error("Input order");const b=U.decodeCanonicalBase64(p.base64,786432);U.assertIdentity(U.rawIdentity(b),norm(p.raw_record),"raw input part");U.assertIdentity(norm(p.raw_record),norm(m.parts[i].raw_record),"manifest raw part");if(b.length===0||b.length>786432||offset+b.length>out.length)throw Error("Part size");out.set(b,offset);offset+=b.length;}
if(offset!==out.length)throw Error("Missing input bytes");U.assertIdentity(U.rawIdentity(out),norm(m.complete_input_record),"complete assembled input");const body=U.utf8Decode(out,33554432);return{record:U.rawIdentity(out),body,value:JSON.parse(body)};
}
