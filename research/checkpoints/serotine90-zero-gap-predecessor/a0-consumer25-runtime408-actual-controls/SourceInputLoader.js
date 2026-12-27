/* Assemble only the complete authored source-check input. No native or actual-output reader is invoked. */
function loadA0Consumer25Runtime408OuterSourceInput(manifestWrapper,parts,U){
  const need=(p,m)=>{if(!p)throw Error("A0 source assembly: "+m);};
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
  const whole=w=>{
    need(w&&typeof w.body==="string"&&w.record,"Complete original source wrapper");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),"Source wrapper");
    return JSON.parse(w.body);
  };
  const manifest=whole(manifestWrapper);
  need(manifest.schema==="p196-a0-consumer25-runtime408-outer-controls-source-manifest-v1"&&
    manifest.status==="COMPLETE_SOURCE_ONLY_INPUT_PARTS","Source manifest schema/state");
  const expected=pin(manifest.complete_input_record);
  need(Number.isSafeInteger(expected.bytes)&&expected.bytes>0&&expected.bytes<=U.LIMITS.logical_record_bytes,"Complete source input byte bound");
  need(Array.isArray(manifest.parts)&&manifest.parts.length===manifest.part_count&&
    manifest.parts.length>0&&manifest.parts.length<=128,"Bounded exact source input parts");
  same(Object.keys(parts).sort(),manifest.parts.map(p=>p.filename).sort(),"Exact source part set");
  const bytes=new Uint8Array(expected.bytes),seen=new Set(),records=[];let offset=0;
  for(let i=0;i<manifest.parts.length;i++){
    const row=manifest.parts[i];
    need(row.number===i&&row.offset===offset&&/^SourceInput\.part-\d{3}\.json$/.test(row.filename)&&!seen.has(row.filename),"Ordered unique source part");
    seen.add(row.filename);
    const wrapper=parts[row.filename];
    U.assertIdentity(pin(wrapper.record),pin(row.record),"Expected complete source part record");
    const part=whole(wrapper);
    need(part.schema==="p196-a0-consumer25-runtime408-outer-controls-source-part-v1"&&part.number===i&&part.offset===offset,"Exact source part header");
    U.assertIdentity(pin(part.whole_record),expected,"Unchanged whole source input identity");
    U.assertIdentity(pin(part.raw_record),pin(row.raw_record),"Unchanged raw piece identity");
    const piece=U.decodeCanonicalBase64(part.base64);
    U.assertIdentity(U.rawIdentity(piece),pin(part.raw_record),"Canonical raw source piece");
    need(piece.length>0&&piece.length<=1048576&&offset+piece.length<=bytes.length,"Bounded contiguous source piece");
    bytes.set(piece,offset);offset+=piece.length;records.push(pin(wrapper.record));
  }
  need(offset===bytes.length,"Complete authored source byte range");
  const record=U.rawIdentity(bytes);U.assertIdentity(record,expected,"Complete source input");
  const text=U.utf8Decode(bytes),value=JSON.parse(text);
  need(value.schema==="p196-a0-consumer25-runtime408-outer-controls-source-input-v1","Exact assembled source input schema");
  return {schema:"p196-a0-consumer25-runtime408-outer-controls-source-assembly-v1",record,body:text,value,part_records:records,
    assembly_only:true,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0};
}
