function loadIndependentA0Genuine408BindingInput(manifestWrapper,parts,U) {
  const need=(p,m)=>{if(!p)throw Error("Independent A0 source assembly: "+m);};
  const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const read=(w,label)=>{need(w&&typeof w.body==="string"&&w.record,label+" whole wrapper");U.assertIdentity(id(w.body),w.record,label);return JSON.parse(w.body);};
  const manifest=read(manifestWrapper,"peer manifest");
  need(manifest.schema==="p196-independent-a0-genuine408-binding-input-manifest-v1","peer manifest schema");
  const sourceManifest=read(manifest.author_input_manifest,"author input manifest");
  U.assertIdentity(id(manifest.author_input_loader.body),manifest.author_input_loader.record,"retained source loader");
  need(sourceManifest.parts.length===5&&sourceManifest.complete_input_availability==="ASSEMBLY_ONLY_NOT_A_STANDALONE_GIT_BLOB","five saved source parts");
  need(Object.keys(parts).sort().join("\n")===[...sourceManifest.parts.map(x=>x.filename),"IndependentSupplement.json"].sort().join("\n"),"exact six input files");
  const bytes=new Uint8Array(sourceManifest.complete_input_record.bytes);let offset=0;
  for(let n=0;n<sourceManifest.parts.length;n++){
    const row=sourceManifest.parts[n],wrapper=parts[row.filename];
    U.assertIdentity(wrapper.record,row.record,"source part expected identity");
    const piece=read(wrapper,"source part "+n);
    need(piece.schema==="p196-a0-consumer25-genuine408-binding-source-part-v1"&&piece.number===n&&row.number===n&&piece.offset===offset&&row.offset===offset,"ordered source part "+n);
    U.assertIdentity(piece.whole_record,sourceManifest.complete_input_record,"source whole pin");
    U.assertIdentity(piece.raw_record,row.raw_record,"raw source piece pin");
    const raw=U.decodeCanonicalBase64(piece.base64);
    U.assertIdentity(U.rawIdentity(raw),piece.raw_record,"source raw bytes");
    need(raw.length>0&&raw.length<=sourceManifest.part_raw_limit_bytes&&offset+raw.length<=bytes.length,"bounded contiguous source part");
    bytes.set(raw,offset);offset+=raw.length;
  }
  need(offset===bytes.length,"complete authored source byte range");
  const record=U.rawIdentity(bytes);U.assertIdentity(record,sourceManifest.complete_input_record,"whole authored source");
  const authoredBody=U.utf8Decode(bytes);
  need(JSON.parse(authoredBody).schema==="p196-a0-consumer25-genuine408-binding-source-input-v1","authored source schema");
  U.assertIdentity(parts["IndependentSupplement.json"].record,manifest.supplement_record,"supplement pin");
  const supplement=read(parts["IndependentSupplement.json"],"independent supplement");
  need(supplement.schema==="p196-independent-a0-genuine408-binding-supplement-v1","supplement schema");
  const value={schema:"p196-independent-a0-genuine408-binding-source-input-v1",
    author_input:{record,body:authoredBody,availability:"ASSEMBLY_ONLY_FROM_FIVE_AUTHENTICATED_SOURCE_PARTS"},
    author_input_manifest:manifest.author_input_manifest,author_input_loader:manifest.author_input_loader,
    review_material:supplement};
  const body=JSON.stringify(value,null,2)+"\n",whole=id(body);
  U.assertIdentity(whole,manifest.complete_input_record,"complete independent source input");
  return {schema:"p196-independent-a0-genuine408-binding-source-assembly-v1",value,body,record:whole,
    assembly_only:true,parts:6,author_gates_invoked:0,actual_reader_invocations:0,framed_decoder_invocations:0,native_invocations:0};
}
