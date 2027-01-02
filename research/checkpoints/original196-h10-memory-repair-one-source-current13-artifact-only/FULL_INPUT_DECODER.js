async function(route,readShard,H,onDocument){
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),documents=[],chunks=[];let docIndex=0,chunkIndex=0,charOffset=0,parts=[];
 for(let i=0;i<route.shards.length;i++){
  const pin=route.shards[i].identity,text=await readShard(pin);
  if(!same(H.id(text),pin))throw Error("shard identity "+i);
  const shard=JSON.parse(text);
  if(shard.shard_index!==i||shard.shard_count!==route.shards.length||!same(shard.controller,route.controller)||!same(shard.AUTHOR,route.AUTHOR))throw Error("shard header "+i);
  for(const x of shard.chunks){
   const d=route.documents[docIndex];
   if(!d||x.document_index!==docIndex||x.chunk_index!==chunkIndex||x.chunk_count!==d.chunk_count||x.char_start!==charOffset||x.char_end!==charOffset+x.text.length||x.full_char_length!==d.char_length||!same(x.input_identity,d.identity)||!same(x.input_roles,d.roles)||!same(H.id(x.text),x.chunk_identity))throw Error("ordered full-input chunk "+docIndex+"/"+chunkIndex);
   parts.push(x.text);charOffset=x.char_end;chunkIndex++;chunks.push({document_index:docIndex,chunk_index:x.chunk_index,identity:x.chunk_identity});
   if(chunkIndex===d.chunk_count){
    const full=parts.join("");if(full.length!==d.char_length||!same(H.id(full),d.identity))throw Error("reconstructed full input "+docIndex);
    if(onDocument)await onDocument(d,full);
    documents.push({document_index:docIndex,roles:d.roles,identity:d.identity,exact:true});docIndex++;chunkIndex=0;charOffset=0;parts=[];
   }
  }
 }
 if(docIndex!==route.documents.length||chunkIndex!==0||parts.length)throw Error("incomplete route");
 if(documents.reduce((s,x)=>s+x.identity.bytes,0)!==route.complete_input_bytes)throw Error("total byte count");
 return {schema:"B537_H10_ONE_CURRENT13_FULL_INPUT_RECONSTRUCTION_V1",status:"PASS",documents:documents.length,chunks:chunks.length,shards:route.shards.length,complete_input_bytes:route.complete_input_bytes,document_checks:documents,chunk_checks:chunks};
}
