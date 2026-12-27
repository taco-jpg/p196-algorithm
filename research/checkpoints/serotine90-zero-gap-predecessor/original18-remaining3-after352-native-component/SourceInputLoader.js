function assembleRemainingThreeSourceInput(manifest,partTexts,U) {
  const pool=Object.create(null);
  if(!Array.isArray(partTexts)||partTexts.length!==manifest.parts.length)throw Error("Incomplete source input parts");
  for(let i=0;i<manifest.parts.length;i++){
    const row=manifest.parts[i],raw=partTexts[i],id=U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
    if(row.number!==i+1||id.computed_git_blob!==row.git_blob||id.bytes!==row.bytes||id.sha256!==row.sha256)throw Error("Source part identity "+(i+1));
    const value=JSON.parse(raw);
    if(value.schema!=="p196-original18-remaining3-complete-body-pool-part-v1"||value.number!==i+1||value.entries.length!==row.entries)throw Error("Source part schema");
    for(const entry of value.entries){
      if(!/^[0-9a-f]{40}$/.test(entry.key)||Object.prototype.hasOwnProperty.call(pool,entry.key))throw Error("Duplicate source body key");
      pool[entry.key]={encoding:entry.encoding,body:entry.body,record:entry.record};
    }
  }
  for(const file of manifest.files)if(!pool[file.body_ref])throw Error("Missing complete runtime body "+file.path);
  for(const pair of manifest.inverse.pairs)if(!pool[pair.before_ref]||!pool[pair.after_ref])throw Error("Missing complete inverse body "+pair.path);
  return {manifest,pool};
}
