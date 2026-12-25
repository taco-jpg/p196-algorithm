function parseOriginalMetadataLog(raw, sha256, utf8) {
  const names=["report.json","member_inventory.json","prior_history_pins.json","current_metadata_pins.json"];
  let timestampPrefixRemovals=0, chunkPrefixBOMsRemoved=0;
  const lines=raw.split("\n").map(line=>{
    if(/^\uFEFF\d{4}-\d{2}-\d{2}T/.test(line)){chunkPrefixBOMsRemoved++;line=line.slice(1);}
    return line.replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,()=>{timestampPrefixRemovals++;return "";});
  });
  const records={};
  for(const name of names){
    const hashes=lines.filter(x=>x.startsWith("RECEIPT_SHA256 ")&&x.endsWith(" "+name));
    const lengths=lines.filter(x=>x.startsWith("RECEIPT_UTF8_BYTES ")&&x.endsWith(" "+name));
    const begins=lines.map((x,i)=>x==="BEGIN_FULL_RECEIPT "+name?i:-1).filter(i=>i>=0);
    const ends=lines.map((x,i)=>x==="END_FULL_RECEIPT "+name?i:-1).filter(i=>i>=0);
    if(hashes.length!==1||lengths.length!==1||begins.length!==1||ends.length!==1||ends[0]<=begins[0])throw Error("Missing or duplicate original framing: "+name);
    const expectedSHA=hashes[0].split(" ")[1],expectedBytes=Number(lengths[0].split(" ")[1]);
    const text=lines.slice(begins[0]+1,ends[0]).join("\n")+"\n";
    if(sha256(text)!==expectedSHA||utf8(text).length!==expectedBytes)throw Error("Original framed byte/hash mismatch: "+name);
    records[name]={raw:text,data:JSON.parse(text),sha256:expectedSHA,bytes:expectedBytes};
  }
  const report=records["report.json"].data;
  for(const name of names.slice(1)){
    const pin=report.output_pins[name];
    if(pin.sha256!==records[name].sha256||pin.bytes!==records[name].bytes)throw Error("Report output pin differs: "+name);
  }
  return {records,transport_cleaning:{timestamp_prefix_removals:timestampPrefixRemovals,chunk_prefix_boms_removed:chunkPrefixBOMsRemoved,receipt_body_bom_normalizations:0}};
}
