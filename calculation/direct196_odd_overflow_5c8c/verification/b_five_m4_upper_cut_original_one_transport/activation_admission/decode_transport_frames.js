function parseOriginalTransportLog(raw, H) {
  const lines=raw.split("\n"), offsets=[]; let at=0;
  for(const line of lines){offsets.push(at);at+=line.length+1;}
  const clean=lines.map(line=>line.replace(/^\d{4}-\d{2}-\d{2}T[0-9:.]+Z /,""));
  const frames=[], declared=[], binaries=[], receipts=[], issues=[];
  for(let i=0;i<lines.length;i++){
    const line=clean[i], prefix="BEGIN_ORIGINAL_DIAGNOSTIC ";
    if(line.startsWith(prefix)){
      let record;
      try{record=JSON.parse(line.slice(prefix.length));}
      catch(error){issues.push({line:i+1,kind:"invalid_begin_record",error:String(error)});continue;}
      const end="END_ORIGINAL_DIAGNOSTIC "+record.member;
      let e=i+1;while(e<lines.length&&clean[e]!==end)e++;
      if(e===lines.length){issues.push({line:i+1,kind:"incomplete_frame",record});break;}
      const payload=clean.slice(i+1,e).join("\n");
      const candidates=[payload,payload+"\n"].filter(s=>H.bytes(s)===record.bytes&&H.sha256(s)===record.sha256);
      const block=raw.slice(offsets[i],Math.min(raw.length,offsets[e]+lines[e].length+1));
      if(candidates.length!==1){issues.push({line:i+1,end_line:e+1,kind:"frame_hash_mismatch",record,raw_frame_sha256:H.sha256(block)});}
      else frames.push({record,body:candidates[0],begin_line:i+1,end_line:e+1,raw_frame:block,body_git_blob:H.git(candidates[0])});
      i=e;continue;
    }
    for(const [tag,collection] of [["ORIGINAL_BINARY_DECLARED_SIZE ",declared],["ORIGINAL_BINARY_INPUT ",binaries]]){
      if(line.startsWith(tag)){
        try{collection.push({line:i+1,record:JSON.parse(line.slice(tag.length)),raw_line:lines[i]});}
        catch(error){issues.push({line:i+1,kind:"invalid_binary_metadata",tag,error:String(error)});}
      }
    }
    if(line.startsWith("{")&&line.includes('"status": "EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED"')){
      try{const value=JSON.parse(line);if(value.status==="EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED")receipts.push({line:i+1,record:value,raw_line:lines[i]});}
      catch(error){issues.push({line:i+1,kind:"invalid_final_receipt",error:String(error)});}
    }
  }
  return {frames,declared,binaries,receipts,issues};
}
