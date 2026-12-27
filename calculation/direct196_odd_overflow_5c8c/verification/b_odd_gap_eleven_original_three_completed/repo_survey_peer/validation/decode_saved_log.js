function independentlyDecodeSavedText(raw, selection, H) {
 const original=raw.split("\n"),lines=original.map(s=>s.replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,""));
 const frames=[],sizes=[],binary=[],receipts=[];let index=0;
 while(index<lines.length){
  const line=lines[index];
  if(line.startsWith("BEGIN_ORIGINAL_DIAGNOSTIC ")){
   const header=JSON.parse(line.slice("BEGIN_ORIGINAL_DIAGNOSTIC ".length)),member=selection.prefix+selection.texts[frames.length],start=index;
   if(header.member!==member||!Number.isSafeInteger(header.bytes)||header.bytes<0||header.bytes>1048576)throw Error("Unexpected ordered frame");
   const chunk=[];index++;
   while(index<lines.length&&lines[index]!=="END_ORIGINAL_DIAGNOSTIC "+member){if(lines[index].startsWith("BEGIN_ORIGINAL_DIAGNOSTIC "))throw Error("Nested frame");chunk.push(lines[index++]);}
   if(index===lines.length)throw Error("Unterminated frame");
   const payload=chunk.join("\n"),candidates=[payload+"\n",payload],matches=candidates.filter(t=>H.bytes(t)===header.bytes&&H.sha256(t)===header.sha256);
   if(matches.length!==1)throw Error("No unique exact framed text");
   frames.push({path:member.slice(selection.prefix.length),member,bytes:header.bytes,sha256:header.sha256,git_blob:H.git(matches[0]),body:matches[0],begin_line:start+1,end_line:index+1,framing_newline_added:matches[0]===payload});
  }else if(line.startsWith("ORIGINAL_BINARY_DECLARED_SIZE ")){sizes.push({...JSON.parse(line.slice("ORIGINAL_BINARY_DECLARED_SIZE ".length)),line:index+1});}
  else if(line.startsWith("ORIGINAL_BINARY_INPUT ")){binary.push({...JSON.parse(line.slice("ORIGINAL_BINARY_INPUT ".length)),line:index+1});}
  else if(line.startsWith("{")&&line.includes('"EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED"')){
   const q=JSON.parse(line);if(q.status==="EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED")receipts.push({fields:q,line:index+1,original_line:original[index]});
  }
  index++;
 }
 if(frames.length!==selection.texts.length||sizes.length!==selection.binaries.length||binary.length!==selection.binaries.length||receipts.length!==1)throw Error("Incomplete or duplicate saved records");
 return{frames,sizes,binary,receipt:receipts[0],total_lines:lines.length};
}
