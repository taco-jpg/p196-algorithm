function decodeCollectorFrames(body, H, expectedMembers, expectedBinaries) {
 const rawLines=body.split("\n"), lines=rawLines.map((line,index)=>{
  if(line==="" && index===rawLines.length-1)return "";
  const timestamped=index===0&&line.charCodeAt(0)===65279?line.slice(1):line;
  const match=/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z (.*)$/.exec(timestamped);
  if(!match)throw Error("Unexpected raw log line "+(index+1));
  return match[1];
 });
 const prefix="b-odd-gap-eleven-stage-isolated/",frames=[],binaries=[],declared=[],writers=[];
 for(let i=0;i<lines.length;i++){
  if(lines[i].startsWith("BEGIN_ORIGINAL_DIAGNOSTIC ")){
   const begin=i,header=JSON.parse(lines[i].slice("BEGIN_ORIGINAL_DIAGNOSTIC ".length)),payload=[];
   while(++i<lines.length&&!lines[i].startsWith("END_ORIGINAL_DIAGNOSTIC "))payload.push(lines[i]);
   if(i===lines.length||lines[i]!=="END_ORIGINAL_DIAGNOSTIC "+header.member)throw Error("Missing exact frame end");
   const possibilities=[payload.join("\n")+"\n",payload.join("\n")];
   const matches=possibilities.filter((text,j)=>possibilities.indexOf(text)===j&&H.bytes(text)===header.bytes&&H.sha256(text)===header.sha256);
   if(matches.length!==1)throw Error("Ambiguous or corrupt text frame "+header.member);
   if(!header.member.startsWith(prefix))throw Error("Wrong member prefix");
   frames.push({member:header.member.slice(prefix.length),record:header,body:matches[0],git_blob:H.git(matches[0]),begin_line:begin+1,end_line:i+1});
  } else if(lines[i].startsWith("ORIGINAL_BINARY_DECLARED ")){
   declared.push({line:i+1,record:JSON.parse(lines[i].slice("ORIGINAL_BINARY_DECLARED ".length))});
  } else if(lines[i].startsWith("ORIGINAL_BINARY_INPUT ")){
   binaries.push({line:i+1,record:JSON.parse(lines[i].slice("ORIGINAL_BINARY_INPUT ".length))});
  } else if(lines[i].startsWith("{")&&lines[i].includes('"status": "EXACT_FAILED_RUN_PARTIAL_ACTION_OUTPUTS_EXTRACTED"')){
   writers.push({line:i+1,body:lines[i],record:JSON.parse(lines[i])});
  }
 }
 if(JSON.stringify(frames.map(f=>f.member))!==JSON.stringify(expectedMembers))throw Error("Wrong exact text selection/order");
 if(JSON.stringify(binaries.map(f=>f.record.member.slice(prefix.length)))!==JSON.stringify(expectedBinaries)||declared.length!==binaries.length||writers.length!==1)throw Error("Wrong binary/writer selection");
 for(let i=0;i<binaries.length;i++){const a=declared[i],b=binaries[i];if(a.record.member!==b.record.member||a.record.bytes!==b.record.bytes||a.line>=b.line||!(b.record.bytes>0&&b.record.bytes<=16*1048576)||!/^([a-f0-9]{64})$/.test(b.record.sha256))throw Error("Incomplete binary metadata");}
 const records=[...frames.map(f=>f.record),...binaries.map(f=>f.record)],writer=writers[0];
 if(writer.record.members.length!==records.length||records.some((r,i)=>{const z=writer.record.members[i];return r.member!==z.member||r.bytes!==z.bytes||r.sha256!==z.sha256;}))throw Error("Writer member identity/order mismatch");
 return {frames,binaries,declared,writer,raw_line_count:rawLines.length};
}
