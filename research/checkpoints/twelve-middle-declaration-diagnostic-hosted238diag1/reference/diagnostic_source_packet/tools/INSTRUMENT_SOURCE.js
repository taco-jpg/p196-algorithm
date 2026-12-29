function instrument238Declarations(source,H){
 const markerFile="P196_TWELVE_MIDDLE_238_DECLARATION_PROGRESS.jsonl",tag="P196_238_PROGRESS";
 const starts=[...source.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)/gm)];
 if(starts.length!==19)throw Error("expected19 declarations");
 const edits=[],records=[],declarations=[];
 function mark(offset,phase,declaration){
  const sequence=records.length,record=JSON.stringify({sequence,phase,declaration}),id=String(sequence).padStart(3,"0");
  const text="\n/- "+tag+"_"+id+" BEGIN -/\n#eval IO.FS.withFile "+JSON.stringify(markerFile)+" IO.FS.Mode.append fun handle => do\n  handle.putStrLn "+JSON.stringify(record)+"\n  handle.flush\n/- "+tag+"_"+id+" END -/\n";
  records.push(record);edits.push({sequence,original_offset:offset,phase,declaration,text});
 }
 const imports=[...source.matchAll(/^import .+$/gm)];if(imports.length!==1||imports[0][0]!=="import OneEightLow111SmallSurvivorSuccessor")throw Error("sole import");
 mark(imports[0].index+imports[0][0].length+1,"AFTER_IMPORTS","OneEightLow111SmallSurvivorSuccessor");
 for(const m of starts){
  const next=source.slice(m.index+m[0].length).search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
  if(next<0)throw Error("declaration end "+m[3]);
  const end=m.index+m[0].length+next,block=source.slice(m.index,end).trimEnd(),actualEnd=m.index+block.length;
  mark(m.index,"BEFORE_DECLARATION",m[3]);mark(actualEnd,"AFTER_DECLARATION",m[3]);
  declarations.push({name:m[3],kind:m[2],private:!!m[1],start:m.index,end:actualEnd,whole_original_block:H.fingerprint(block)});
 }
 const queries=[...source.matchAll(/^#(?:check|print axioms) .+$/gm)];
 if(queries.length!==4)throw Error("four original queries");
 mark(queries[0].index,"BEFORE_ORIGINAL_QUERIES","four_original_commands");
 mark(queries.at(-1).index+queries.at(-1)[0].length,"AFTER_ORIGINAL_QUERIES","four_original_commands");
 let marked=source;for(const e of [...edits].sort((a,b)=>b.original_offset-a.original_offset||b.sequence-a.sequence))marked=marked.slice(0,e.original_offset)+e.text+marked.slice(e.original_offset);
 let stripped=marked;for(const e of [...edits].reverse()){if(stripped.split(e.text).length!==2)throw Error("exact unique marker "+e.sequence);stripped=stripped.replace(e.text,"");}
 if(stripped!==source)throw Error("whole stripping inverse");
 const recordsBytes=H.fingerprint(records.join("\n")+"\n").bytes;if(recordsBytes>8192)throw Error("marker capture bound");
 return{marked,records,recipe:{schema:"p196-source238-declaration-marker-insertion-recipe-v1",original:H.fingerprint(source),marked:H.fingerprint(marked),marker_file:markerFile,tag,marker_count:records.length,declaration_count:declarations.length,original_query_count:queries.length,expected_complete_marker_bytes:recordsBytes,maximum_capture_bytes:8192,declarations,edits,complete_stripping_inverse:true,proof_or_statement_bytes_changed:0,original_queries_changed:0,qualification:"Only flushed IO marker commands are inserted. Offsets are JavaScript UTF16 offsets into the exact original text; the complete marker strings define a byte-exact inverse. No declaration hotspot or native result is inferred."}};
}

