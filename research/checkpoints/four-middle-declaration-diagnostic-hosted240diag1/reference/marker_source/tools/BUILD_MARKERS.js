function buildDiagnostic240(source){
 if(source.includes("P196_240_PROGRESS_")||source.includes("P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl"))throw Error("diagnostic marker collision");
 const imports=[...source.matchAll(/^import ([^\n]+)\n/gm)];
 if(imports.length!==1||imports[0][1]!=="OneEightLow111SmallSurvivorSuccessor")throw Error("unexpected exact240 import");
 const declarations=[...source.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|lemma|abbrev)\s+([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],start:m.index}));
 const queries=[...source.matchAll(/^(#check|#print axioms)\s+([^\n]+)\n/gm)];
 if(declarations.length!==19||queries.length!==4)throw Error("unexpected exact240 declaration/query count");
 const events=[];
 function insert(offset,phase,declaration){
  const sequence=events.length,id=String(sequence).padStart(3,"0");
  const record={sequence,phase,declaration};
  const block="\n/- P196_240_PROGRESS_"+id+" BEGIN -/\n"+
   '#eval IO.FS.withFile "P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl" IO.FS.Mode.append fun handle => do\n'+
   "  handle.putStrLn "+JSON.stringify(JSON.stringify(record))+"\n"+
   "  handle.flush\n"+
   "/- P196_240_PROGRESS_"+id+" END -/\n";
  events.push({sequence,original_utf16_offset:offset,original_line:source.slice(0,offset).split("\n").length,phase,declaration,record,inserted_text:block});
 }
 insert(imports[0].index+imports[0][0].length,"AFTER_IMPORTS",imports[0][1]);
 for(let i=0;i<declarations.length;i++){
  insert(declarations[i].start,"BEFORE_DECLARATION",declarations[i].name);
  insert(i+1<declarations.length?declarations[i+1].start:queries[0].index,"AFTER_DECLARATION",declarations[i].name);
 }
 insert(queries[0].index,"BEFORE_ORIGINAL_QUERIES","four_original_commands");
 const last=queries[queries.length-1];
 insert(last.index+last[0].length,"AFTER_ORIGINAL_QUERIES","four_original_commands");
 const ordered=[...events].sort((a,b)=>a.original_utf16_offset-b.original_utf16_offset||a.sequence-b.sequence);
 let cursor=0,instrumented="";
 for(const e of ordered){instrumented+=source.slice(cursor,e.original_utf16_offset)+e.inserted_text;cursor=e.original_utf16_offset;}
 instrumented+=source.slice(cursor);
 return{instrumented,events:ordered,declarations,original_queries:queries.map(m=>({command:m[1],name:m[2],offset:m.index}))};
}
function stripDiagnostic240(instrumented,events){
 let raw=instrumented;
 for(const e of events){
  const at=raw.indexOf(e.inserted_text);
  if(at<0||raw.indexOf(e.inserted_text,at+e.inserted_text.length)>=0)throw Error("marker occurrence "+e.sequence);
  raw=raw.slice(0,at)+raw.slice(at+e.inserted_text.length);
 }
 return raw;
}

