function verifyDiagnostic240(source,diagnostic,events,declarations,originalAudit,retainedMarkerSource,strip){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 check("strip exactly restores original240 source",strip(diagnostic,events)===source);
 check("41 unique sequential flushed marker records",events.length===41&&events.every((e,i)=>e.sequence===i));
 check("19 original declarations mapped",declarations.length===19);
 check("one marker immediately after exact import",events[0].phase==="AFTER_IMPORTS"&&events[0].original_utf16_offset===source.indexOf("\n")+1);
 check("marker file is a fixed isolated relative filename",events.every(e=>e.inserted_text.includes('IO.FS.withFile "P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl" IO.FS.Mode.append')));
 check("every marker flushes its file handle",events.every(e=>e.inserted_text.includes("\n  handle.flush\n")));
 check("all inserted eval commands accounted for",(diagnostic.match(/^#eval /gm)||[]).length===41&&(source.match(/^#eval /gm)||[]).length===0);
 check("all markers contain only exact record JSON",events.every(e=>{const line=e.inserted_text.split("\n").find(s=>s.startsWith("  handle.putStrLn "));return JSON.stringify(JSON.parse(JSON.parse(line.slice("  handle.putStrLn ".length))))===JSON.stringify(e.record);}));
 check("no original runtime or heartbeat option changed",diagnostic.includes("set_option maxHeartbeats 8000000")&&diagnostic.includes("set_option autoImplicit false")&&diagnostic.includes("set_option Elab.async false"));
 for(const d of declarations){
  const before=events.find(e=>e.sequence===d.before_sequence),after=events.find(e=>e.sequence===d.after_sequence);
  const start=diagnostic.indexOf(before.inserted_text)+before.inserted_text.length,end=diagnostic.indexOf(after.inserted_text);
  check("complete declaration bytes preserved "+d.name,diagnostic.slice(start,end)===source.slice(d.original_utf16_start,d.original_utf16_end));
 }
 const queryLines=s=>[...s.matchAll(/^(#check|#print axioms)\s+([^\n]+)$/gm)].map(m=>m[0]);
 check("all four original source queries unchanged",JSON.stringify(queryLines(source))===JSON.stringify(queryLines(diagnostic))&&queryLines(source).length===4);
 check("before and after original queries markers retained",events[39].phase==="BEFORE_ORIGINAL_QUERIES"&&events[40].phase==="AFTER_ORIGINAL_QUERIES");
 check("full original audit remains supplied with four commands",typeof originalAudit==="string"&&queryLines(originalAudit).length===4);
 const oldStart=retainedMarkerSource.indexOf("\n/- P196_231_PROGRESS_000 BEGIN -/");
 const oldEnd=retainedMarkerSource.indexOf("/- P196_231_PROGRESS_000 END -/")+("/- P196_231_PROGRESS_000 END -/").length+1;
 const normalized=retainedMarkerSource.slice(oldStart,oldEnd)
  .replaceAll("P196_231_PROGRESS_","P196_240_PROGRESS_")
  .replaceAll("P196_SMALL_FOUR_231_DECLARATION_PROGRESS.jsonl","P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl");
 check("first marker exact retained231 protocol modulo scope/file strings",normalized===events[0].inserted_text);
 return{rows,comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass)};
}
