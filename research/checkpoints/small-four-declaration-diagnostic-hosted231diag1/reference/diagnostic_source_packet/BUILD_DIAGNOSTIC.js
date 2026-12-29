function build231Diagnostic(source, declarations, queries) {
  const filename = "P196_SMALL_FOUR_231_DECLARATION_PROGRESS.jsonl";
  const events = [];
  events.push({position:source.indexOf("\n")+1,phase:"AFTER_IMPORTS",name:"OneEightLow111SmallSurvivorSuccessor"});
  for (const d of declarations) {
    events.push({position:d.start,phase:"BEFORE_DECLARATION",name:d.name});
    events.push({position:d.end,phase:"AFTER_DECLARATION",name:d.name});
  }
  events.push({position:queries.qStart,phase:"BEFORE_ORIGINAL_QUERIES",name:"six_original_commands"});
  events.push({position:queries.qEnd,phase:"AFTER_ORIGINAL_QUERIES",name:"six_original_commands"});
  events.sort((a,b)=>a.position-b.position);
  const insertions=events.map((event,index)=>{
    const record=JSON.stringify({sequence:index,phase:event.phase,declaration:event.name});
    const tag="P196_231_PROGRESS_"+String(index).padStart(3,"0");
    const text="\n/- "+tag+" BEGIN -/\n"+
      "#eval IO.FS.withFile "+JSON.stringify(filename)+" IO.FS.Mode.append fun handle => do\n"+
      "  handle.putStrLn "+JSON.stringify(record)+"\n"+
      "  handle.flush\n"+
      "/- "+tag+" END -/\n";
    return {...event,sequence:index,tag,record,text};
  });
  let result="",position=0;
  for(const ins of insertions){result+=source.slice(position,ins.position)+ins.text;position=ins.position;}
  result+=source.slice(position);
  return {source:result,insertions,marker_filename:filename};
}