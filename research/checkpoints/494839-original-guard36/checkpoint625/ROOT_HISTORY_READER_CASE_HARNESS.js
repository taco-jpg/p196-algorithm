async function exerciseObserver36HistoricalReader(H,iv,basePlan,baseClosed,baseFailure){
 const marker=" const inputBefore=findings.length,iv=await json(P.current_inputs_verified.path);";
 const r=iv.regions.find(r=>r.label==="historical35 pre-entry record reader");
 if(!r||!r.after.endsWith(marker))throw Error("exact inserted reader boundary");
 const block=r.after.slice(0,-marker.length),AF=Object.getPrototypeOf(async function(){}).constructor;
 const run=new AF("P","m","authority","json","eq","ok","equal","findings","notes","done",block+'\nreturn done("HISTORY_READER_COMPLETE",true);');
 const definitions=[
  {id:"complete_saved_zero_entry_history",expected:true},
  {id:"missing_closed_record",expected:false,missing:true},
  {id:"raw_identity_corruption",expected:false,corrupt:true},
  {id:"synthetic_nonzero_source_entry",expected:false,edit:c=>{c.execution_facts.source_processes=1;}},
  {id:"synthetic_complete_source_partition",expected:false,edit:c=>{c.source_result_partition_complete=true;}},
  {id:"synthetic_wrong_unentered_source_identity",expected:false,edit:c=>{c.unentered_selected_sources[0].source=c.unentered_selected_sources[1].source;}}
 ];
 const results=[];
 for(const d of definitions){
  const P=JSON.parse(JSON.stringify(basePlan)),closed=JSON.parse(JSON.stringify(baseClosed)),failure=JSON.parse(JSON.stringify(baseFailure));
  if(d.edit)d.edit(closed);
  let closedRaw=JSON.stringify(closed,null,2)+"\n",failureRaw=JSON.stringify(failure,null,2)+"\n";
  if(d.edit)P.guard35_pre_entry_snapshot.closure=H.textPin(closedRaw);
  const members=new Map([[P.historical_guard35_pre_entry_failure.paths.closure,closedRaw],[P.historical_guard35_pre_entry_failure.paths.controller_failure,failureRaw]]);
  if(d.missing)members.delete(P.historical_guard35_pre_entry_failure.paths.closure);
  if(d.corrupt)members.set(P.historical_guard35_pre_entry_failure.paths.closure,closedRaw+" ");
  const checks=[],findings=[],notes=[],ok=(label,v)=>{checks.push({label,ok:!!v});if(!v)findings.push(label);},eq=(label,a,b)=>ok(label,H.equal(a,b));
  const json=async(path,pin)=>{const raw=members.get(path);if(raw===undefined){ok("required retained member "+path,false);return null;}const match=H.equal(H.textPin(raw),pin);ok("whole retained identity "+path,match);if(!match)return null;return JSON.parse(raw);};
  const done=(status,complete)=>({status,accepted:complete&&findings.length===0,checks:checks.length,findings,notes:notes.length});
  const out=await run(P,{guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot},{guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot},json,eq,ok,H.equal,findings,notes,done);
  results.push({id:d.id,expected:d.expected,...out,pass:out.accepted===d.expected});
 }
 return {schema:"P196_ROOT_OBSERVER36_INSERTED_HISTORY_READER_CASES_V1",status:results.every(r=>r.pass)?"ALL_SIX_CASES_PASS":"FINDINGS",cases:results.length,results,executed_block:r.after,block_scope:"Exact new isolated historical35 reader; synthetic repinned mutations test semantic rejection. Full actual36 observer uninvoked; no old reader case rerun.",actual36_invocations:0,native_invocations:0};
}