async function checkMeasuredPreflightSuccessorDelta(input, readRaw, H) {
  const checks=[], raw={}, docs={};
  const check=(label,pass,detail)=>{checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const samePin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const eq=(a,b)=>H.canonical(a)===H.canonical(b);
  for(const [key,pin] of Object.entries(input.references)){
    raw[key]=await readRaw(pin);
    check("Complete UTF8 identity: "+key,samePin(H.textPin(raw[key]),pin));
    if(input.json_documents.includes(key))docs[key]=JSON.parse(raw[key]);
  }
  const v=docs.inverse,before=raw.before,after=raw.after;
  check("Complete original validator is inverse whole_before",v.whole_before===before);
  check("Complete corrected validator is inverse whole_after",v.whole_after===after);
  check("Inverse original pin",samePin(v.before_pin,input.references.before));
  check("Inverse corrected pin",samePin(v.after_pin,input.references.after));
  check("Exactly two complete changed regions",v.regions.length===2);
  let f=before;
  for(let j=0;j<v.regions.length;j++){
    const r=v.regions[j];
    check("Forward region "+j+" exact offset and before",f.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);
    f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);
  }
  check("Complete sequential forward reconstruction",f===after);
  let back=after;
  for(let j=v.regions.length-1;j>=0;j--){
    const r=v.regions[j];
    check("Reverse region "+j+" exact offset and after",back.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);
    back=back.slice(0,r.start_utf16)+r.before+back.slice(r.start_utf16+r.after.length);
  }
  check("Complete sequential inverse reconstruction",back===before);
  const parseMap=s=>{
    const m=s.match(/    uninvoked_source_successors=(\{[\s\S]*?\})\n    for row,old in zip/);
    if(!m)throw Error("Exact successor map delimiter absent");
    return JSON.parse(m[1]);
  };
  const oldMap=parseMap(before),newMap=parseMap(after),added=input.exact_added_successors;
  check("Historical map has four entries",Object.keys(oldMap).length===4);
  check("Corrected map has seven entries",Object.keys(newMap).length===7);
  check("Only three prescribed entries appended",eq(newMap,{...oldMap,...added}));
  for(const [old,current] of Object.entries(oldMap))check("Existing mapping retained: "+old,newMap[old]===current);
  for(const [old,current] of Object.entries(added))check("Prescribed new mapping: "+old,newMap[old]===current&&!Object.hasOwn(oldMap,old));
  check("Explanation only four to seven",v.regions[1].after===v.regions[1].before.replace("the four exact","the seven exact"));
  check("Inverse binding to saved original failure",samePin(v.measured_original35_failure,input.references.failure));
  check("Inverse binding to actually executed frozen controller",samePin(v.original35_frozen_controller,input.references.frozen_controller));
  check("Original frozen controller embeds exact old validator once",raw.frozen_controller.split(before).length===2);
  const loop=s=>s.slice(s.indexOf("    for row,old in zip(consumed[\"guard34_uninvoked\"]"),s.indexOf("    targets=m[\"build_order\"];ids=",s.indexOf("    for row,old in zip(consumed[\"guard34_uninvoked\"]")));
  check("Whole historical row guard literal except diagnostic",loop(after).replace("the seven exact","the four exact")===loop(before));
  check("All validator code outside two prescribed regions is literal",back===before&&v.regions[0].before.startsWith("    uninvoked_source_successors={")&&v.regions[0].after.startsWith("    uninvoked_source_successors={"));
  const ctx=docs.context,batch=docs.batch,inventory=docs.inventory,manifest=docs.manifest,targets=manifest.build_order;
  const members=Object.fromEntries(inventory.files.map(x=>[x.path,x.pin]));
  const receiptByGit=Object.fromEntries(ctx.guard34_uninvoked.map(r=>[r.evidence.uninvoked.git_blob,docs["uninvoked_"+r.index]]));
  check("Fourteen context uninvoked rows",ctx.guard34_uninvoked.length===14);
  check("Fourteen original batch uninvoked rows",batch.uninvoked.length===14);
  check("Current nineteen source rows",targets.length===19);
  check("Current unique modules and sources",new Set(targets.map(t=>t.module)).size===19&&new Set(targets.map(t=>t.source.git_blob)).size===19);
  check("Current source byte count",targets.reduce((s,t)=>s+t.source.bytes,0)===232310);
  check("Current driver byte count",targets.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)===99038);
  check("Current complete public type count",targets.reduce((s,t)=>s+t.public_type_count,0)===75);
  check("Current ordered audit count",targets.reduce((s,t)=>s+t.audits.length,0)===61);
  check("Unchanged consumed set has 960 unique IDs",ctx.excluded_source_ids.length===960&&new Set(ctx.excluded_source_ids).size===960);
  check("All nineteen current sources remain outside consumed set",targets.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
  const predicate=(row,old,map,currentTargets,excluded,memberTable=members)=>{
    const folder="source_"+row.index;
    return samePin(memberTable[folder+"/UNINVOKED.json"],row.evidence.uninvoked)
      &&eq(receiptByGit[row.evidence.uninvoked.git_blob],old)
      &&old.status==="EXPLICIT_UNINVOKED"&&row.status==="EXPLICIT_UNINVOKED"
      &&old.compiler_invocations===0&&Array.isArray(old.blocked_imports)&&old.blocked_imports.length>0
      &&!Object.hasOwn(memberTable,folder+"/SOURCE_CONSUMED.json")
      &&!Object.hasOwn(memberTable,folder+"/PROCESS_STARTED.json")
      &&currentTargets.some(t=>t.module===row.module&&t.source.git_blob===(map[row.source.git_blob]||row.source.git_blob))
      &&!excluded.includes(row.source.git_blob);
  };
  const rows=[];
  for(let j=0;j<14;j++){
    const row=ctx.guard34_uninvoked[j],old=batch.uninvoked[j],folder="source_"+row.index,receipt=docs["uninvoked_"+row.index];
    check("Original row "+row.index+" matching index/module/source",old.index===row.index&&old.module===row.module&&samePin(old.source,row.source));
    check("Original row "+row.index+" exact saved receipt",eq(receipt,old));
    check("Original row "+row.index+" inventory pin",samePin(members[folder+"/UNINVOKED.json"],row.evidence.uninvoked));
    check("Original row "+row.index+" zero compiler entries",old.compiler_invocations===0&&old.status==="EXPLICIT_UNINVOKED"&&row.status==="EXPLICIT_UNINVOKED");
    check("Original row "+row.index+" genuine blocked imports",Array.isArray(old.blocked_imports)&&old.blocked_imports.length>0);
    check("Original row "+row.index+" no consumed/process markers",!Object.hasOwn(members,folder+"/SOURCE_CONSUMED.json")&&!Object.hasOwn(members,folder+"/PROCESS_STARTED.json"));
    check("Original row "+row.index+" not consumed",!ctx.excluded_source_ids.includes(row.source.git_blob));
    check("Original row "+row.index+" exact current module/source",targets.some(t=>t.module===row.module&&t.source.git_blob===(newMap[row.source.git_blob]||row.source.git_blob)));
    const passes=predicate(row,old,newMap,targets,ctx.excluded_source_ids);
    check("Original row "+row.index+" complete literal guard predicate",passes);
    rows.push({index:row.index,module:row.module,prior_source:row.source.git_blob,current_source:newMap[row.source.git_blob]||row.source.git_blob,changed:Object.hasOwn(newMap,row.source.git_blob),corrected_predicate:passes,historical_predicate:predicate(row,old,oldMap,targets,ctx.excluded_source_ids)});
  }
  check("Seven reviewed successors and seven unchanged original owners",rows.filter(x=>x.changed).length===7&&rows.filter(x=>!x.changed).length===7);
  check("Measured old failures are exactly original indices six seven eight",eq(rows.filter(x=>!x.historical_predicate).map(x=>x.index),[6,7,8]));
  const failure=docs.failure,zero=docs.zero_entry_closure;
  check("Failure has exact historical diagnostic",failure.message===v.regions[1].before);
  check("Failure has no confirmed process starts",eq(failure.confirmed_process_starts,[]));
  check("Failure has no consumed markers",eq(failure.consumed_markers,[]));
  check("Failure prohibits automatic retry and historical writes",failure.automatic_retry_allowed===false&&failure.historical_registry_or_ledger_writes===0);
  check("Failure traceback is validate_inputs",failure.traceback.includes("in validate_inputs")&&failure.traceback.includes("m=validate_inputs(a)"));
  check("Root zero-entry closure exact status",zero.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&eq(zero.findings,[]));
  check("Root closure exact failure/controller/manifest/selection pins",samePin(zero.controller_failure,input.references.failure)&&samePin(zero.controller,input.references.frozen_controller)&&samePin(zero.manifest,input.references.manifest)&&samePin(zero.selection,input.references.selection));
  check("Root closure preserves actual58 pool and current960",samePin(zero.unchanged_qualified_pool,input.references.providers)&&samePin(zero.unchanged_consumption_context,input.references.context));
  check("Root closure declares no source/type result partition",zero.source_result_partition_complete===false);
  check("Root closure states no source provider type or observer execution",["source_processes","provider_processes","imported_type_processes","new_object_admissions","new_full_type_admissions","actual_result_observer_invocations"].every(k=>zero.execution_facts[k]===0)&&eq(zero.execution_facts.consumed_source_ids,[])&&zero.execution_facts.failed_in_validate_inputs_before_restoration===true&&zero.execution_facts.official_sdk_install_started===false);
  check("Root custody declares original log acquired once without reacquisition",zero.original_log_acquisitions===1&&zero.original_endpoint_reacquisitions===0&&zero.artifact_archive_downloaded===false);
  const synthetic=[];
  const runCase=(name,map,currentTargets,excluded,expectedFailed)=>{
    const failed=ctx.guard34_uninvoked.filter((row,j)=>!predicate(row,batch.uninvoked[j],map,currentTargets,excluded)).map(r=>r.index);
    synthetic.push({name,kind:"PURE_JAVASCRIPT_LITERAL_PREDICATE_MIRROR_NO_NATIVE_EXECUTION",observed_failed_original_indices:failed,expected_failed_original_indices:expectedFailed,pass:eq(failed,expectedFailed)});
  };
  runCase("Actual saved rows with corrected seven-entry map",newMap,targets,ctx.excluded_source_ids,[]);
  runCase("Historical four-entry map reproduces all three mismatches",oldMap,targets,ctx.excluded_source_ids,[6,7,8]);
  for(const [old] of Object.entries(added)){
    const map={...newMap};delete map[old];
    runCase("Missing prescribed successor "+old,map,targets,ctx.excluded_source_ids,[ctx.guard34_uninvoked.find(r=>r.source.git_blob===old).index]);
  }
  const row6=ctx.guard34_uninvoked.find(r=>r.index===6),wrongMap={...newMap,[row6.source.git_blob]:targets[0].source.git_blob};
  runCase("Wrong mapped source cannot borrow another selected subject",wrongMap,targets,ctx.excluded_source_ids,[6]);
  const wrongModule=targets.map(t=>t.module===row6.module?{...t,module:targets[0].module}:t);
  runCase("Correct mapped source with wrong module is rejected",newMap,wrongModule,ctx.excluded_source_ids,[6]);
  runCase("Prior uninvoked source added to consumed set is rejected",newMap,targets,[...ctx.excluded_source_ids,row6.source.git_blob],[6]);
  check("Eight focused predicate mirror cases pass",synthetic.length===8&&synthetic.every(x=>x.pass));
  return {schema:"P196_GUARD36_MEASURED_PREFLIGHT_DELTA_INDEPENDENT_CHECKS_V1",status:checks.every(x=>x.pass)?"CLOSED_EXACT_TWO_REGION_CORRECTION_NATIVE_UNENTERED":"OPEN_FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,original34_rows:rows,focused_synthetic_cases:synthetic,execution:{controller:0,python:0,lean:0,provider:0,source:0,driver:0,original_endpoint:0,ref:0,activation:0},scope:"Saved validator correction and current original34/35 custody joins only. Final Guard36 assembly, freeze and native entry remain separate."};
}
