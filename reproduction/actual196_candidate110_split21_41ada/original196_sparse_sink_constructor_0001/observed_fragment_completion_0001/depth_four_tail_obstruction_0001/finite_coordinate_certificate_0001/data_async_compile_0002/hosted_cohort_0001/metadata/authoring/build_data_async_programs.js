function buildDataAsyncPrograms(donor,describe){
 const replacements=[
 ["original196_finite_data_long_compile0001","original196_finite_data_async_compile0002","distinct scope and workspace"],
 ["finite_data_long_compile0001","finite_data_async_compile0002","distinct protocol schema"],
 ["ORIGINAL196_FINITE_DATA_LONG_COMPILE0001","ORIGINAL196_FINITE_DATA_ASYNC_COMPILE0002","distinct authority and reservation statuses"],
 ["data_long_compile_0001","data_async_compile_0002","distinct immutable package"],
 ["original196_finite_data_external_restore_0001","original196_finite_data_async_external_restore_0002","distinct restoration ownership"],
 ["p196-original196-finite-data-long-compile0001","p196-original196-finite-data-async-compile0002","distinct snapshot and publication protocol"],
 ["readOriginal196FiniteDataLongCompile0001ResultManifest","readOriginal196FiniteDataAsyncCompile0002ResultManifest","distinct reserved reader entry"],
 ["queries/data_long_compile_01/","queries/data_async_compile_02/","distinct audit template path"]
 ];
 const texts={},rows=[],rowMap=new Map();
 const apply=(path,before,after,reason,required=false)=>{
  let raw=texts[path],count=raw.split(before).length-1;
  if(required&&!count)throw Error("Missing literal "+path+" "+reason);
  if(!count||before===after)return;
  const prev=describe(raw);raw=raw.split(before).join(after);
  const reverseCount=raw.split(after).length-1;
  if(reverseCount!==count)throw Error("Ambiguous inverse "+path+" "+reason);
  texts[path]=raw;rowMap.get(path).edits.push({kind:"exact_literal",before,after,occurrences:count,reason,before_whole:prev,after_whole:describe(raw)});
 };
 for(const [path,raw]of Object.entries(donor.programs)){
  texts[path]=raw;const row={path,before:describe(raw),edits:[]};rows.push(row);rowMap.set(path,row);
  for(const[a,b,why]of replacements)apply(path,a,b,why);
 }
 apply("programs/cohort_preflight.py",'== ["generated"]','== ["generated_data_async_repair"]',"exact current repaired-source group",true);
 const order=["programs/cohort_common.py","programs/process_once.py","programs/cohort_preflight.py","programs/snapshot_export.py","programs/materialize_external_inputs.py","programs/run_cohort.py","programs/run_hosted.py","programs/prepare_snapshot.py","programs/publish_results.py","owned_result_reader/read_result_manifest.js","owned_result_reader/verify_raw_file.mjs"];
 const pins={};
 for(const path of order){
  for(const[dependency,p]of Object.entries(pins)){
   const old=describe(donor.programs[dependency]);
   if(old.sha256!==p.sha256)apply(path,old.sha256,p.sha256,"propagate current "+dependency+" SHA256");
   if(old.git_blob!==p.git_blob)apply(path,old.git_blob,p.git_blob,"propagate current "+dependency+" Git identity");
  }
  if(path==="programs/publish_results.py"){
   const before='"path": "programs/snapshot_export.py", "bytes": 32689';
   apply(path,before,'"path": "programs/snapshot_export.py", "bytes": '+pins["programs/snapshot_export.py"].bytes,"DATA-S03 strict current snapshot bridge byte count",true);
  }
  pins[path]=describe(texts[path]);
 }
 for(const row of rows){
  row.after=describe(texts[row.path]);row.changed=row.before.git_blob!==row.after.git_blob;
  let inverse=texts[row.path];for(const e of [...row.edits].reverse())inverse=inverse.split(e.after).join(e.before);
  if(inverse!==donor.programs[row.path])throw Error("Full inverse "+row.path);
  row.forward_exact=true;row.inverse_exact=true;
 }
 const wfpath="workflow.source.yml";texts[wfpath]=donor.workflow;
 const wfrow={path:wfpath,before:describe(donor.workflow),edits:[]};rowMap.set(wfpath,wfrow);
 for(const[a,b,why]of replacements)apply(wfpath,a,b,why);
 apply(wfpath,"Original196 single data module extended compiler and immutable custody","Original196 single data module synchronous elaboration repair and immutable custody","current workflow title",true);
 for(const path of ["programs/run_hosted.py","programs/prepare_snapshot.py","programs/publish_results.py"])apply(wfpath,describe(donor.programs[path]).sha256,pins[path].sha256,"strict current workflow guard "+path,true);
 wfrow.after=describe(texts[wfpath]);let inverse=texts[wfpath];for(const e of [...wfrow.edits].reverse())inverse=inverse.split(e.after).join(e.before);
 if(inverse!==donor.workflow)throw Error("Workflow inverse");
 wfrow.forward_exact=wfrow.inverse_exact=true;
 if(!texts[wfpath].includes("branches:\n      - research/41ada-original196-finite-data-long-compile0001"))throw Error("Existing branch changed");
 if((texts[wfpath].match(/__ROOT_FREEZE_DISPATCH_SHA256__/g)||[]).length!==2)throw Error("Dispatch placeholders");
 const bridge=pins["programs/snapshot_export.py"],pub=texts["programs/publish_results.py"];
 for(const v of [String(bridge.bytes),bridge.sha256,bridge.git_blob])if(!pub.includes(v))throw Error("Current strict bridge pin missing");
 return {programs:Object.fromEntries(Object.keys(donor.programs).map(p=>[p,texts[p]])),program_pins:pins,program_derivation:{schema:"p196.original196_finite_data_async_compile0002.exact_program_derivation.v1",donor_commit:"c07f47d5efc0979deccf97337af4896e50a7956f",rows,edits:rows.reduce((n,r)=>n+r.edits.length,0),substitutions:rows.reduce((n,r)=>n+r.edits.reduce((a,e)=>a+e.occurrences,0),0),program_invocations:0,old_scopes_reentered:0,source_parser_calls:0},workflow:texts[wfpath],workflow_derivation:wfrow,scope_replacements:replacements.map(([a,b])=>[a,b])};
}
