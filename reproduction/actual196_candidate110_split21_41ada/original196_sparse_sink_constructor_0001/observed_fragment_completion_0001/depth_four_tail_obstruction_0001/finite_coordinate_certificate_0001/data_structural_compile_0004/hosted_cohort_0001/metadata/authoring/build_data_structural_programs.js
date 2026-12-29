function buildDataStructuralPrograms(donor,describe){
 const replacements=[
 ["original196_finite_data_resource_options_compile0003","original196_finite_data_structural_compile0004","distinct scope and workspace"],
 ["finite_data_resource_options_compile0003","finite_data_structural_compile0004","distinct protocol schema"],
 ["ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003","ORIGINAL196_FINITE_DATA_STRUCTURAL_COMPILE0004","distinct authority and reservation statuses"],
 ["data_resource_options_compile_0003","data_structural_compile_0004","distinct immutable package"],
 ["original196_finite_data_resource_options_external_restore_0003","original196_finite_data_structural_external_restore_0004","distinct restoration ownership"],
 ["p196-original196-finite-data-resource-options-compile0003","p196-original196-finite-data-structural-compile0004","distinct snapshot and publication protocol"],
 ["readOriginal196FiniteDataResourceOptionsCompile0003ResultManifest","readOriginal196FiniteDataStructuralCompile0004ResultManifest","distinct reserved reader entry"],
 ["queries/data_resource_options_compile_03/","queries/data_structural_compile_04/","distinct audit template path"],
 ["generated_data_resource_option_repair","generated_data_structural_repair","current structurally repaired source group"]
 ];
 const texts={},rows=[],rowMap=new Map();
 const positions=(s,t)=>{const a=[];let i=0;while((i=s.indexOf(t,i))>=0){a.push(i);i+=t.length;}return a;};
 const apply=(path,before,after,reason,required=false)=>{
  const raw=texts[path],at=positions(raw,before),count=at.length;
  if(required&&!count)throw Error("Missing literal "+path+" "+reason);
  if(!count||before===after)return;
  const prev=describe(raw),next=raw.split(before).join(after);
  const post=at.map((n,i)=>n+i*(after.length-before.length));
  texts[path]=next;rowMap.get(path).edits.push({kind:"exact_literal",before,after,occurrences:count,positions_before:at,positions_after:post,reason,before_whole:prev,after_whole:describe(next)});
 };
 const order=["programs/cohort_common.py","programs/process_once.py","programs/cohort_preflight.py","programs/snapshot_export.py","programs/materialize_external_inputs.py","programs/run_cohort.py","programs/run_hosted.py","programs/prepare_snapshot.py","programs/publish_results.py","owned_result_reader/read_result_manifest.js","owned_result_reader/verify_raw_file.mjs"];
 for(const path of order){
  const raw=donor.programs[path];if(typeof raw!=="string")throw Error("Missing donor "+path);
  texts[path]=raw;const row={path,before:describe(raw),edits:[]};rows.push(row);rowMap.set(path,row);
  for(const[a,b,why]of replacements)apply(path,a,b,why);
 }
 const pins={};
 for(const path of order){
  for(const[dependency,p]of Object.entries(pins)){
   const old=describe(donor.programs[dependency]);
   if(old.sha256!==p.sha256)apply(path,old.sha256,p.sha256,"propagate current "+dependency+" SHA256");
   if(old.git_blob!==p.git_blob)apply(path,old.git_blob,p.git_blob,"propagate current "+dependency+" Git identity");
  }
  if(path==="programs/publish_results.py"){
   const old=describe(donor.programs["programs/snapshot_export.py"]),p=pins["programs/snapshot_export.py"];
   apply(path,'"path": "programs/snapshot_export.py", "bytes": '+old.bytes,'"path": "programs/snapshot_export.py", "bytes": '+p.bytes,"strict current snapshot bridge byte count",true);
  }
  pins[path]=describe(texts[path]);
 }
 const invert=row=>{
  let inverse=texts[row.path];
  for(const e of [...row.edits].reverse()){
   for(const off of [...e.positions_after].reverse()){
    if(inverse.slice(off,off+e.after.length)!==e.after)throw Error("Inverse offset mismatch "+row.path);
    inverse=inverse.slice(0,off)+e.before+inverse.slice(off+e.after.length);
   }
   if(JSON.stringify(describe(inverse))!==JSON.stringify(e.before_whole))throw Error("Intermediate inverse "+row.path);
  }
  return inverse;
 };
 for(const row of rows){
  row.after=describe(texts[row.path]);row.changed=row.before.git_blob!==row.after.git_blob;
  if(invert(row)!==donor.programs[row.path])throw Error("Full inverse "+row.path);
  row.forward_exact=true;row.inverse_exact=true;
 }
 const wfpath="workflow.source.yml";texts[wfpath]=donor.workflow;
 const wfrow={path:wfpath,before:describe(donor.workflow),edits:[]};rowMap.set(wfpath,wfrow);
 for(const[a,b,why]of replacements)apply(wfpath,a,b,why);
 apply(wfpath,"Original196 single data module bounded elaboration resource repair and immutable custody","Original196 single data module structural array repair and immutable custody","current workflow title",true);
 for(const path of ["programs/run_hosted.py","programs/prepare_snapshot.py","programs/publish_results.py"])apply(wfpath,describe(donor.programs[path]).sha256,pins[path].sha256,"strict current workflow guard "+path,true);
 wfrow.after=describe(texts[wfpath]);
 if(invert(wfrow)!==donor.workflow)throw Error("Workflow inverse");
 wfrow.forward_exact=wfrow.inverse_exact=true;
 if(!texts[wfpath].includes("branches:\n      - research/41ada-original196-finite-data-long-compile0001"))throw Error("Existing branch changed");
 if((texts[wfpath].match(/__ROOT_FREEZE_DISPATCH_SHA256__/g)||[]).length!==2)throw Error("Dispatch placeholders");
 const bridge=pins["programs/snapshot_export.py"],pub=texts["programs/publish_results.py"];
 for(const v of [String(bridge.bytes),bridge.sha256,bridge.git_blob])if(!pub.includes(v))throw Error("Current strict bridge pin missing");
 return {programs:Object.fromEntries(order.map(p=>[p,texts[p]])),program_pins:pins,program_derivation:{schema:"p196.original196_finite_data_structural_compile0004.exact_program_derivation.v1",donor_commit:"4d92a5c3a00a2b408dbf5120d58a22aef1755625",rows,edits:rows.reduce((n,r)=>n+r.edits.length,0),substitutions:rows.reduce((n,r)=>n+r.edits.reduce((a,e)=>a+e.occurrences,0),0),program_invocations:0,old_scopes_reentered:0,source_parser_calls:0},workflow:texts[wfpath],workflow_derivation:wfrow,scope_replacements:replacements.map(([a,b])=>[a,b])};
}