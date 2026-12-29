function buildDepthFourTailRestorationRepairMetadata(donorTexts,cfg,describe){
 "use strict";
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const old=JSON.parse(donorTexts["metadata/preparation_config.json"]);
 if(cfg.source.sha256!==old.source.sha256||cfg.source.git_blob!==old.source.git_blob||cfg.source.bytes!==old.source.bytes)throw Error("Exact unchanged source required");
 if(!cfg.measured_failure||cfg.parent!==cfg.measured_failure.commit)throw Error("Genuine measured-failure parent required");
 const words=[
  [old.package,cfg.package],
  ["p196_original196_depth_four_tail_obstruction_0001_first_compile","p196_original196_depth_four_tail_obstruction_0002_first_compile"],
  ["original196-depth-four-tail-obstruction-0001-first-compile","original196-depth-four-tail-obstruction-0002-first-compile"],
  ["compile-original196-depth-four-tail-obstruction","compile-original196-depth-four-tail-obstruction-0002"],
  ["original196_depth_four_tail_obstruction0001.first_compile0001","original196_depth_four_tail_obstruction0001.first_compile0002"],
  ["ROOT_RESERVED_ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION_FIRST_COMPILE_STDOUT_TRANSPORT","ROOT_RESERVED_ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION_RESTORATION_REPAIR0002_STDOUT_TRANSPORT"],
  ["ROOT_RESERVED_ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION_FIRST_COMPILE","ROOT_RESERVED_ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION_RESTORATION_REPAIR0002_COMPILE"],
  ["ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION0001_OPERATIONS","ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION0001_RESTORATION_REPAIR0002_OPERATIONS"],
  ["ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION0001_FROZEN_DECODER_SOURCE","ORIGINAL196_DEPTH_FOUR_TAIL_OBSTRUCTION0001_RESTORATION_REPAIR0002_FROZEN_DECODER_SOURCE"],
  ["finalizeOriginal196DepthFourTailObstructionFirstCompile","finalizeOriginal196DepthFourTailObstructionFirstCompile0002"],
  ["decodeOriginal196DepthFourTailObstruction0001FirstCompileDiagnostics","decodeOriginal196DepthFourTailObstructionRestorationRepair0002Diagnostics"]
 ];
 const pins=new Map(),texts={},programRecords=[],controlRecords=[];
 const programPaths=JSON.parse(donorTexts["metadata/program_source_derivations.json"]).records.map(r=>r.path);
 const order=JSON.parse(donorTexts["metadata/dependency_binding_order.json"]).ordered_paths;
 function pinMap(before,after,path){const old=pins.get(before.sha256);if(old&&JSON.stringify(old.after)!==JSON.stringify(after))throw Error("Conflicting whole pin "+path);pins.set(before.sha256,{before,after,path});}
 function string(s){for(const[a,b]of words)if(a!==b)s=s.split(a).join(b);for(const{before,after}of pins.values()){if(before.sha256!==after.sha256)s=s.split(before.sha256).join(after.sha256);if(before.git_blob!==after.git_blob)s=s.split(before.git_blob).join(after.git_blob);}return s;}
 function tx(x,key=""){
  if(["accepted_donor","accepted_immediate_donor","adopted_donor"].includes(key))return clone(x);
  if(Array.isArray(x))return x.map(v=>tx(v));
  if(x&&typeof x==="object"){
   const y={},mapped=typeof x.sha256==="string"?pins.get(x.sha256):null;
   for(const[a,b]of Object.entries(x)){
    if(mapped&&["bytes","sha256","git_blob"].includes(a))y[string(a)]=mapped.after[a];
    else y[string(a)]=tx(b,a);
   }return y;
  }
  return typeof x==="string"?string(x):x;
 }
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function diff(a,b,p=""){
  if(eq(a,b))return[];
  if(a&&b&&!Array.isArray(a)&&!Array.isArray(b)&&typeof a==="object"&&typeof b==="object"&&eq(Object.keys(a),Object.keys(b)))
   return Object.keys(a).flatMap(q=>diff(a[q],b[q],p+"/"+q.replaceAll("~","~0").replaceAll("/","~1")));
  return[{pointer:p,before:a,after:b,before_exists:true,after_exists:true}];
 }
 function apply(value,ops,inverse){
  let x=clone(value);
  for(const o of inverse?[...ops].reverse():ops){
   const want=inverse?o.after:o.before,next=inverse?o.before:o.after;
   if(o.pointer===""){if(!eq(x,want))throw Error("Root JSON before-image");x=clone(next);continue;}
   const parts=o.pointer.split("/").slice(1).map(v=>v.replaceAll("~1","/").replaceAll("~0","~"));
   let at=x;for(const q of parts.slice(0,-1))at=at[q];const q=parts.at(-1);
   if(!eq(at[q],want))throw Error("JSON before-image "+o.pointer);at[q]=clone(next);
  }return x;
 }
 function program(path){
  const before=donorTexts[path];if(typeof before!=="string")throw Error("Missing whole donor "+path);
  let raw=before;const operations=[];
  function edit(label,a,b,required=false){
   if(a===b)return;
   const count=raw.split(a).length-1;
   if(!count){if(required)throw Error("Missing exact span "+path+" "+label);return;}
   const offsets=[];let at=0;while((at=raw.indexOf(a,at))!==-1){offsets.push(at);at+=a.length;}
   const r={label,before:a,after:b,occurrences:count,before_offsets_utf16:offsets,after_offsets_utf16:offsets.map((v,i)=>v+i*(b.length-a.length)),before_pin:describe(raw)};
   raw=raw.split(a).join(b);r.after_pin=describe(raw);operations.push(r);
  }
  for(const[a,b]of words)edit("distinct_scope_identity",a,b);
  for(const{before:b,after:a}of pins.values()){
   edit("exact_current_dependency_SHA256",b.sha256,a.sha256);
   edit("exact_current_dependency_Git",b.git_blob,a.git_blob);
  }
  if(path==="restore_inputs.py"){
   const index=describe(texts["checkout_payload_index.json"]);
   edit("measured_checkout_index_size_correction","CHECKOUT_INDEX_BYTES = 5744","CHECKOUT_INDEX_BYTES = "+index.bytes,true);
  }
  if(path==="metadata/finalize_candidate.js"){
   edit("bind_distinct_operations_parent",
    '  const SOURCE_API_COMMIT = "'+cfg.Root_source_authority.commit+'";',
    '  const SOURCE_API_COMMIT = "'+cfg.Root_source_authority.commit+'";\n  const OPERATIONS_PARENT = "'+cfg.parent+'";',true);
   edit("separate_failure_parent_from_source_authority","publication.parent===SOURCE_API_COMMIT","publication.parent===OPERATIONS_PARENT",true);
   edit("exact_current_manifest_parent","manifest.parent===SOURCE_API_COMMIT","manifest.parent===OPERATIONS_PARENT",true);
  }
  let inverse=raw;
  for(const o of [...operations].reverse())for(const offset of [...o.after_offsets_utf16].reverse()){
   if(inverse.slice(offset,offset+o.after.length)!==o.after)throw Error("Program inverse span "+path);
   inverse=inverse.slice(0,offset)+o.before+inverse.slice(offset+o.after.length);
  }
  if(inverse!==before)throw Error("Program whole inverse "+path);
  texts[path]=raw;pinMap(describe(before),describe(raw),path);
  programRecords.push({path,donor_commit:cfg.donor_commit,before:describe(before),current:describe(raw),changed:before!==raw,operations,exact_forward:true,exact_inverse:true});
 }
 function control(path){
  const before=donorTexts[path];if(typeof before!=="string")throw Error("Missing control "+path);
  const a=JSON.parse(before),b=tx(a);
  if(path==="source_only_boundary.json"){
   b.old_scopes=a.old_scopes+" The measured combined28044 run "+cfg.measured_failure.actual.run+" is closed after restoration failure; source installation, compilation and official calls were zero.";
   b.restoration_repair={failure:clone(cfg.measured_failure),source_unchanged:true,old_scope_reentry:false,extra_logging_added:false};
  }
  if(path==="metadata/finalization_API.json"){
   b.endpoint_contract_change=cfg.endpoint_contract_change;
   b.operations_parent=cfg.parent;b.operations_parent_is_source_API_commit=false;
   b.source_API_commit=cfg.Root_source_authority.commit;
  }
  if(path==="plan.json"){
   b.accepted_immediate_donor=clone(cfg.adopted_donor);
   b.measured_failure=clone(cfg.measured_failure);
  }
  const raw=json(b),operations=diff(a,b);
  if(json(apply(a,operations,false))!==raw||json(apply(b,operations,true))!==before)throw Error("Exact JSON inverse "+path);
  texts[path]=raw;pinMap(describe(before),describe(raw),path);
  controlRecords.push({path,donor_commit:cfg.donor_commit,before:describe(before),current:describe(raw),changed:before!==raw,operations,forward_exact:true,inverse_exact:true});
 }
 for(const path of programPaths.filter(x=>!order.includes(x)))program(path);
 for(const path of order){if(programPaths.includes(path))program(path);else control(path);}
 return {texts,programRecords,controlRecords,pinMappings:[...pins.values()],words,dependencyOrder:order,config:cfg};
}
