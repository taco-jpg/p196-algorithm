function buildFifthSource03Inputs(c,G){
  const clone=x=>JSON.parse(JSON.stringify(x)), text=x=>JSON.stringify(x,null,2)+"\n";
  const ids=c.ids, base=c.baseline_constants, source=c.source, api=c.api, packet=c.packet;
  const review=c.review, checks=c.review_checks, custody=c.review_custody;
  if(!review||!checks||!custody)throw Error("Closed independent current-source review is required");
  const target=clone(base.TARGET_BINDINGS[ids.module]);
  Object.assign(target,{path:ids.source_path,sha256:source.pin.sha256,bytes:source.pin.bytes});
  const desc=clone(c.baseline_descriptor);
  Object.assign(desc.targets[0],target,{git_blob:source.pin.git_blob});
  for(const item of desc.targets[0].intended_types){
    const b=api.json.public_type_bindings.find(x=>x.name===item.endpoint);
    if(!b||b.header!==item.source_header)throw Error("Unchanged public type mismatch: "+item.endpoint);
    if(source.text.slice(b.start_utf16,b.end_utf16)!==b.header)throw Error("Current exact public header offsets");
    item.start_utf16=b.start_utf16;item.end_utf16=b.end_utf16;
  }
  Object.assign(desc,{source_packet:packet.pin,source_api:api.pin,source_inverse:c.inverse.pin,current_source_review:review.pin,current_source_checks:checks.pin});
  const descText=text(desc),descPin=G.textPin(descText);
  const replacement={
    ["source/"+ids.module.replaceAll(".","/")+".lean"]:source,
    "history/FIFTH_SOURCE_PACKET.json":packet,
    "history/FIFTH_SOURCE_API.json":api,
    "history/FIFTH_SOURCE_INVERSE.json":c.inverse,
    "history/FIFTH_SOURCE_DEPENDENCIES.json":c.dependencies,
    "history/FIFTH_FAILED_SOURCE01.lean":c.failed_source,
    "reviews/FIFTH_SOURCE_PEER.json":review,
    "reviews/FIFTH_SOURCE_CHECKS.json":checks,
    "reviews/FIFTH_SOURCE_CUSTODY.json":custody,
    "specification/FIFTH_TARGET_DESCRIPTOR.json":{pin:descPin,text:descText}
  };
  const files=c.baseline_bundle_files.filter(f=>f.path!=="proof_plan.json").map(f=>{
    const v=replacement[f.path]||f;
    return {path:f.path==="history/FIFTH_FAILED_SOURCE01.lean"?"history/FIFTH_FAILED_SOURCE02.lean":f.path,pin:v.pin,text:v.text};
  });
  if(files.length!==19||files.some(f=>G.textPin(f.text).git_blob!==f.pin.git_blob))throw Error("Exact ordinary input bundle");
  const table=Object.fromEntries(files.map(f=>[f.path,f.pin]));
  const evidence=files.filter(f=>!f.path.startsWith("source/")).map(f=>({bundle_path:f.path,path:ids.evidence_prefix+"/"+f.path.replaceAll("/","__"),sha256:f.pin.sha256,bytes:f.pin.bytes}));
  const actual=clone(base.STAGING.actual_metadata).map(f=>({...f,path:ids.evidence_prefix+"/actual_input__"+f.filename}));
  const plan=clone(c.baseline_proof_plan);
  plan.branch=ids.local_branch;plan.modules={[ids.module]:target};
  plan.evidence=c.original_localcolumns_plan.evidence.concat(evidence.map(f=>({path:f.path,sha256:f.sha256,bytes:f.bytes})),actual.map(f=>({path:f.path,sha256:f.sha256,bytes:f.bytes})));
  const stage=plan[ids.staging_key];
  stage.actual_metadata=actual;
  stage.current_source_review={path:"reviews/FIFTH_SOURCE_PEER.json",...review.pin};
  stage.current_source_checks={path:"reviews/FIFTH_SOURCE_CHECKS.json",...checks.pin};
  const planText=text(plan),planPin=G.textPin(planText);
  files.push({path:"proof_plan.json",pin:planPin,text:planText});
  const bindings=files.map(f=>({path:"bundle/"+f.path,sha256:f.pin.sha256,bytes:f.pin.bytes}));
  const stat=clone(c.baseline_static);
  Object.assign(stat,{input_checkpoint_prefix:ids.CP,bundle_files:bindings,bundle_file_count:files.length,bundle_bytes:files.reduce((s,f)=>s+f.pin.bytes,0)});
  const staticText=text(stat),staticPin=G.textPin(staticText);
  const staging=clone(base.STAGING);
  Object.assign(staging,{input_checkpoint_prefix:ids.CP,static_inputs:{path:ids.CI+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes},
    source_branch:ids.local_branch,source_plan_path:ids.new_plan,proof_plan:{path:ids.CP+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes},
    evidence_copies:evidence,actual_metadata:actual});
  const remap={closed_source_descriptor:"specification/FIFTH_TARGET_DESCRIPTOR.json",source_packet:"history/FIFTH_SOURCE_PACKET.json",source_api:"history/FIFTH_SOURCE_API.json",
    source_inverse:"history/FIFTH_SOURCE_INVERSE.json",source_review:"reviews/FIFTH_SOURCE_PEER.json",source_checks:"reviews/FIFTH_SOURCE_CHECKS.json",source_custody:"reviews/FIFTH_SOURCE_CUSTODY.json"};
  for(const[k,path]of Object.entries(remap))staging[k]={path,...table[path]};
  return {descriptor:desc,descriptor_text:descText,descriptor_pin:descPin,proof_plan:plan,proof_plan_text:planText,proof_plan_pin:planPin,
    static:stat,static_text:staticText,static_pin:staticPin,bundle_files:files,bundle_bindings:bindings,staging,target};
}
