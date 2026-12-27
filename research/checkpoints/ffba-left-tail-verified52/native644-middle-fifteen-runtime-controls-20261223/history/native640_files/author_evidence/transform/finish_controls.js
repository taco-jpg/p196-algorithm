(function finishNative640(i,H) {
 const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x));
 const f=cl(i.stage1.files),plan=i.stage1.plan,old=i.previous;
 Object.assign(f,i.transformed.output);
 f["runtime_provider_metadata.json"]=j({
 schema:"p196-native640-existing-runtime-transport/v1",runtime:plan.runtime,
 restoration_source:H.id(f["restore_runtime36.py"]),installer:H.id(f["install_runtime36.py"]),
 historical_downloader:H.id(f["historical_inventory_downloader.py"]),runtime_provider:"original639",
 additional_runtime_downloads:0,tool_execution_during_restoration:false,resources:plan.resources,native_resource_changes:false
 });
 f["README.md"]="# Native640: exact remaining38 original targets\n\n"+
 "Inactive source/control packet. Root owns candidate construction, one activation and original intake.\n\n"+
 "The fixed base is cad6af2c9c5199fe35b4183ae3647f6679844e9f with71 unchanged inherited workflows. Accepted655 authority remains549eb1bbb18f5c24c7e093cefd4b53925c49f182.\n\n"+
 "The cohort has38 targets,399 theorem bodies,235 full-name audits and711572 source bytes. EvenOpening432406 is first; all37 later original639 target records are literal. AcceptedOpeningRows655 is copied and never rebuilt or replayed.\n\n"+
 "The separately sealed original639 provider restores321 accepted pairs and the saved runtime ZIP. No earlier original log is reacquired. Whole-archive guards and native8GiB/1200s/4M-heartbeat/one-thread limits remain unchanged.\n\n"+
 "Only the exact newly downloaded enclosing ZIP p196_native640_original639_copy321/P196_Original639_52059354202.zip is excluded from the future artifact upload. All selected bytes, runtime, receipts, controls and partial evidence remain.\n\n"+
 "The current provider and complete controls require separate independent peer adoption and Root's exact candidate/trigger checks before execution. Static validation does not establish compilation, performance or acceptance.\n";
 const providerInput=JSON.parse(f["provider_inputs/original639.json"]);
 const runtimeFiles=Object.keys(f).filter(p=>!["controls_manifest.json","workflow.template.yml.txt"].includes(p));
 const manifest={schema:"p196-native640-runtime-controls-manifest/v1",
 status:"INACTIVE_FIXED38_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",
 files:runtimeFiles.sort().map(path=>({path,sha256:H.id(f[path]).sha256,bytes:H.id(f[path]).bytes})),
 python_asts:cl(JSON.parse(old["controls_manifest.json"]).python_asts),
 provider_input_manifests:["provider_inputs/original639.json"],upload_only_exclusions:cl(plan.upload_only_exclusions),
 compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
 f["controls_manifest.json"]=j(manifest);
 const edits=[
 ["fixed39","fixed38"],["native639","native640"],["repair639","repair640"],
 ["opening-rows","even-opening"],["opening_rows","even_opening"],
 ["original637","original639"],["Original637","Original639"],
 ["selected320","selected321"],["copy320","copy321"],["copy637","copy639"],
 ["exact320","exact321"],["Run39","Run38"],["52046888282","52059354202"],
 [H.id(old["controls_manifest.json"]).sha256,H.id(f["controls_manifest.json"]).sha256]];
 let workflow=old["workflow.template.yml.txt"];const stages=[];
 for(const [from,to]of edits){
  const before=workflow,positions=[];let at=0;while((at=before.indexOf(from,at))>=0){positions.push(at);at+=from.length;}
  if(!positions.length)throw Error("Workflow replacement absent:"+from);
  let text="",last=0,after_positions=[];
  for(const p of positions){text+=before.slice(last,p);after_positions.push(text.length);text+=to;last=p+from.length;}text+=before.slice(last);
  stages.push({old:from,replacement:to,occurrences:positions.length,before_positions:positions,after_positions});workflow=text;
 }
 let inverse=workflow;
 for(const r of stages.slice().reverse())for(const p of r.after_positions.slice().reverse()){
  if(inverse.slice(p,p+r.replacement.length)!==r.replacement)throw Error("Workflow inverse anchor");
  inverse=inverse.slice(0,p)+r.old+inverse.slice(p+r.replacement.length);
 }
 if(inverse!==old["workflow.template.yml.txt"])throw Error("Workflow inverse differs");
 f["workflow.template.yml.txt"]=workflow;
 return {files:f,manifest,workflow_stages:stages,full_workflow_inverse:true,runtime_sibling_count:runtimeFiles.length,provider_sibling_count:providerInput.files.length};
})