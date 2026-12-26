function deriveIncomingSeven(input, H) {
  const oldPacket="research/checkpoints/serotine90-zero-gap-predecessor/outer-five-third-growth-controls";
  const packet="research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions";
  const project="serotine90_actual_incoming_prefix_exclusions";
  const runtime="serotine90-actual-incoming-prefix-exclusions";
  const workflow=".github/workflows/research-serotine90-actual-incoming-prefix-exclusions.yml";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const values=JSON.parse(JSON.stringify(input.baseContract.target_values));
  const modules=input.targets.map(t=>t.module),eps=input.targets.flatMap(t=>t.endpoints);
  Object.assign(values,{
    APPLICATION_PACKET:packet,APPLICATION_RUNTIME:runtime,APPLICATION_PROJECT:project,
    APPLICATION_WORKFLOW:workflow,APPLICATION_SUCCESS:"EXACT_ACCEPTED_ACTUAL_INCOMING_PREFIX_EXCLUSIONS_INPUTS_READY",
    APPLICATION_MODULES:modules,
    APPLICATION_BLOBS:Object.fromEntries(input.targets.map(t=>[t.module,t.source])),
    APPLICATION_IMPORTS:Object.fromEntries(input.targets.map(t=>[t.module,t.imports])),
    APPLICATION_ENDPOINTS:Object.fromEntries(input.targets.map(t=>[t.module,t.endpoints.map(e=>e.qualified_name)])),
    APPLICATION_AUDITS:eps.map(e=>e.qualified_name),
    APPLICATION_SOURCE_AUDITS:Object.fromEntries(input.targets.map(t=>[t.module,t.source_prints])),
    APPLICATION_FRESH_DEPENDENCIES:Object.fromEntries(input.targets.map(t=>[t.module,t.fresh_dependencies])),
    APPLICATION_PUBLIC_TYPES:Object.fromEntries(eps.map(e=>[e.qualified_name,e.full_header])),
    APPLICATION_EXPLICIT_ARGUMENT_COUNTS:Object.fromEntries(eps.map(e=>[e.qualified_name,e.explicit_arguments])),
    APPLICATION_RESULT_TYPES:Object.fromEntries(eps.map(e=>[e.qualified_name,e.result_type])),
    APPLICATION_IMPORTED_AUDIT_INPUTS:input.targets.map(t=>({
      module:t.module,path:packet+"/imported_audits/"+t.module.split(".").pop()+".lean.txt",
      git_blob:t.audit,endpoints:t.endpoints.map(e=>e.qualified_name),
      explicit_arguments:t.endpoints.map(e=>e.explicit_arguments)
    }))
  });
  const journal={schema:"p196-actual-incoming-prefix-exclusions-four-file-complete-inverse-v1",
    baseline_index:"03cc563ffcd0e8a286f29c257c262c8cd3ec0217",
    corrected_manifest:"ea12b3df0f703e347ab0d01fddb9c44fc9d0f5e9",
    ordered_manifest_authority_peer:"968f9dafcda2bc89a92cf261241a259ec3fa35da",
    status:"SOURCE_ONLY_BASE_NULL_NATIVE_PENDING",files:[]};
  const mutate=(label,before)=>({
    label,before,after:before,stages:[],
    replace(name,oldText,newText){
      if(oldText===newText)return;
      const p=this.after.indexOf(oldText);
      if(p<0||this.after.indexOf(oldText,p+1)>=0)throw new Error("nonunique "+label+" "+name);
      const start=this.after;
      this.after=start.slice(0,p)+newText+start.slice(p+oldText.length);
      this.stages.push({name,position:p,before:oldText,after:newText,
        before_git_blob:H.git(start),after_git_blob:H.git(this.after),occurrences:1});
    },
    finish(){const {label,before,after,stages}=this;
      journal.files.push({label,before_git_blob:H.git(before),after_git_blob:H.git(after),before,after,stages});return after;}
  });
  const cm=mutate("constants",input.baselines.constants);
  cm.replace("target comment",
    "# Target-only declarations for three local third-growth controls; all three full audits have zero caller arguments.",
    "# Target-only declarations for seven actual incoming-prefix modules; twenty complete audits retain 188 caller arguments.");
  for(const [name,oldValue] of Object.entries(input.baseContract.target_values)){
    cm.replace(name,name+" = "+JSON.stringify(oldValue,null,4),name+" = "+JSON.stringify(values[name],null,4));
  }
  const constants=cm.finish(),constantsPin=H.git(constants);
  const wm=mutate("wrapper",input.baselines.wrapper);
  wm.replace("target description","Restore three local-control targets from immutable original authorities; inactive until reviewed.",
    "Restore seven incoming-prefix targets from immutable original authorities; inactive until reviewed.");
  wm.replace("target constants pin",'"targets": ("target_constants.py", "de8cac7d236360ac588ed4a433735ccb1f21ad20")',
    '"targets": ("target_constants.py", "'+constantsPin+'")');
  wm.replace("private module label","serotine90_third_growth_controls_immutable_","serotine90_actual_incoming_prefix_exclusions_immutable_");
  wm.replace("fresh module and audit guard","and len(APPLICATION_MODULES) == 3 and len(APPLICATION_AUDITS) == 3",
    "and len(APPLICATION_MODULES) == 7 and len(APPLICATION_AUDITS) == 20");
  wm.replace("complete argument vector","and list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [0,0,0]",
    "and list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [8,8,9,10,10,10,10,7,9,9,11,11,11,11,9,9,8,8,10,10]");
  wm.replace("fresh scope diagnostic","Fresh complete3-module/3-audit/0-argument scope differs",
    "Fresh complete7-module/20-audit/188-argument scope differs");
  wm.replace("explicit argument sum","sum(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 0",
    "sum(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 188");
  wm.replace("imported contract diagnostic","All three complete imported example contracts are required",
    "All twenty complete imported example contracts are required");
  wm.replace("manifest first compile and replay scope",'"expected_fresh_modules": 3, "expected_fresh_replays": 3,',
    '"expected_fresh_modules": 7, "expected_fresh_replays": 7,');
  wm.replace("manifest audit scope",'"expected_audited_endpoints": 3, "expected_imported_project_modules": 1,',
    '"expected_audited_endpoints": 20, "expected_imported_project_modules": 1,');
  wm.replace("current intake schema",'"schema": "p196-third-growth-local-controls-application"',
    '"schema": "p196-actual-incoming-prefix-exclusions-application"');
  wm.replace("current pending output counts",'"fresh_modules_pending": 3, "fresh_first_replays_pending": 3, "fresh_audits_pending": 3,',
    '"fresh_modules_pending": 7, "fresh_first_replays_pending": 7, "fresh_audits_pending": 20,');
  const wrapper=wm.finish(),wrapperPin=H.git(wrapper);
  const oldM=JSON.parse(input.baselines.manifest),m=JSON.parse(input.baselines.manifest);
  if(!same(m.retained_not_imported_modules,input.ordered.retained)
      ||!same(m.provenance_only_modules,input.ordered.provenance))throw new Error("ordered baseline");
  Object.assign(m,{
    targets:input.targets.map(t=>({module:t.module,source_path:"lean/"+t.module.replace(/\./g,"/")+".lean",
      source_git_blob:t.source,source_checkpoint_path:packet+"/"+t.module.split(".").pop()+".lean.txt",
      imports:t.imports,endpoints:t.endpoints.map(e=>e.qualified_name)})),
    registry_path:"lean/registry.d/"+project+".json",registry_key:project,workflow_path:workflow,
    endpoints:values.APPLICATION_AUDITS,imported_audit_inputs:values.APPLICATION_IMPORTED_AUDIT_INPUTS,
    audit_explicit_argument_counts:values.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
    audit_public_types:values.APPLICATION_PUBLIC_TYPES,audit_result_types:values.APPLICATION_RESULT_TYPES,
    source_audit_declarations:values.APPLICATION_SOURCE_AUDITS,
    allowed_standard_imports:values.APPLICATION_STANDARD_IMPORTS,
    fresh_module_dependencies:values.APPLICATION_FRESH_DEPENDENCIES,
    expected_fresh_modules:7,expected_fresh_replays:7,expected_audited_endpoints:20,
    restorer_source_git_blob:wrapperPin,
    authority_helper_blobs:Object.fromEntries(Object.entries(oldM.authority_helper_blobs).map(([p,s])=>[
      p.startsWith(oldPacket+"/")?packet+p.slice(oldPacket.length):p,
      p===oldPacket+"/target_constants.py"?constantsPin:s]))
  });
  const mm=mutate("manifest",input.baselines.manifest);
  const field=(k,v)=>JSON.stringify({[k]:v},null,2).slice(2,-2);
  for(const k of Object.keys(oldM))if(!same(oldM[k],m[k]))mm.replace(k,field(k,oldM[k]),field(k,m[k]));
  const manifest=mm.finish();
  if(manifest!==JSON.stringify(m,null,2)+"\n")throw new Error("manifest exact serialization");
  const oldR=JSON.parse(input.baselines.registry),oldKey=Object.keys(oldR)[0],oldEntry=oldR[oldKey];
  const entry={id:project,
    title:"Actual reverse-add incoming-prefix exclusions",
    scope:"Seven fresh modules receive seven first same-object official replays and twenty complete unspecialized endpoint audits, retaining all 188 explicit caller arguments and all result types. The accepted Foundation is the sole actual old import; the other 37 retained accepted modules remain original custody inputs. The scope includes growing and nongrowing folded prefix restrictions, their full all-clock compositions, and exact numerical/actual196 transports at the stated positive-time guards. Original196 remains unresolved.",
    roots:modules,modules:modules,endpoints:values.APPLICATION_AUDITS,
    endpoint_modules:Object.fromEntries(input.targets.flatMap(t=>t.endpoints.map(e=>[e.qualified_name,t.module])))
  };
  const rm=mutate("registry",input.baselines.registry);
  rm.replace("registry project key",JSON.stringify(oldKey)+": {",JSON.stringify(project)+": {");
  const innerField=(k,v)=>field(k,v).split("\n").map(l=>"  "+l).join("\n");
  for(const k of Object.keys(oldEntry))if(!same(oldEntry[k],entry[k]))rm.replace("entry "+k,innerField(k,oldEntry[k]),innerField(k,entry[k]));
  const registry=rm.finish();
  if(registry!==JSON.stringify({[project]:entry},null,2)+"\n")throw new Error("registry exact serialization");
  const targets=input.targets.map(t=>({...t,source_git_blob:t.source,api_git_blob:t.api,imported_audit_git_blob:t.audit,
    source_path:"lean/"+t.module.replace(/\./g,"/")+".lean",
    source_checkpoint_path:packet+"/"+t.module.split(".").pop()+".lean.txt",
    api_checkpoint_path:packet+"/apis/"+t.module.split(".").pop()+".json",
    imported_audit_path:packet+"/imported_audits/"+t.module.split(".").pop()+".lean.txt",
    native_status:"PENDING"}));
  const files={constants,wrapper,manifest,registry},pins=Object.fromEntries(Object.entries(files).map(([k,s])=>[k,H.git(s)]));
  return {files,pins,values,targets,journal,manifest:m,registry:{[project]:entry},packet,project,runtime,workflow,
    statistics:{fresh:7,first_replays:7,full_audits:20,explicit_arguments:eps.reduce((n,e)=>n+e.explicit_arguments,0),
      actual_old_imports:1,restored:38,retained_not_imported:37,old_products:266,installed_files:267,
      owners:23,internal_edges:7,fresh_products:49,final_products:315,
      stages:journal.files.reduce((n,f)=>n+f.stages.length,0)}};
}