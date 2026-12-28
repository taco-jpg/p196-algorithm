(function Q13Preparation03Metadata(config,texts,H,G,D,X){
 const json=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v));
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const need=(c,m)=>{if(!c)throw Error(m);};
 for(const[role,pin]of Object.entries(config.inputs))need(typeof texts[role]==="string"&&same(G.textPin(texts[role]),pin),"complete metadata input "+role);
 const parse=r=>JSON.parse(texts[r]),beforeDriver=texts.baseline_driver,currentDriver=texts.driver;
 const oldNames=config.baseline_names,names=config.names;
 const renamePath=p=>p===oldNames.workflow?names.workflow:p.startsWith(oldNames.ci+"/")?names.ci+p.slice(oldNames.ci.length):p.startsWith(oldNames.cp+"/")?names.cp+p.slice(oldNames.cp.length):p;
 const originalRuntime=parse("baseline_runtime"),outer=parse("outer"),stat=parse("static"),physical=parse("physical_preflight");
 const currentPathPins={};
 for(const row of originalRuntime.paths)if(renamePath(row.path)!==row.path)currentPathPins[renamePath(row.path)]={git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes};
 currentPathPins[names.workflow]=config.inputs.workflow;
 currentPathPins[names.ci+"/hosted_primitive_two_prepare.py"]=config.inputs.driver;
 currentPathPins[names.ci+"/plan.json"]=config.inputs.outer;
 currentPathPins[names.ci+"/STATIC_FILES.json"]=config.inputs.static;
 const relative={
  "bundle/source/P196/NeutralNineCap/EightBulkThirteenLateCarry.lean":"source",
  "bundle/history/THIRTEEN_LATE_CARRY_SOURCE_PACKET.json":"source_packet",
  "bundle/history/THIRTEEN_LATE_CARRY_SOURCE_API.json":"source_api",
  "bundle/history/THIRTEEN_LATE_CARRY_SOURCE_DEPENDENCIES.json":"source_dependencies",
  "bundle/reviews/THIRTEEN_LATE_CARRY_SOURCE_PEER.json":"source_adoption",
  "bundle/reviews/THIRTEEN_LATE_CARRY_SOURCE_CHECKS.json":"evidence",
  "bundle/reviews/THIRTEEN_LATE_CARRY_AUTHOR_CUSTODY.json":"source_custody",
  "bundle/specification/THIRTEEN_LATE_CARRY_TARGET_DESCRIPTOR.json":"descriptor",
  "bundle/proof_plan.json":"proof_plan"
 };
 for(const[rel,role]of Object.entries(relative))currentPathPins[names.cp+"/"+rel]=config.inputs[role];
 const paths=originalRuntime.paths.map(row=>{
  const path=renamePath(row.path),pin=currentPathPins[path]??{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes};
  const inherited=path===row.path,existing=physical.leaves[path]??null;
  need(inherited?existing&&existing.sha===pin.git_blob&&existing.size===pin.bytes:physical.missing.some(x=>x.path===path),"exact physical selector "+path);
  return{role:inherited?"inherited exact executed input":"current SOURCE02 preparation03 alias",path,...pin,opaque:row.opaque===true,
   source:{baseline_path:row.path,baseline_pin:{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes}},
   inherited,existing};
 });
 need(paths.length===135&&paths.filter(x=>x.inherited).length===108&&paths.filter(x=>x.opaque).length===91,"runtime counts");
 for(const row of stat.bundle_files){const r=paths.find(x=>x.path===names.cp+"/"+row.path);need(r&&r.sha256===row.sha256&&r.bytes===row.bytes,"every bundle path "+row.path);}
 const runtime={schema:"p196.e8-thirteen-late-carry-source-prepare03.complete-runtime-checkout.v1",status:"ALL_135_EXACT_SELECTORS_BOUND_BEFORE_CANDIDATE",
  fixed_parent:config.fixed_parent,workflow:config.inputs.workflow,driver:config.inputs.driver,outer:config.inputs.outer,
  baseline:config.baseline,baseline_resolution:config.inputs.baseline_runtime,fixed_parent_resolution:config.inputs.physical_preflight,
  paths,selectors:paths.map(x=>x.path),counts:{runtime_paths:135,new_paths:27,inherited_paths:108,opaque_metadata:91,ordinary_bodies:44,base_parts:13,current_parts:77},
  source_control_bindings:outer.staging.source_control_bindings,all_paths_explicit_regular:true,all_new_paths_absent:true,all_existing_paths_exact:true,
  opaque_policy:"Only exact Git SHA, size, mode and complete canonical parent metadata are used for the91 opaque leaves. No opaque or LOCAL body is fetched.",
  future_candidate:null,actual_source_freeze:null,native_result:null,actions:{original:0,ownlog:0,opaque_read:0,LOCAL_read:0,ref:0,runtime:0}};
 const runtimeText=json(runtime),runtimePin=G.textPin(runtimeText);
 const oldFunctions=X.declarations(beforeDriver),functions=X.declarations(currentDriver).map(after=>{
  const before=oldFunctions.find(x=>x.name===after.name);need(before,"old function "+after.name);
  return{name:after.name,header:after.header,before,after,header_unchanged:before.header===after.header,whole_body_unchanged:before.text===after.text};
 });
 need(functions.length===42&&functions.every(x=>x.header_unchanged),"all42 headers");
 const changed=functions.filter(x=>!x.whole_body_unchanged).map(x=>x.name);
 need(same(changed,["common","validate_primitive_plan"]),"two changed functions only");
 const baselineAPI=parse("baseline_API");
 const nested=baselineAPI.nested_functions.map(row=>{
  const before=clone(row.after),text=before.text,start=currentDriver.indexOf(text);
  need(start>=0&&currentDriver.indexOf(text,start+1)<0,"unique whole nested "+row.name);
  const after={...clone(before),start,end:start+text.length,pin:G.textPin(text),header_pin:G.textPin(before.header)};
  return{name:row.name,before,after,header_unchanged:true,whole_body_unchanged:true};
 });
 const oldGlobals=X.globals(beforeDriver),newGlobals=X.globals(currentDriver);
 const globals=Object.keys(newGlobals).map(name=>({name,before:oldGlobals[name],after:newGlobals[name],raw_unchanged:oldGlobals[name]?.raw===newGlobals[name].raw}));
 const helpers=config.helper_inputs.map(row=>{
  const text=texts[row.role];need(same(G.textPin(text),row.pin),"whole helper identity");
  return{role:row.role,path:row.path,pin:row.pin,text,top_level_definitions:X.declarations(text),body_unchanged:true};
 });
 const bodyBefore=functions.find(x=>x.name==="validate_primitive_plan").before.text;
 const bodyAfter=functions.find(x=>x.name==="validate_primitive_plan").after.text;
 const acceptedAnchor="    admission, parent_admission, sixth_proof";
 need(bodyBefore.slice(bodyBefore.indexOf(acceptedAnchor))===bodyAfter.slice(bodyAfter.indexOf(acceptedAnchor)),"entire accepted-input/supplier validation suffix");
 const api={schema:"p196.e8-thirteen-late-carry-source-prepare03.complete-source-control-api.v1",status:"EXACT_SOURCE02_ROOT_REVIEW_PREPARATION03_CONTROL_AUTHOR_ONLY",
  repository:"taco-jpg/p196-algorithm",fixed_parent:config.fixed_parent,baseline:config.baseline,
  current:{driver:config.inputs.driver,workflow:config.inputs.workflow,outer:config.inputs.outer,proof_plan:config.inputs.proof_plan,static:config.inputs.static,descriptor:config.inputs.descriptor,evidence:config.inputs.evidence},
  exact_inverse:config.inputs.inverse,generator:config.control_generator,generator_inputs:config.control_generator_inputs,
  function_count:42,all42_headers_unchanged:true,unchanged_complete_body_count:40,changed_complete_body_count:2,changed_function_names:changed,functions,
  nested_function_count:nested.length,nested_functions:nested,globals,
  unchanged_helper_sources:helpers,all_helper_source_bytes_unchanged:true,
  source_schema_validation:{before:config.inputs.baseline_guard,after:config.inputs.current_guard,current_combined_independent_review_and_adoption:config.inputs.source_adoption,current_independent_checks:201,current_author_checks:3765,current_author_identity_checks:207,historical_independent_source_checks:544,historical_evidence_qualified:true,entire_accepted_input_and_supplier_suffix_unchanged:true,original465_order_unchanged:true,original21_and9_helper_payloads_unchanged:true},
  source:{source:config.inputs.source,API:config.inputs.source_api,packet:config.inputs.source_packet,dependencies:config.inputs.source_dependencies,author_custody:config.inputs.source_custody,review:config.inputs.source_adoption,public_types_unchanged:2,accepted_prerequisites:105,pending_providers:0,compiled:false},
  input:{kind:"ACTUAL_SIXTH_ON_CARRY625",root:config.accepted_admission,required105:config.required105,metadata:outer.accepted_input,accepted_proof_repetition:false,synthetic_union:false},
  runtime_checkout:runtimePin,source_control_bindings:outer.staging.source_control_bindings,
  limits:outer.limits,counts:{bundle_files:16,fresh_writes:28,targets:1,endpoints:2,runtime_paths:135},
  future_actuals:{source_commit:null,source_tree:null,source_plan:null,source_bundle:null,native_result:null,new_kernel_credit:0},
  qualification:"SOURCE02 author peer fields remain historically null; the later actual Root review is bound separately. The exact executed preparation02 scoped_endpoints implementation is unchanged. Current code is not a native result.",
  actions:{original:0,ownlog:0,opaque_read:0,LOCAL_read:0,ref:0,runtime:0}};
 const apiText=json(api),apiPin=G.textPin(apiText);
 const contract={schema:"p196.e8-thirteen-late-carry-source-prepare03.consumption-contract.v1",status:"FULL_SOURCE_AND_CONTROL_BINDINGS_READY_FOR_INDEPENDENT_REVIEW",
  fixed_parent:config.fixed_parent,names,executed_baseline:config.baseline,current_controls:api.current,API:apiPin,inverse:config.inputs.inverse,runtime:runtimePin,
  source:api.source,input:api.input,counts:api.counts,limits:outer.limits,obligations:config.obligations,
  unchanged_scoped_endpoints:true,unchanged_accepted_input_validation_suffix:true,
  historical_native_failure:config.historical_native_failure,preseal_generator_corrections:config.generator_corrections,
  source_compiled:false,actual_source_freeze:null,actual_source_commit:null,actual_source_tree:null,actual_source_plan:null,actual_source_bundle:null,native_result:null,
  no_resource_change:true,no_detached_snapshot:true,root_exclusive:["refs","workflow_execution","runtime","ownlogs","originals","opaque_bodies","LOCAL_bodies","admission"],
  actions:{compiler:0,checker:0,original:0,ownlog:0,opaque_read:0,LOCAL_read:0,ref:0,runtime:0}};
 const contractText=json(contract);
 function orders(a,b,path=[]){if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)||Array.isArray(b))return[];const x=Object.keys(a),y=Object.keys(b),r=JSON.stringify(x)===JSON.stringify(y)?[]:[{path,before_keys:x,after_keys:y}];for(const k of x)if(Object.hasOwn(b,k))r.push(...orders(a[k],b[k],[...path,k]));return r;}
 const outputs={runtime:runtimeText,API:apiText,contract:contractText};
 const inverse={schema:"p196.e8-thirteen-late-carry-source-prepare03.exact-API-runtime-contract-inverse.v1",status:"METADATA_ONLY_NOT_EXECUTED",serialization:"JSON.stringify(value,null,2) plus LF; apply exact value deltas then the selected side's complete object key order",
  entries:[["API","baseline_API"],["runtime","baseline_runtime"],["contract","baseline_contract"]].map(([role,beforeRole])=>{
   const a=parse(beforeRole),b=JSON.parse(outputs[role]);return{role,before:config.inputs[beforeRole],after:G.textPin(outputs[role]),groups:D.jsonDelta(a,b),object_order:orders(a,b)};
  }),runtime_actions:0,source_changes:0};
 outputs.metadata_inverse=json(inverse);
 return{outputTexts:outputs,pins:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,G.textPin(v)])),current_path_pins:currentPathPins,changed_functions:changed};
})
