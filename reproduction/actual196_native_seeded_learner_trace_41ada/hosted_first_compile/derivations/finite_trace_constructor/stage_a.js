function finiteTraceConstructStageA(S,H,T){
 const {clone,eq,need,put,putj,alias,historical,descriptorFields}=T;
 S.stage="A_GENUINE_INPUTS_AND_CURRENT_RESTORATION";
 need(S.I["cache_full_acceptance.json"]!==undefined&&S.I["cache_full_descriptor.json"]!==undefined,"genuine_Cache_FULL_inputs_present");
 S.donor_mapping={};const donorManifest=JSON.parse(S.R["source_manifest.json"]);
 for(const r of donorManifest.files)S.donor_mapping[r.path]=clone(r);
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])S.donor_mapping[p]={path:p,mode:"100644",...H.pin(S.R[p])};
 S.mapping=clone(S.donor_mapping);S.bodies={};S.generated_paths={};S.derivations=[];
 need(H.pin(S.R["source_manifest.json"]).sha256==="827f03612c4cea85ead1d3f66d2626bca75b895dc28cadf980446addd676da34","exact_accepted_donor_manifest_custody");
 for(const [path,raw]of Object.entries(S.R)){
  const p=H.pin(raw),d=S.donor_mapping[path];
  need(d&&["bytes","sha256","git_blob"].every(k=>p[k]===d[k]),"new_offline_donor_raw_custody/"+path);
 }
 S.old_plan=JSON.parse(S.R["plan.json"]);S.old_req=JSON.parse(S.R["requirements.json"]);S.old_index=JSON.parse(S.R["checkout_payload_index.json"]);S.old_inv=JSON.parse(S.R["compile_source/harness/import_inventory.json"]);
 need(eq(H.pin(S.I["finite_trace_source.lean"]),S.source_pin)&&eq(H.pin(S.I["finite_trace_source_API_review.json"]),S.api_pin),"exact_new_source_and_accepted_API_custody");
 S.fulls=[];
 for(const kind of ["cache","native"]){
  const d=JSON.parse(S.I[kind+"_full_descriptor.json"]),raw=S.I[kind+"_full_acceptance.json"],p=H.pin(raw),record=JSON.parse(raw);
  need(["bytes","sha256","git_blob"].every(k=>p[k]===d[k]),"genuine_"+kind+"_FULL_whole_raw_binding");
  for(const e of d.required_fields){let value=record;for(const key of e.field)value=value[key];need(typeof value===typeof e.value&&eq(value,e.value),"new_direct_FULL_field/"+kind+"/"+e.field.join("/"));}
  need(d.genuine_full===true&&d.module===S.direct[S.fulls.length],"genuine_current_direct_FULL/"+kind);
  S.fulls.push(d);put(d.path,raw);
 }
 S.locators=JSON.parse(S.I["inherited_locator_inventory.json"]);S.loc_pin=H.pin(S.I["inherited_locator_inventory.json"]);
 need(S.loc_pin.sha256==="cb1611cdf7d92f07644b62c632759ea361d800de640ff38ff93ac2640bee5e8c","accepted_union_locator_receipt_custody");
 put("reference/inherited_locator_inventory.json",S.I["inherited_locator_inventory.json"]);
 S.donor_descriptors={};
 for(const [name,body,dest]of [
  ["plan",S.R["plan.json"],"reference/accepted_native_finite_label_metadata/plan.json"],
  ["review",S.I["donor_operations_review.json"],"reference/accepted_native_finite_label_metadata/operations_review.json"],
  ["inventory",S.R["compile_source/harness/import_inventory.json"],"reference/accepted_native_finite_label_metadata/import_inventory.json"],
  ["requirements",S.R["requirements.json"],"reference/accepted_native_finite_label_metadata/requirements.json"],
  ["checkout_index",S.R["checkout_payload_index.json"],"reference/accepted_native_finite_label_metadata/checkout_payload_index.json"],
  ["source_manifest",S.R["source_manifest.json"],"reference/accepted_native_finite_label_metadata/source_manifest.json"]
 ])S.donor_descriptors[name]=put(dest,body);
 for(const c of Object.values(S.old_req.contents))if(c.package_path)alias("reference/accepted_native_finite_label_origin/"+c.package_path,{bytes:c.bytes,sha256:c.sha256,git_blob:c.blob});
 const modules=clone(S.old_inv.modules),oldNames=new Set(modules.map(r=>r.module)),extra=S.locators.modules.filter(r=>!oldNames.has(r.module));
 need(extra.length===3,"exact_three_appended_inherited_import_rows");
 modules.push(...clone(extra));
 for(const d of S.fulls)modules.push({module:d.module,direct_p196_imports:d.direct_p196_imports,source:"anchored_successor_normalization/native/lean/"+d.module.replaceAll(".","/")+".lean",object:"anchored_successor_normalization/native/lean/"+d.module.replaceAll(".","/")+".olean",...d.module_identity,full_acceptance_commit:d.commit,full_acceptance:descriptorFields(d),full_kernel_acceptance:true,source_recompile:false,object_recompiled:false,old_proof_replay:false});
 need(modules.length===38&&new Set(modules.map(r=>r.module)).size===38,"current_38_distinct_imports");
 need(eq(modules.slice(0,33),S.old_inv.modules),"new_addition_preserves_33_accepted_donor_rows");
 S.modules=modules;
 const inventory={schema:"p196-native-finite-trace-label-agreement-source-import-inventory-v1",status:"ALL_38_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED",module:S.module,direct_p196_imports:S.direct,direct_standard_imports:[],accepted_dependency_modules:38,required_dependency_modules:38,pending_full_dependency_modules:0,prospective_total_module_closure:39,modules,inherited_inventory:{source_commit:S.donor_commit,...H.pin(S.R["compile_source/harness/import_inventory.json"]),modules_preserved_exactly:33},accepted_union_locator_receipt:S.loc_pin,source_only:true,execution_authorized:false,old_import_compiles:0,old_import_replays:0,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null};
 historical("compile_source/harness/import_inventory.json");S.inv_pin=putj("compile_source/harness/import_inventory.json",inventory);
 const source=S.I["finite_trace_source.lean"];put("compile_source/"+S.name+".lean.txt",source);
 historical("compile_source/independent_source_API_review.json");put("compile_source/independent_source_API_review.json",S.I["finite_trace_source_API_review.json"]);
 const statements=S.endpoints.map(endpoint=>{const name=endpoint.split(".").at(-1),start=source.indexOf("theorem "+name),end=source.indexOf(" := by",start);need(start>=0&&end>start,"new_exact_endpoint_statement/"+name);return {name,qualified_name:endpoint,full_statement:source.slice(start,end),compiled:false,official_audited:false};});
 const endpointPlan={schema:"p196-native-finite-trace-label-agreement-endpoint-plan-v1",status:"UNCOMPILED_SOURCE_ONLY",module:S.module,namespace:S.namespace,endpoint_count:2,endpoints:statements,expected_axioms_policy:["propext","Classical.choice","Quot.sound"],actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,source:S.source_pin,execution_authorized:false};
 historical("compile_source/harness/endpoint_plan.json");S.ep_pin=putj("compile_source/harness/endpoint_plan.json",endpointPlan);
 const imports=[];for(const r of modules)for(const kind of ["source","object"])imports.push({path:S.root+"/"+r[kind],sha256:r[kind+"_sha256"],bytes:r[kind+"_bytes"]});imports.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const accepted={schema:"p196-native-finite-trace-label-agreement-accepted-imports-v1",status:"FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",accepted_dependency_modules:38,required_dependency_modules:38,pending_full_dependency_modules:0,target_closure_modules:39,protected_files:imports,direct_full_acceptances:S.fulls.map(d=>({module:d.module,commit:d.commit,path:d.path,...descriptorFields(d)})),source_only:true,execution_authorized:false,old_import_compiles:0,old_proof_replays:0};
 historical("accepted_imports.json");S.accepted_pin=putj("accepted_imports.json",accepted);
 const requirements=clone(S.old_req),history={};
 for(const k of Object.keys(requirements))if(/^(lookup_|pool_)/.test(k)||["prepared_import_scope","prepared_import_rows_unchanged","inherited_pool_requirements_sha256","original_86_rows_and_85_payload_locators_unchanged"].includes(k)){history[k]=requirements[k];delete requirements[k];}
 requirements.inherited_donor_history=history;
 Object.assign(requirements,{schema:"p196-native-finite-trace-label-agreement-restoration-requirements-v1",accepted_dependencies:38,required_dependencies:38,target_closure:39,compile_preparation_commit:S.source_commit,new_runtime_destination:S.root+"/"+S.runtime+"/hosted_runtime",pending_full_dependencies:0,source_api_review_pending:false,direct_full_acceptance_pending:false,inherited_native_finite_label_requirements:H.pin(S.R["requirements.json"]),all_original_94_destinations_and_93_payload_locators_unchanged:true});
 S.additions=[];
 function add(destination,d,packagePath,commit){
  const key=d.sha256,row={path:destination,sha256:key,bytes:d.bytes,content_key:key};
  let content;
  if(requirements.contents[key])content=clone(requirements.contents[key]);
  else{content={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:d.git_blob,sha256:key,bytes:d.bytes,origin:"EXACT_CURRENT_ACCEPTED_OR_NEW_OWNED_METADATA",package_path:packagePath};if(commit)content.commit=commit;requirements.contents[key]=content;}
  need(!requirements.destinations.some(r=>r.path===destination),"new_destination/"+destination);
  requirements.destinations.push(row);S.additions.push({destination,row,content,package_path:packagePath,inherited_content_locator_reused:key in S.old_req.contents});alias(packagePath,d);
 }
 for(const r of modules.slice(33))for(const[kind,ext]of [["source",".lean.txt"],["object",".olean"]])add(S.root+"/"+r[kind],{bytes:r[kind+"_bytes"],sha256:r[kind+"_sha256"],git_blob:r[kind+"_git_blob"]},"reference/imports/"+r.module.split(".").at(-1)+ext,r.full_acceptance_commit);
 add(S.root+"/"+S.runtime+"/prepared_source/"+S.name+".lean.txt",S.source_pin,"compile_source/"+S.name+".lean.txt",S.source_commit);
 add(S.root+"/"+S.runtime+"/source_api_review.json",S.api_pin,"compile_source/independent_source_API_review.json",S.source_api_commit);
 add(S.root+"/"+S.runtime+"/accepted_dependencies/import_inventory.json",S.inv_pin,"compile_source/harness/import_inventory.json");
 add(S.root+"/"+S.runtime+"/accepted_dependencies/endpoint_plan.json",S.ep_pin,"compile_source/harness/endpoint_plan.json");
 for(const d of S.fulls)add(S.root+"/"+S.runtime+"/accepted_dependencies/"+d.path.split("/").at(-1),d,d.path,d.commit);
 add(S.root+"/"+S.runtime+"/accepted_imports.json",S.accepted_pin,"accepted_imports.json");
 requirements.destinations.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 Object.assign(requirements,{required_paths:requirements.destinations.length,distinct_payloads:Object.keys(requirements.contents).length,required_bytes:requirements.destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(requirements.contents).reduce((n,r)=>n+r.bytes,0)});
 S.requirements=requirements;historical("requirements.json");S.req_pin=putj("requirements.json",requirements);
 const additions={schema:"p196-native-finite-trace-label-additive-restoration-v1",inherited:{paths:94,payloads:93,requirements:H.pin(S.R["requirements.json"]),provenance_package_paths_resolve_under:"reference/accepted_native_finite_label_origin"},additions:S.additions,total_paths:requirements.required_paths,total_payloads:requirements.distinct_payloads,all_original_rows_and_locators_preserved:true};
 historical("restoration_additions.json");S.add_pin=putj("restoration_additions.json",additions);
 const entryMap={};
 for(const c of Object.values(requirements.contents)){const r=c.kind==="git_blob"?c:c.carrier;if(r){const v={bytes:r.bytes,git_blob:r.blob,sha256:r.sha256};need(!entryMap[v.sha256]||eq(entryMap[v.sha256],v),"new_checkout_alias_consistency/"+v.sha256);entryMap[v.sha256]=v;}}
 const entries=Object.values(entryMap).sort((a,b)=>a.sha256<b.sha256?-1:a.sha256>b.sha256?1:0);
 const index={schema:"p196-native-finite-trace-label-agreement-checkout-payload-index-v1",repository:"taco-jpg/p196-algorithm",relative_directory:"checkout_payloads",entry_count:entries.length,git_tree:T.treeHash(entries),entries,total_payload_bytes:entries.reduce((n,r)=>n+r.bytes,0),maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),origin_requirements:descriptorFields(S.req_pin),inherited_checkout_entries:63,original_63_entries_unchanged:true,actual_network_payload_reads:0,actual_restoration_calls:0,direct_full_pending:false};
 S.entries=entries;S.index=index;historical("checkout_payload_index.json");S.index_pin=putj("checkout_payload_index.json",index);for(const r of entries)alias("checkout_payloads/"+r.sha256,r);
 S.counts={imports:38,closure:39,protected_paths:requirements.required_paths,distinct_payloads:requirements.distinct_payloads,new_destinations:S.additions.length,compile_protections:requirements.required_paths+1,official_protections:requirements.required_paths+23,checkout_payloads:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes};
 need(S.old_index.entries.every(old=>entries.some(r=>eq(r,old))),"new_checkout_union_preserves_63_donor_rows");
 need(Object.entries(S.old_req.contents).every(([k,v])=>eq(requirements.contents[k],v)),"new_restoration_preserves_93_donor_locators");
 need(S.old_req.destinations.every(old=>eq(requirements.destinations.find(r=>r.path===old.path),old)),"new_restoration_preserves_94_donor_destinations");
 S.execution_inputs={schema:"p196-native-finite-trace-label-agreement-execution-inputs-v1",status:"FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE",module:S.module,source_sha256:S.source_pin.sha256,source_bytes:6464,dependency_count:38,complete_closure_count:39,protected_files:requirements.destinations.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})),inherited_protected_path_count:94,inherited_requirements_sha256:H.pin(S.R["requirements.json"]).sha256,source_only:true,execution_authorized:false,old_import_compiles:0,old_proof_replays:0};
 historical("compile_source/harness/execution_inputs.json");S.inputs_pin=putj("compile_source/harness/execution_inputs.json",S.execution_inputs);
 S.completed_stages.push("A");return {stage:"A",counts:S.counts,new_checks:S.checks.length,paths:Object.keys(S.mapping).length};
}