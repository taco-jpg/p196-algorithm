function buildMetadata(I,H,gitTreeFromRows){
const C=I.config, D=C.slug+'/first_compile', F={}, clone=x=>JSON.parse(JSON.stringify(x));
function sorted(x){return Array.isArray(x)?x.map(sorted):(x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x)}
const json=x=>JSON.stringify(sorted(x),null,2)+'\n';
function put(p,x){F[p]=typeof x==='string'?x:json(x);return H.identity(F[p])}
const pin=p=>H.identity(F[p]), descriptor=p=>({path:p,sha256:pin(p).sha256,bytes:pin(p).bytes});
const donor=p=>JSON.parse(I.donor[p]);
const rename=s=>s.split('native_signed_capture_semantics').join(C.slug).split('native-signed-capture-semantics').join(C.dash).split('NativeSignedCaptureSemantics').join(C.name).split('NATIVE_SIGNED_CAPTURE_SEMANTICS').join(C.upper);
const from=p=>JSON.parse(rename(I.donor[p]));
put('compile_source/'+C.name+'.lean.txt',I.source);
put('compile_source/independent_source_API_review.json',I.source_api);
put('reference/root_source_api_adoption.json',I.source_api);
put('reference/pool_source/import_inventory.json',I.historical_inventory);
put('reference/root_actual_dependency_binding.json',I.actual_binding);
put('reference/root_actual_import_inventory.json',I.actual_inventory);
put('reference/prepared_import_restore_inputs.json',I.prepared_imports);
put('reference/lookup_source_inventory.json',I.donor['reference/signed_source/reference/lookup/import_inventory.json']);
for(const [p,raw] of Object.entries(I.donor)) if(p.startsWith('reference/lookup_strict/')||p.startsWith('reference/lookup_full/'))put(p,raw);
for(const p of ['helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py'])put(p,I.donor[p]);
const prepared=JSON.parse(I.prepared_imports), hist=JSON.parse(I.historical_inventory), actual=JSON.parse(I.actual_inventory);
const modules=clone(actual.modules).sort((a,b)=>a.module.localeCompare(b.module)), aliases=[];
for(const row of modules){
 const src='anchored_successor_normalization/native/lean/'+row.module.replaceAll('.','/')+'.lean',obj=src.slice(0,-5)+'.olean';
 if(row.source!==src||row.object!==obj) aliases.push({module:row.module,source_from:row.source,source_to:src,source_sha256:row.source_sha256,object_from:row.object,object_to:obj,object_sha256:row.object_sha256});
 row.source=src;row.object=obj;
}
const pairs=Object.fromEntries(modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
const gate=from('lookup_full_gate.json');
gate.schema='p196-'+C.dash+'-lookup-full-activation-gate-v1';gate.required_dependencies_after_acceptance=C.accepted;gate.target_closure=C.closure;put('lookup_full_gate.json',gate);
const inv=from('compile_source/harness/import_inventory.json');
Object.assign(inv,{accepted_dependencies_at_source_freeze:31,accepted_dependency_modules:C.accepted,required_dependency_modules:C.accepted,prospective_total_module_closure:C.closure,status:'ALL_32_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED',source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_inventory_sha256:pin('reference/pool_source/import_inventory.json').sha256,modules,direct_p196_imports:actual.direct_p196_imports,source_path_aliases:aliases,actual_root_inventory_sha256:pin('reference/root_actual_import_inventory.json').sha256,actual_root_dependency_binding_sha256:pin('reference/root_actual_dependency_binding.json').sha256});
put('compile_source/harness/import_inventory.json',inv);
const ip=prepared.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})).sort((a,b)=>a.path.localeCompare(b.path));
const imports=from('accepted_imports.json');
Object.assign(imports,{accepted_dependency_modules:C.accepted,required_dependency_modules:C.accepted,target_closure_modules:C.closure,protected_files:ip});
put('accepted_imports.json',imports);
put('data/known_required_pairs.json',{schema:'p196-'+C.dash+'-known-required-pairs-v1',source_commit:C.source_commit,actual_inventory:descriptor('reference/root_actual_import_inventory.json'),modules,accepted_module_pins:pairs,pairs:C.accepted,source_path_aliases:aliases,source_only:true,subject_calls:0});
const donorReq=donor('requirements.json'), runtimeArtifacts=donorReq.artifacts.filter(x=>x.artifact_id===17786433755||x.artifact_id===17789011542);
put('data/runtime_descriptors.json',{schema:'p196-'+C.dash+'-runtime-descriptors-v1',artifacts:runtimeArtifacts,runtime:clone(prepared.runtime),original_import_locators:descriptor('reference/prepared_import_restore_inputs.json'),runtime_restoration_calls:0,source_only:true});
const contracts=from('acceptance_contracts.json');
delete contracts.numeric_full;delete contracts.numeric_primary;
Object.assign(contracts,{status:'BOUND_EXACT_LOOKUP_FULL_EVIDENCE',
source_api:{historical_accepted:31,historical_pending:1,required_sha256:C.source_api.sha256,required_status:'PASS_'+C.upper+'_SOURCE_API',required_subject_commit:C.source_commit,total_closure:C.closure,total_imports:C.accepted},
source_inventory:descriptor('reference/pool_source/import_inventory.json'),root_source_adoption:descriptor('reference/root_source_api_adoption.json'),
lookup_source_inventory:descriptor('reference/lookup_source_inventory.json'),known_pair_inventory:descriptor('data/known_required_pairs.json'),runtime_descriptors:descriptor('data/runtime_descriptors.json'),
root_actual_dependency_binding:descriptor('reference/root_actual_dependency_binding.json'),root_actual_import_inventory:descriptor('reference/root_actual_import_inventory.json'),prepared_import_restore_inputs:descriptor('reference/prepared_import_restore_inputs.json')});
const evidence=[
['accepted_imports.json','accepted_imports.json'],
['reference/pool_source/import_inventory.json','accepted_dependencies/source_import_inventory.json'],
['compile_source/independent_source_API_review.json','source_api_review.json'],
['reference/root_source_api_adoption.json','accepted_dependencies/root_source_api_adoption.json'],
['reference/lookup_source_inventory.json','accepted_dependencies/lookup_source_import_inventory.json'],
['reference/lookup_strict/root_strict_adoption.json','accepted_dependencies/lookup_strict_root.json'],
['reference/lookup_strict/compile_receipt.json','accepted_dependencies/lookup_strict_compile_receipt.json'],
['reference/lookup_strict/compiled_only_report.json','accepted_dependencies/lookup_strict_compiled_report.json'],
['data/known_required_pairs.json','accepted_dependencies/known_required_pairs.json'],
['data/runtime_descriptors.json','accepted_dependencies/runtime_descriptors.json'],
['lookup_full_gate.json','accepted_dependencies/lookup_full_gate.json'],
...['root_full_acceptance','primary','official_receipt','invocation_receipt','official_report','independent_full_review'].map(x=>['reference/lookup_full/'+x+'.json','accepted_dependencies/lookup_full_'+x+'.json']),
['reference/root_actual_dependency_binding.json','accepted_dependencies/root_actual_dependency_binding.json'],
['reference/root_actual_import_inventory.json','accepted_dependencies/root_actual_import_inventory.json'],
['reference/prepared_import_restore_inputs.json','accepted_dependencies/prepared_import_restore_inputs.json']
];
contracts.evidence_aliases=evidence.map(([p,w])=>({package_path:p,workspace_relative:D+'/'+w,sha256:pin(p).sha256,bytes:pin(p).bytes}));
put('acceptance_contracts.json',contracts);
const destinations=clone(prepared.destinations), contents=clone(prepared.contents);
for(const row of donorReq.destinations)if(donorReq.contents[row.content_key].kind==='runtime_manifest_field'){destinations.push(clone(row));contents[row.content_key]=clone(donorReq.contents[row.content_key]);}
for(const a of contracts.evidence_aliases){
 const loc={kind:'git_blob',repository:C.repository,blob:pin(a.package_path).git_blob,sha256:a.sha256,bytes:a.bytes,origin:'EXACT_OWNED_SOURCE_METADATA',destination:a.workspace_relative};
 destinations.push({path:C.root+'/'+a.workspace_relative,sha256:a.sha256,bytes:a.bytes,content_key:a.sha256});
 if(contents[a.sha256]===undefined)contents[a.sha256]=loc;
}
destinations.sort((a,b)=>a.path.localeCompare(b.path));
const protectedPaths=destinations.length,distinctPayloads=Object.keys(contents).length;
const requirements=from('requirements.json');
Object.assign(requirements,{accepted_dependencies:C.accepted,required_dependencies:C.accepted,target_closure:C.closure,compile_preparation_commit:C.source_commit,artifacts:runtimeArtifacts,runtime:clone(prepared.runtime),contents,destinations,distinct_payloads:distinctPayloads,required_paths:protectedPaths,required_bytes:destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0),new_runtime_destination:C.root+'/'+D+'/hosted_runtime',prepared_import_scope:descriptor('reference/prepared_import_restore_inputs.json'),prepared_import_rows_unchanged:64});
put('requirements.json',requirements);
const binding=from('dependency_binding.json');
Object.assign(binding,{accepted_dependencies:C.accepted,required_dependencies:C.accepted,target_closure:C.closure,source_commit:C.source_commit,source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_api_review:descriptor('compile_source/independent_source_API_review.json'),source_path_aliases:aliases,status:'FROZEN_EXACT_LOOKUP_FULL_IMPORTS',accepted_module_pins:pairs,artifact_ids:runtimeArtifacts.map(x=>x.artifact_id),protected_paths:protectedPaths,distinct_payloads:distinctPayloads,original_source_inventory_sha256:pin('reference/pool_source/import_inventory.json').sha256,runtime_inventory_sha256:pin('compile_source/harness/import_inventory.json').sha256,accepted_import_receipt_sha256:pin('accepted_imports.json').sha256,lookup_full_gate_sha256:pin('lookup_full_gate.json').sha256,root_actual_binding_sha256:pin('reference/root_actual_dependency_binding.json').sha256,root_actual_inventory_sha256:pin('reference/root_actual_import_inventory.json').sha256,prepared_import_scope_sha256:pin('reference/prepared_import_restore_inputs.json').sha256});
put('dependency_binding.json',binding);
const endpoints=from('compile_source/harness/endpoint_plan.json');
Object.assign(endpoints,{accepted_dependencies_at_source_freeze:31,complete_closure_count:C.closure,dependencies:modules.map(r=>r.module),dependency_count:C.accepted,endpoint_count:C.endpoints.length,endpoints:C.endpoints,source_api_review_sha256:C.source_api.sha256,source_sha256:C.source.sha256,source_bytes:C.source.bytes});
put('compile_source/harness/endpoint_plan.json',endpoints);
const inputs=from('compile_source/harness/execution_inputs.json');
Object.assign(inputs,{accepted_dependencies_at_source_freeze:31,accepted_dependency_modules:C.accepted,complete_closure_count:C.closure,dependency_count:C.accepted,import_inventory_sha256:pin('compile_source/harness/import_inventory.json').sha256,protected_files:destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),requirements_sha256:pin('requirements.json').sha256,source_sha256:C.source.sha256});
put('compile_source/harness/execution_inputs.json',inputs);
const entries=Object.values(contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
const checkoutTree=gitTreeFromRows(entries.map(x=>({path:x.sha256,...x})),H);
const index=from('checkout_payload_index.json');
Object.assign(index,{entries,entry_count:entries.length,git_tree:checkoutTree,total_payload_bytes:entries.reduce((n,x)=>n+x.bytes,0),maximum_payload_bytes:Math.max(...entries.map(x=>x.bytes)),origin_requirements:pin('requirements.json')});
put('checkout_payload_index.json',index);
const originalFiles=JSON.parse(I.source_manifest).files.map(x=>({path:x.path,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
originalFiles.push({path:'source_manifest.json',...H.identity(I.source_manifest)},{path:'review_request.json',...H.identity(I.source_request)});
originalFiles.sort((a,b)=>a.path.localeCompare(b.path));
put('history/parent_source_inventory.json',{schema:'p196-source-preparation-exact-published-inventory-v1',commit:C.source_commit,prefix:C.source_prefix,files:originalFiles,source_only:true});
return {F,counts:{accepted:C.accepted,closure:C.closure,imports:prepared.destinations.length,protectedPaths,distinctPayloads,compileProtections:protectedPaths+1,checkoutCount:entries.length,checkoutBytes:index.total_payload_bytes,checkoutMaximum:index.maximum_payload_bytes,checkoutTree,parentSourceFiles:originalFiles.length},aliases,originalFiles};
}
return buildMetadata;
