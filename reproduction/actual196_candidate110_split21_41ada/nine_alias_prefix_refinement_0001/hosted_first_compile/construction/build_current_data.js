function buildNineAliasData(d,I,base,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+'\n',files={};
 const old=I.donor_config.data, src=I.source.pin, peer=I.peer_API, root=I.Root_readiness;
 const C={schema:'p196.nine_alias.first_compile.inert_operations.v1',name:'NineAliasPrefixRefinement0001',
 module:base.module,namespace:base.namespace,source_commit:base.source_commit,source_tree:base.source_tree,
 source_prefix:base.source_prefix,source:src,package:base.operations_prefix,
 runtime:'nine_alias_prefix_refinement_0001/first_compile',
 staging:'/tmp/p196_nine_alias_prefix_refinement_0001_first_compile_staging',
 branch:'research/41ada-nine-alias-prefix-refinement-0001-first-compile',
 workflow_path:'.github/workflows/research-41ada-nine-alias-prefix-refinement-0001-first-compile.yml',
 Root_commit:'120d1c6eaa65b78bd66aeffbd90fbf75b7c360b6',Root_tree:'8d1be69a1c3fd2e3cece0b115b9a6949e3c6b369',
 Root:root.pin,Root_API_status:root.data.status,Root_API_schema:root.data.schema,
 peer_commit:base.peer_API_commit,peer:peer.pin,source_API_status:peer.data.status,source_API_schema:peer.data.schema,
 source_API_roles:{authority_count:2,aliases_one_exact_record:false,roles:['original_independent_source_API','current_Root_prerequisite_readiness']},
 source_parent_files:13,parent_source_files:13,endpoints:root.data.endpoints.map(x=>x.split('.').at(-1)),
 qualified_endpoints:clone(root.data.endpoints),direct_imports:clone(root.data.direct_imports),
 accepted_base_dependencies:13,accepted_dependencies:15,required_dependencies:15,pending_dependencies:0,target_closure:16,
 prospective_imports:15,prospective_target_closure:16,physical_import_paths:30,
 Prefix_FULL_commit:base.Prefix_FULL_commit,Adaptive_FULL_commit:base.Adaptive_FULL_commit,
 limits:clone(base.resources),operations_status:'PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET',
 compile_status:'PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_FIRST_COMPILE_SOURCE',
 decoder_status:'PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE',
 decoder_function:'decodeNineAliasPrefixRefinement0001OwnedCompileAndOfficialDiagnostics',
 protocol:'p196-nine-alias-prefix-refinement-0001-owned-original-compile-official-stdout-v1',
 requirements_status:'BOUND_EXACT_ACCEPTED_CORE_PREFIX_AND_ADAPTIVE_FULL_INPUTS',
 dependency_binding_status:'BOUND_ACCEPTED_CORE_PREFIX_AND_ADAPTIVE_FULL_IMPORTS',
 plan_status:'BOUND_15_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION',
 donor_commit:'77cca0c9a90e27b98d7bdcf8e48be63537b7be04',donor_package:old.package,
 donor_peer_commit:'50d7f5dacbe2fe6e580c78730e4699ed268dafb6',
 donor_FULL_commit:base.Adaptive_FULL_commit,source_status:'UNCOMPILED',
 current_target_prior_attempts:0,material_source_edits:0,subject_calls:0,old_validator_replays:0,
 activation_calls:0,ref_mutations:0,P196:'UNRESOLVED',
 actual:{source_commit:null,run_id:null,job_id:null,object:null,compile_receipt:null,kernel_receipt:null,axiom_receipt:null}};
 const pairs=[[old.package,C.package],[old.source_prefix,C.source_prefix],[old.workflow_path,C.workflow_path],
 [old.branch,C.branch],[old.runtime,C.runtime],[old.staging,C.staging],[old.protocol,C.protocol],
 [old.decoder_function,C.decoder_function],[old.operations_status,C.operations_status],
 [old.compile_status,C.compile_status],[old.decoder_status,C.decoder_status],[old.module,C.module],
 [old.namespace,C.namespace],[old.name,C.name],['p196-adaptive-third-prefix-register-0001','p196-nine-alias-prefix-refinement-0001'],
 [old.source_commit,C.source_commit],[old.source_tree,C.source_tree],
 [old.source.sha256,C.source.sha256],[old.source.git_blob,C.source.git_blob],
 [old.Root_commit,C.Root_commit]];
 const replacements=pairs.filter(([a,b],i)=>a!==b&&pairs.findIndex(x=>x[0]===a)===i);
 const mapString=x=>replacements.reduce((s,[a,b])=>s.split(a).join(b),x);
 const rename=x=>typeof x==='string'?mapString(x):Array.isArray(x)?x.map(rename):x&&typeof x==='object'?Object.fromEntries(Object.entries(x).map(([a,b])=>[mapString(a),rename(b)])):x;
 const alias=(p,r)=>{files[p]={pin:clone(r.pin),existing:true};if(typeof r.raw==='string')files[p].raw=r.raw;};
 const add=(p,raw)=>{files[p]={raw,pin:H.pinText(raw),existing:false};return files[p].pin;};
 const json=(p,x)=>add(p,J(x)), desc=p=>({path:p,bytes:files[p].pin.bytes,sha256:files[p].pin.sha256});
 const keep=['download_bootstrap_artifacts.py','restore_runtime_portable.py','helpers/download_bootstrap_artifacts.py',
 'helpers/restore_runtime_portable.py','reference/current_custody_inventory.json','reference/native_cnf_verification.json',
 'reference/native_cnf_canonical_summary.json','reference/PersistentPrefix_FULL_acceptance.json',
 'reference/PersistentPrefix_source.lean','reference/PersistentPrefix_object.olean'];
 keep.forEach(p=>alias(p,d[p]));
 alias('compile_source/'+C.name+'.lean.txt',I.source);
 alias('compile_source/independent_source_API_review.json',peer);
 alias('reference/current_Root_source_API_review.json',root);
 alias('reference/original_Root_source_API_review.json',I.Root_API);
 alias('reference/current_prerequisite_readiness.json',I.readiness);
 alias('reference/current_thirty_module_inventory.json',I.inventory30);
 alias('reference/AdaptiveThird_FULL_acceptance.json',I.Adaptive_FULL);
 const af=I.Adaptive_FULL.data, adaptiveSource={bytes:af.source_bytes,sha256:af.source_sha256,git_blob:af.source_git_blob},
 adaptiveObject={bytes:af.object_bytes,sha256:af.object_sha256,git_blob:af.object_git_blob};
 alias('reference/AdaptiveThird_source.lean',{pin:adaptiveSource});
 alias('reference/AdaptiveThird_object.olean',{pin:adaptiveObject});
 alias('reference/donor_operations_review.json',I.donor_ops);
 alias('reference/donor_decoder_review.json',I.donor_decoder);
 for(const[p,r]of Object.entries(I.source_files))alias('prepared_source/'+p,r);
 json('history/parent_source_inventory.json',I.parent_inventory);
 const oldInventory=d['reference/accepted_source_inventory.json'].data;
 const imports=clone(oldInventory.modules);
 const native='anchored_successor_normalization/native/lean/';
 const adaptiveRow={module:af.module,direct_p196_imports:['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'],
 source:native+af.module.replaceAll('.','/')+'.lean',object:native+af.module.replaceAll('.','/')+'.olean',
 source_bytes:adaptiveSource.bytes,source_sha256:adaptiveSource.sha256,source_git_blob:adaptiveSource.git_blob,
 object_bytes:adaptiveObject.bytes,object_sha256:adaptiveObject.sha256,object_git_blob:adaptiveObject.git_blob};
 imports.push(adaptiveRow);
 const inventory={schema:'p196-nine-alias-prefix-refinement-0001-import-inventory-v1',status:'ACCEPTED_DEPENDENCIES_SOURCE_ONLY_TARGET',
 module:C.module,source_sha256:src.sha256,source_bytes:src.bytes,direct_p196_imports:C.direct_imports,
 accepted_import_module_count:15,pending_import_module_count:0,target_closure_module_count:16,modules:imports,
 origin:'Thirteen accepted Core pairs and the current accepted Prefix7545 and Adaptive12036 pairs.',
 source_recompiles:0,old_import_replays:0,donor_source_inventory:d['reference/accepted_source_inventory.json'].pin,
 source_review_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,target_source_commit:C.source_commit,
 current_Root_readiness:root.pin,source_unchanged:true,material_source_edits:0,
 historical_pending_labels_preserved_in_original_reviews:true,
 Prefix_FULL_acceptance:{commit:C.Prefix_FULL_commit,record:I.Prefix_FULL.pin},
 Adaptive_FULL_acceptance:{commit:C.Adaptive_FULL_commit,record:I.Adaptive_FULL.pin}};
 json('reference/accepted_source_inventory.json',inventory);
 const inv=rename(clone(d['compile_source/harness/import_inventory.json'].data));
 Object.assign(inv,{source_bytes:src.bytes,source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,
 accepted_dependency_modules:15,prospective_total_module_closure:16,required_dependency_modules:15,pending_full_dependency_modules:0,
 direct_p196_imports:C.direct_imports,modules:imports});json('compile_source/harness/import_inventory.json',inv);
 const ROOT='/workspace/scratch/41adaf5a294f/';
 const acceptedFiles=imports.flatMap(r=>['source','object'].map(role=>({path:ROOT+r[role],bytes:r[role+'_bytes'],sha256:r[role+'_sha256']})));
 json('accepted_imports.json',{schema:'p196-nine-alias-prefix-refinement-0001-accepted-imports-v1',
 status:'FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS',accepted_dependency_modules:15,target_closure_modules:16,
 source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,protected_files:acceptedFiles,
 compiler_calls:0,old_proof_replays:0});
 const ep=rename(clone(d['compile_source/harness/endpoint_plan.json'].data));
 Object.assign(ep,{source:src,source_sha256:src.sha256,source_bytes:src.bytes,endpoint_count:5,
 endpoints:C.qualified_endpoints.map((q,i)=>({name:C.endpoints[i],qualified_name:q,compiled:false,official_audited:false}))});
 json('compile_source/harness/endpoint_plan.json',ep);
 const evidence=[['accepted_imports.json','accepted_imports.json'],
 ['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],
 ['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],
 ['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],
 ['source_api_review.json','compile_source/independent_source_API_review.json'],
 ['source_Root_API_review.json','reference/current_Root_source_API_review.json'],
 ['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt'],
 ['accepted_dependencies/PersistentPrefix_FULL_acceptance.json','reference/PersistentPrefix_FULL_acceptance.json'],
 ['accepted_dependencies/AdaptiveThird_FULL_acceptance.json','reference/AdaptiveThird_FULL_acceptance.json']];
 const oldReq=d['requirements.json'].data, req=rename(clone(oldReq)),contents={},destinations=[];
 const retainPaths=new Set([...d['accepted_imports.json'].data.protected_files.map(r=>r.path),
 ROOT+'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean',
 ROOT+'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker']);
 for(const row of oldReq.destinations)if(retainPaths.has(row.path)){destinations.push(clone(row));contents[row.content_key]=clone(oldReq.contents[row.content_key]);}
 const addInput=(path,pin,locator)=>{destinations.push({path,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256});
 contents[pin.sha256]=locator;};
 for(const role of ['source','object']){const pin=role==='source'?adaptiveSource:adaptiveObject;
 addInput(ROOT+adaptiveRow[role],pin,{kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,
 sha256:pin.sha256,origin:'GENUINE_CURRENT_ADAPTIVE_FULL_SOURCE_OBJECT',commit:C.Adaptive_FULL_commit});}
 for(const[relative,p]of evidence){const pin=files[p].pin;addInput(ROOT+C.runtime+'/'+relative,pin,
 {kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,
 origin:'EXACT_CURRENT_SOURCE_API_OR_ACCEPTED_DEPENDENCY_EVIDENCE',package_path:p});}
 Object.assign(req,{status:C.requirements_status,accepted_dependencies:15,target_closure:16,
 contents,destinations,required_paths:destinations.length,distinct_payloads:Object.keys(contents).length,
 required_bytes:destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0),
 replaced_target_specific_evidence_count:9,exact_13_accepted_import_pairs:true,additional_FULL_dependency_pairs:2,
 current_target_source_and_Root_API_protected:true,source_api_review_pending:false});
 json('requirements.json',req);
 C.restoration_paths=destinations.length;C.distinct_payloads=Object.keys(contents).length;
 C.compile_protections=C.restoration_paths+1;C.official_protections=C.restoration_paths+23;
 const ex=rename(clone(d['compile_source/harness/execution_inputs.json'].data));
 Object.assign(ex,{source_bytes:src.bytes,dependency_count:15,complete_closure_count:16,
 import_inventory_sha256:files['compile_source/harness/import_inventory.json'].pin.sha256,
 requirements_sha256:files['requirements.json'].pin.sha256,protected_files:destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 json('compile_source/harness/execution_inputs.json',ex);
 const entries=Object.values(contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)),tb=[];
 for(const r of entries){tb.push(...H.utf8Bytes('100644 '+r.sha256+'\0'),...r.git_blob.match(/../g).map(x=>parseInt(x,16)));
 const found=Object.values(files).find(f=>f.pin.git_blob===r.git_blob);alias('checkout_payloads/'+r.sha256,found||{pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}});}
 const tree=H.sha1Bytes([...H.utf8Bytes('tree '+tb.length+'\0'),...tb]),ix=rename(clone(d['checkout_payload_index.json'].data));
 Object.assign(ix,{git_tree:tree,origin_requirements:desc('requirements.json'),entries,entry_count:entries.length,
 total_payload_bytes:entries.reduce((n,r)=>n+r.bytes,0),maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),
 direct_content_rows:entries.length,requirements_sha256:files['requirements.json'].pin.sha256});
 ix.direct_content_bytes=ix.total_payload_bytes;json('checkout_payload_index.json',ix);
 const tr=rename(clone(d['checkout_transport_contract.json'].data));
 Object.assign(tr,{scope:'One new target compile, one same-produced-object kernel replay, one fresh ordered five-endpoint audit.',
 accepted_dependency_modules:15,complete_target_closure:16,source_bytes:src.bytes,
 checkout:{relative_directory:'checkout_payloads',git_tree:tree,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,
 maximum_payload_bytes:ix.maximum_payload_bytes,index:desc('checkout_payload_index.json')},
 donor:{commit:C.donor_commit,requirements:d['requirements.json'].pin,checkout:d['checkout_payload_index.json'].pin,
 accepted_pair_paths_unchanged:28,tool_paths_unchanged:2,additional_FULL_pair_paths:2},
 current_records:{paths:C.restoration_paths,payloads:C.distinct_payloads,payload_count_meaning:'Distinct content bodies',
 prospective_compile_protection_entries:C.compile_protections,prospective_official_protection_entries:C.official_protections},
 requirements:{path:'requirements.json',...files['requirements.json'].pin}});json('checkout_transport_contract.json',tr);
 const shape=rename(clone(d['expected_official_protection_shape.json'].data));
 Object.assign(shape,{original_fixed_files:ex.protected_files,original_fixed_paths:ex.protected_files.map(r=>r.path),
 original_fixed_count:C.restoration_paths,expected_complete_count:C.official_protections});json('expected_official_protection_shape.json',shape);
 const select=(x,keys)=>Object.fromEntries(keys.map(a=>{if(!(a in x))throw Error('Missing actual selector '+a);return[a,x[a]];}));
 const co=clone(d['acceptance_contracts.json'].data);co.schema='p196-nine-alias-prefix-refinement-0001-acceptance-contracts-v1';
 co.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,target_selector:'$',
 actual_review:desc('compile_source/independent_source_API_review.json'),required_fields:select(peer.data,
 ['schema','status','module','namespace','source_commit','source','source_status','compiled','full_kernel_acceptance','ordered_endpoints','P196'])};
 co.Root_source_api={accepted_commit:C.Root_commit,actual_review:desc('reference/current_Root_source_API_review.json'),
 required_fields:select(root.data,['schema','status','module','namespace','source_commit','source','source_status','accepted_imports',
 'pending_full_imports','total_closure','physical_source_object_paths','direct_imports','endpoints','endpoint_count','source_unchanged',
 'source_API_Root_commit','source_API_Root_sha256','source_API_peer_commit','source_API_peer_sha256',
 'Prefix_FULL_commit','Prefix_FULL_sha256','Prefix_source_sha256','Prefix_object_sha256','Adaptive_FULL_commit',
 'Adaptive_FULL_sha256','Adaptive_source_sha256','Adaptive_object_sha256','target_compiled','target_full_kernel_acceptance',
 'full_kernel_acceptance','P196'])};
 co.source_inventory=desc('reference/accepted_source_inventory.json');
 co.single_source_API_authority={authority_count:2,aliases_one_exact_record:false,second_reviewer_claimed:true};
 co.Adaptive_FULL={accepted_commit:C.Adaptive_FULL_commit,actual_review:desc('reference/AdaptiveThird_FULL_acceptance.json'),
 source:adaptiveSource,object:adaptiveObject,accepted_row:adaptiveRow,required_fields:select(af,
 ['schema','status','module','source_preparation_commit','source_bytes','source_sha256','source_git_blob',
 'object_bytes','object_sha256','object_git_blob','actual','accepted_imports','total_closure','endpoint_count',
 'endpoints','ordered_axioms','new_target_compilations','same_object_kernel_replays','fresh_imported_axiom_audits',
 'fresh_endpoint_audits','accepted_import_compiles','source_recompiles','old_proof_replays','original_requests',
 'decoder_invocations','archive_requests','original_and_decoder_permanently_closed','full_kernel_acceptance'])};
 json('acceptance_contracts.json',co);
 const dep=rename(clone(d['dependency_binding.json'].data));
 Object.assign(dep,{status:C.dependency_binding_status,source_bytes:src.bytes,source_api_review:desc('compile_source/independent_source_API_review.json'),
 Root_source_api_review:desc('reference/current_Root_source_API_review.json'),Root_source_API_commit:C.Root_commit,
 accepted_dependencies:15,target_closure:16,protected_paths:C.restoration_paths,distinct_payloads:C.distinct_payloads,
 original_source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,
 runtime_inventory_sha256:files['compile_source/harness/import_inventory.json'].pin.sha256,
 accepted_import_receipt_sha256:files['accepted_imports.json'].pin.sha256,
 source_API_authority_count:2,source_API_roles_alias:false,
 accepted_module_pins:Object.fromEntries(imports.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),
 Adaptive_FULL_review:desc('reference/AdaptiveThird_FULL_acceptance.json'),Adaptive_FULL_commit:C.Adaptive_FULL_commit});
 json('dependency_binding.json',dep);
 C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree};
 C.source_API={commit:C.peer_commit,record:peer.pin,selector:'$',retained_checks:157,retained_observations:16,replayed:0};
 C.Root_source_API={commit:C.Root_commit,record:root.pin,selector:'$',current_readiness_checks:55,retained_original_Root_checks:42,replayed:0};
 C.reviewed_donor={commit:C.donor_commit,prefix:C.donor_package,manifest:I.donor_manifest.pin,peer_commit:C.donor_peer_commit,
 operations:I.donor_ops.pin,decoder:I.donor_decoder.pin,retained_current_checks:1530,replayed:0,
 actual_FULL:{commit:C.Adaptive_FULL_commit,record:I.Adaptive_FULL.pin}};
 json('inputs/first_compile_prerequisites.json',{schema:'p196.nine_alias.first_compile_prerequisites.v1',
 source_commit:C.source_commit,source:src,source_API:C.source_API,Root_readiness:C.Root_source_API,
 accepted_dependencies:15,target_closure:16,Prefix_FULL:{commit:C.Prefix_FULL_commit,record:I.Prefix_FULL.pin},
 Adaptive_FULL:{commit:C.Adaptive_FULL_commit,record:I.Adaptive_FULL.pin},pending_dependencies:0,
 accepted_source_inventory:desc('reference/accepted_source_inventory.json'),actual:C.actual,source_status:'UNCOMPILED',
 source_only:true,old_checks_replayed:0});
 return{files,config:C,old_config:old,replacements,derivations:{},parent:I.parent_inventory,source_evidence:evidence,imports,adaptiveRow};
}