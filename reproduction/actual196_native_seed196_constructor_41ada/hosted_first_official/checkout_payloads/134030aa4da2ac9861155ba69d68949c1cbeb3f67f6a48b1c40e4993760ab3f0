function buildData(S,O,R,H){
const cl=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";const pin=p=>H.describe(S.raw[p]);const bound=!!S.currentSourceApiPeer;
const evidence=new Map(S.requiredEvidencePaths.map(([dst,p])=>["/workspace/scratch/41adaf5a294f/"+S.runtime+"/"+dst,p]));
const req=cl(O.requirements);req.compile_preparation_commit=S.sourceCommit;req.source_api_review_pending=!bound;
req.destinations=O.requirements.destinations.filter(r=>!r.path.startsWith("/workspace/scratch/41adaf5a294f/"+S.runtime+"/")).map(cl);
req.contents={};for(const row of req.destinations)req.contents[row.content_key]=cl(O.requirements.contents[row.content_key]);
for(const [path,p] of evidence){const d=pin(p);req.destinations.push({path,sha256:d.sha256,bytes:d.bytes,content_key:d.sha256});req.contents[d.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:d.git_blob,sha256:d.sha256,bytes:d.bytes,owned_preparation_file:p,source_only_marker:p==="compile_source/independent_source_API_review.json"&&!bound};}
req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;req.required_bytes=req.destinations.reduce((a,r)=>a+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((a,r)=>a+r.bytes,0);
req.original_accepted_pair_rows_unchanged=true;req.original_failure_preserved=true;req.original_successful_object=false;req.repair_index=1;
S.requirements=req;S.raw["requirements.json"]=j(req);
const inputs=cl(O.inputs);inputs.source_sha256=S.sourceDescriptor.sha256;inputs.import_inventory_sha256=pin("compile_source/harness/import_inventory.json").sha256;inputs.requirements_sha256=pin("requirements.json").sha256;inputs.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));inputs.source_api_review_pending=!bound;S.inputs=inputs;S.raw["compile_source/harness/execution_inputs.json"]=j(inputs);
const endpoint=cl(O.endpointPlan);endpoint.source_sha256=S.sourceDescriptor.sha256;endpoint.source_bytes=S.sourceDescriptor.bytes;endpoint.source_api_review_sha256=bound?pin("compile_source/independent_source_API_review.json").sha256:null;S.endpointPlan=endpoint;S.raw["compile_source/harness/endpoint_plan.json"]=j(endpoint);
const a=cl(O.acceptanceContracts);a.source_api.required_status=S.sourceApiRequired.status;a.source_api.required_fields=cl(S.sourceApiRequired);a.source_api.required_subject_commit=S.sourceCommit;a.source_api.actual_review=bound?{path:"compile_source/independent_source_API_review.json",sha256:pin("compile_source/independent_source_API_review.json").sha256,bytes:pin("compile_source/independent_source_API_review.json").bytes}:null;a.source_inventory={path:"reference/accepted_source_inventory.json",sha256:pin("reference/accepted_source_inventory.json").sha256,bytes:pin("reference/accepted_source_inventory.json").bytes};
S.acceptanceContracts=a;S.raw["acceptance_contracts.json"]=j(a);
const b=cl(O.dependencyBinding);b.source_commit=S.sourceCommit;b.source_sha256=S.sourceDescriptor.sha256;b.source_bytes=S.sourceDescriptor.bytes;b.source_api_review=a.source_api.actual_review;b.source_api_review_pending=!bound;b.protected_paths=req.required_paths;b.distinct_payloads=req.distinct_payloads;b.original_source_inventory_sha256=pin("reference/accepted_source_inventory.json").sha256;b.runtime_inventory_sha256=pin("compile_source/harness/import_inventory.json").sha256;b.accepted_import_receipt_sha256=pin("accepted_imports.json").sha256;b.repair_index=1;b.original_failure_contract_sha256=pin("original_failure_contract.json").sha256;S.dependencyBinding=b;S.raw["dependency_binding.json"]=j(b);
S.checkoutEntries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
S.currentSourceApiSha=bound?pin("compile_source/independent_source_API_review.json").sha256:null;S.protectedCount=req.required_paths;return S;
}
function treeId(rows,H){
 const records=[...rows].sort((a,b)=>a.sha256.localeCompare(b.sha256)).map(r=>{const name=H.bytes("100644 "+r.sha256+"\0"),id=new Uint8Array(r.git_blob.match(/../g).map(x=>parseInt(x,16))),body=new Uint8Array(name.length+20);body.set(name);body.set(id,name.length);return body;});
 const len=records.reduce((a,x)=>a+x.length,0),header=H.bytes("tree "+len+"\0"),all=new Uint8Array(header.length+len);all.set(header);let offset=header.length;for(const rec of records){all.set(rec,offset);offset+=rec.length;}return H.sha1(all);
}
function buildCheckout(S,O,H){
 const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),pin=p=>H.describe(S.raw[p]),bound=!!S.currentSourceApiPeer;
 const original=treeId(O.checkoutIndex.entries,H);if(original!==O.plan.checkout_payload_tree)throw Error("Original checkout Git tree formula differs");
 S.checkoutTree=treeId(S.checkoutEntries,H);const index=cl(O.checkoutIndex);
 Object.assign(index,{status:bound?"SOURCE_ONLY_GENUINE_REPAIR_SOURCE_API_BOUND":"SOURCE_ONLY_REPAIR_SOURCE_API_PENDING",git_tree:S.checkoutTree,origin_requirements:{sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes},entries:cl(S.checkoutEntries),entry_count:S.checkoutEntries.length,total_payload_bytes:S.checkoutEntries.reduce((a,x)=>a+x.bytes,0),maximum_payload_bytes:Math.max(...S.checkoutEntries.map(x=>x.bytes)),direct_content_rows:S.checkoutEntries.length,direct_content_bytes:S.checkoutEntries.reduce((a,x)=>a+x.bytes,0)});
 S.checkoutIndex=index;S.raw["checkout_payload_index.json"]=j(index);
 const t=cl(O.checkoutContract);t.status=index.status;t.checkout={...t.checkout,direct_git_payloads:index.entry_count,git_tree:S.checkoutTree,index:{path:"checkout_payload_index.json",...pin("checkout_payload_index.json")},max_file_bytes:index.maximum_payload_bytes,total_bytes:index.total_payload_bytes,unique_payloads:index.entry_count};
 const oldRows=new Map(O.requirements.destinations.map(x=>[x.path,x]));const changes=S.requirements.destinations.filter(x=>oldRows.has(x.path)&&JSON.stringify(oldRows.get(x.path))!==JSON.stringify(x));const additions=S.requirements.destinations.filter(x=>!oldRows.has(x.path));
 t.current_records={destinations:S.protectedCount,distinct_payload_locators:S.requirements.distinct_payloads,added_destinations:additions.length};
 t.original_records={destinations:O.requirements.required_paths,distinct_payload_locators:O.requirements.distinct_payloads,changed_records:changes.length,accepted_source_object_rows_unchanged:true,changed_records_are_source_inventory_receipt_and_peer_only:true};
 t.blob_input_contract.original_rows_unchanged=false;t.blob_input_contract.accepted_source_object_rows_unchanged=true;
 t.original_requirements=pin("requirements.json");t.prior_first_compile_requirements=H.describe(O.raw["requirements.json"]);t.original_reviewed_source_commit=S.sourceCommit;t.source_sha256=S.sourceDescriptor.sha256;t.source_bytes=S.sourceDescriptor.bytes;
 t.scope="Seed196Constructor changed-source strict compile after retained original elaboration failure; exactly the same accepted ClauseRules closure";
 t.source_api_review=S.currentSourceApiPeer;t.source_api_review_pending=!bound;t.method_parent_commit="054302d6963df6877ca71094beb49adef984f108";t.method_parent_prefix=O.prefix;t.method_parent_restorer_sha256=O.plan.restorer_sha256;
 t.method_independent_source_review={commit:"82e5922948bd78d870aa21e03e7ac6232e0165d8",path:"reference/original_first_compile_operations_review.json",...pin("reference/original_first_compile_operations_review.json")};
 t.next_gate="Independent changed-source operations review, then Root execution review and separate activation; all actual execution fields remain null";
 t.other_payload_handlers="Byte-identical original stream, ZIP, gzip/base64 dispatch, runtime destination and artifact downloader behavior";
 t.repair_index=1;t.original_failure_contract_sha256=pin("original_failure_contract.json").sha256;t.original_intake_closed=true;t.original_successful_object=false;t.current_original_log_reads=0;t.current_decoder_calls=0;
 S.checkoutContract=t;S.raw["checkout_transport_contract.json"]=j(t);S.changedRequirementRows=changes;S.addedRequirementRows=additions;return S;
}
function buildPrograms(S,O,H){
 const j=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),pin=p=>H.describe(S.raw[p]);
 const bound=!!S.currentSourceApiPeer;
 function derive(path,edits){let value=O.raw[path];const steps=[];for(const e of edits){const count=value.split(e.before).length-1;if(count!==e.count)throw Error(path+": expected "+e.count+" matches, got "+count+" for "+e.reason);value=value.split(e.before).join(e.after);steps.push({...e});}let inverse=value;for(const e of [...steps].reverse()){const n=inverse.split(e.after).length-1;if(n!==e.count)throw Error(path+": inverse "+e.reason+" count "+n);inverse=inverse.split(e.after).join(e.before);}if(inverse!==O.raw[path])throw Error("inverse differs "+path);S.raw[path]=value;S.derivations[path]={schema:"p196-literal-source-derivative-v1",parent_commit:"054302d6963df6877ca71094beb49adef984f108",parent_path:O.prefix+"/"+path,parent: H.describe(O.raw[path]),current:pin(path),operations:steps.length,substitutions:steps.reduce((a,e)=>a+e.count,0),edits:steps,exact_inverse:true,source_only:true,subject_calls:0};return value;}
 const change=(before,after,count,reason)=>({before,after,count,reason});
 derive("compile_source/harness/compile_new_module.py",[
 change(O.plan.accepted_import_receipt_sha256,pin("accepted_imports.json").sha256,1,"current accepted-pair receipt header"),
 change(O.plan.execution_inputs_sha256,pin("compile_source/harness/execution_inputs.json").sha256,1,"current complete input map"),
 change("!=67","!="+S.protectedCount,2,"current protection count including retained failure evidence")
 ]);
 const contract=cl(O.contract);Object.assign(contract,{status:S.statusLabel,source_boundary_commit:S.sourceCommit,source_sha256:S.sourceDescriptor.sha256,source_bytes:S.sourceDescriptor.bytes,source_review_sha256:S.currentSourceApiSha,source_review_status:S.sourceApiRequired.status,harness_sha256:pin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:pin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:pin("compile_source/harness/endpoint_plan.json").sha256,requirements_sha256:pin("requirements.json").sha256,accepted_import_receipt_sha256:pin("accepted_imports.json").sha256,protected_paths:S.protectedCount,prospective_compile_protection_entries:S.protectedCount+1,source_api_review_pending:!bound,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256,original_intake_closed:true,original_successful_object:false});S.contract=contract;S.raw["compile_source/first_compile_contract.json"]=j(contract);
 derive("install_new_source.py",[
 change(O.plan.compile_contract_sha256,pin("compile_source/first_compile_contract.json").sha256,1,"current compile contract"),
 change(O.contract.status,S.statusLabel,1,"changed-source compile boundary"),
 change(O.source_commit,S.sourceCommit,1,"reviewed repaired mathematical source commit"),
 change("PASS_NATIVE_SEED196_CONSTRUCTOR_SOURCE_API",S.sourceApiRequired.status,1,"repair-specific independent source status"),
 change("contract['protected_paths']==67","contract['protected_paths']=="+S.protectedCount,1,"complete current protected map"),
 change(O.plan.source_sha256,S.sourceDescriptor.sha256,1,"exact new source digest")
 ]);
 const guardEvidenceOld="('source_api_review.json', 'compile_source/independent_source_API_review.json')]";
 const guardEvidenceNew="('source_api_review.json', 'compile_source/independent_source_API_review.json'),\n        ('original_failure/failure_verification.json', 'original_failure/failure_verification.json'),\n        ('original_failure/compile_receipt.json', 'original_failure/compile_receipt.json'),\n        ('original_failure/compiler.log', 'original_failure/compiler.log'),\n        ('original_failure/failed_source.lean.txt', 'original_failure/failed_source.lean.txt')]";
 derive("require_actual_dependencies.py",[
 change("14359","14445",2,"both current source-size guards"),
 change("PASS_NATIVE_SEED196_CONSTRUCTOR_SOURCE_API",S.sourceApiRequired.status,1,"repair-specific independent source review"),
 change("== 67","== "+S.protectedCount,4,"declared and restored evidence protection cardinality"),
 change("'protected_paths': 67","'protected_paths': "+S.protectedCount,1,"actual dependency receipt count"),
 change("Exact sixty-seven protected inputs, thirty imports and fresh review","Exact seventy-one protected inputs, thirty imports and repair review",1,"current evidence count message"),
 change(guardEvidenceOld,guardEvidenceNew,1,"retain the four original failure bodies as protected inputs"),
 change("Exactly sixty pair files, two tools and five evidence files","Exactly sixty pair files, two tools and nine evidence files",1,"four additional failure evidence records"),
 change("== 37","== "+S.checkoutEntries.length,3,"exact immutable checkout payload coverage")
 ]);
 derive("restore_inputs.py",[
 change(O.plan.requirements_sha256,pin("requirements.json").sha256,2,"current requirements and checkout-index origin requirements"),
 change(O.plan.checkout_payload_index_sha256,pin("checkout_payload_index.json").sha256,1,"current immutable checkout index"),
 change("CHECKOUT_INDEX_BYTES = "+H.describe(O.raw["checkout_payload_index.json"]).bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1,"exact checkout-index byte guard"),
 change(O.plan.checkout_payload_tree,S.checkoutTree,1,"current exact checkout payload tree"),
 change("== 37","== "+S.checkoutEntries.length,2,"complete current checkout payload set"),
 change("int('67')","int('"+S.protectedCount+"')",3,"current original-byte restoration cardinality"),
 change("== "+O.checkoutIndex.total_payload_bytes+" and","== "+S.checkoutIndex.total_payload_bytes+" and",1,"exact current total checkout bytes")
 ]);
 const p=cl(O.plan);Object.assign(p,{status:S.statusLabel,parent_source_prefix:S.sourcePrefix,compile_preparation_commit:S.sourceCommit,parent_source_inventory_sha256:pin("history/parent_source_inventory.json").sha256,parent_source_files:S.parentInventory.files.length,source_sha256:S.sourceDescriptor.sha256,source_bytes:S.sourceDescriptor.bytes,source_api_review_sha256:S.currentSourceApiSha,source_preparation_review_sha256:S.currentSourceApiSha,source_api_review_pending:!bound,harness_sha256:pin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:pin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:pin("compile_source/harness/endpoint_plan.json").sha256,compile_contract_sha256:pin("compile_source/first_compile_contract.json").sha256,dependency_guard_sha256:pin("require_actual_dependencies.py").sha256,dependency_binding_sha256:pin("dependency_binding.json").sha256,acceptance_contracts_sha256:pin("acceptance_contracts.json").sha256,accepted_import_receipt_sha256:pin("accepted_imports.json").sha256,requirements_sha256:pin("requirements.json").sha256,restorer_sha256:pin("restore_inputs.py").sha256,installer_sha256:pin("install_new_source.py").sha256,protected_paths:S.protectedCount,distinct_payloads:S.requirements.distinct_payloads,prospective_compile_protection_entries:S.protectedCount+1,required_review_status:S.requiredReviewStatus,dispatch_schema:S.dispatchSchema,source_preparation_review_role:"Exact independent source/API review of the changed mathematical source; original failed source retained separately",operations_parent_commit:"054302d6963df6877ca71094beb49adef984f108",operations_parent_review_sha256:pin("reference/original_first_compile_operations_review.json").sha256,accepted_import_source_inventory_sha256:pin("reference/accepted_source_inventory.json").sha256,target_source_unchanged:false,reviewed_repair_source_unchanged:true,checkout_payload_index_sha256:pin("checkout_payload_index.json").sha256,checkout_transport_contract_sha256:pin("checkout_transport_contract.json").sha256,checkout_payload_tree:S.checkoutTree,checkout_payload_count:S.checkoutEntries.length,checkout_payload_bytes:S.checkoutEntries.reduce((a,x)=>a+x.bytes,0),checkout_original_records_unchanged:false,original_accepted_source_object_rows_unchanged:true,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256,original_failed_hosted_source:S.parent,original_successful_object:false,original_intake_closed:true,prior_target_compiler_calls:1,prior_target_accepted_endpoints:0,original_failed_protection_entries:68,unchanged_decoder_source_commit:"8ddeb3199ed889fccf4161c3897347f3b4c3227d",unchanged_decoder_source_sha256:"57d12d4054816caafb13f67f856b6d6b1d842d6b74589b6a39a324c25013abf3",decoder_rebinding_requires_exact_new_job:true});
 p.compile_source_files=O.plan.compile_source_files.map(row=>({path:row.path,sha256:pin("compile_source/"+row.path).sha256,bytes:pin("compile_source/"+row.path).bytes}));S.plan=p;S.raw["plan.json"]=j(p);
 const parentInventoryBefore="plan['parent_source_prefix'] and len(parent_inventory['files']) == 31";
 const parentInventoryAfter="plan['parent_source_prefix'] and len(parent_inventory['files']) == 24";
 const bindingsBefore="'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256']}";
 const bindingsAfter="'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],\n                 'original_failure_contract_sha256': plan['original_failure_contract_sha256']}";
 derive("run_first_compile.py",[
 change(O.plan.status,S.statusLabel,1,"changed-source-only compile scope"),
 change("PLAN_SHA = '"+H.describe(O.raw["plan.json"]).sha256+"'","PLAN_SHA = '"+pin("plan.json").sha256+"'",1,"current plan digest"),
 change("PROTECTED_COUNT = int('67')","PROTECTED_COUNT = int('"+S.protectedCount+"')",1,"current complete protection count"),
 change("dispatch['mode'] == 'FIRST_NEW_TARGET_COMPILE_ONLY'","dispatch['mode'] == '"+S.dispatchMode+"'",1,"changed-source-only dispatch mode"),
 change("review['old_import_compiles'] == review['old_proof_replays'] == 0,","review['old_import_compiles'] == review['old_proof_replays'] == 0 and\n         review['repair_index'] == 1,",1,"independent repair-index gate"),
 change(bindingsBefore,bindingsAfter,1,"explicit original_failure_contract_sha256 dispatch and review consumer"),
 change(parentInventoryBefore,parentInventoryAfter,1,"exact 24-file repaired mathematical source boundary"),
 change("All thirty-one unchanged reviewed constructor source-preparation files","All twenty-four unchanged reviewed constructor repair-source files",1,"reviewed repair inventory message"),
 change("plan['source_sha256'], 14359","plan['source_sha256'], 14445",2,"both postcompile source-size guards"),
 change("def sanitized_environment():",S.failureGuardSource+"def sanitized_environment():",1,"check pinned original failure before any new provider/restoration action"),
 change("    workspace, parent_inventory, provenance = context(package, plan, evidence)","    prior_failure = require_original_failure(package, plan)\n    dump(evidence / 'original_failure_binding.json', prior_failure)\n    workspace, parent_inventory, provenance = context(package, plan, evidence)",1,"require retained original closed-intake failure before context")
 ]);
 S.raw["print_retained_diagnostics.py"]=O.raw["print_retained_diagnostics.py"];S.raw["workflow.yml.draft"]=O.raw["workflow.yml.draft"];
 return S;
}
