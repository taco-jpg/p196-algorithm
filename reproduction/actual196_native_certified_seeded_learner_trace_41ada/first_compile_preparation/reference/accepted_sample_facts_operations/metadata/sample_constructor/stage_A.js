function(F,H,make,inputs,provider) {
 const clone=x=>JSON.parse(JSON.stringify(x)),old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]);
 const C={repository:"taco-jpg/p196-algorithm",root:"/workspace/scratch/41adaf5a294f",
 donor_commit:"fd67cd7b0e969c796da191bd3095a8bd0e65d865",donor_tree:"e955fc04687a341b811f0528d3ba8448666ffb8f",donor_prefix:F.prefix,
 source_commit:"3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10",source_tree:"22845320aa35ceead5908e90f456d7c243127f83",
 source_prefix:"reproduction/actual196_native_sample_unit_continuation_41ada/source_preparation",
 source_API_commit:"ff3ac5797d1eb318e592cf1ffc0b187359e1b164",
 Root_API_commit:"b8cb71df8c98f9fca71e2374135f8df5243e4b9c",Root_API_tree:"90eccd7898ceec30f5bb18dca43cf5281aa42a95",
 prefix:"reproduction/actual196_native_sample_unit_continuation_41ada/hosted_first_compile",
 runtime:"native_sample_unit_continuation/first_compile",
 branch:"research/41ada-native-sample-unit-continuation-first-compile",
 workflow:".github/workflows/research-41ada-native-sample-unit-continuation-first-compile.yml",
 module:"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation",
 namespace:"Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation",short:"NativeSampleUnitContinuation"};
 const S={schema:"p196-sample-unit-operations-source-construction-v1",constants:C,mapping:clone(F.mapping),baseline_mapping:clone(F.mapping),bodies:{},known_git_blobs:Object.values(F.mapping).map(p=>p.git_blob),changes:[],derivations:[],checks:[],failures:[],input_pins:{},completed_stages:[],constructor_data_invocations:1,source_only:true,preparation_complete:false,execution_authorized:false,compiler_calls:0,proof_calls:0,original_calls:0,decoder_invocations:0,old_validator_invocations:0,old_checks_replayed:0,activation_calls:0,ref_mutations:0,P196:"UNRESOLVED"};
 const {alias,put,json,check,need}=make(S,F,H);
 for(const[name,input]of Object.entries(inputs)){S.input_pins[name]=clone(input.pin);S.bodies[input.pin.git_blob]=input.raw;S.known_git_blobs.push(input.pin.git_blob);}
 const I=JSON.parse(inputs.Sample_inventory.raw),A=JSON.parse(inputs.Sample_peer.raw),R=JSON.parse(inputs.Sample_Root_API.raw),M=JSON.parse(inputs.Sample_manifest.raw),P=JSON.parse(inputs.Sample_proof_API.raw);
 S.modules=clone(I.modules);S.direct=clone(I.direct_p196_imports);S.endpoints=A.ordered_endpoints.slice();
 S.naming_pairs=[["NativeFiniteTraceLabelAgreement","NativeSampleUnitContinuation"],["native_finite_trace_label_agreement","native_sample_unit_continuation"],["native-finite-trace-label-agreement","native-sample-unit-continuation"],["native-finite-trace-label","native-sample-unit-continuation"],["NATIVE_FINITE_TRACE_LABEL_AGREEMENT","NATIVE_SAMPLE_UNIT_CONTINUATION"],["FINITE_TRACE_LABEL","SAMPLE_UNIT"],["FINITE_TRACE_IMPORT","SAMPLE_UNIT_IMPORT"],["finite-trace-label","sample-unit-continuation"]];
 S.source_pin=alias("compile_source/NativeSampleUnitContinuation.lean.txt",inputs.Sample_source.pin);
 S.api_pin=alias("compile_source/independent_source_API_review.json",inputs.Sample_peer.pin);
 S.Root_API_pin=alias("reference/current_source_Root_API_adoption.json",inputs.Sample_Root_API.pin);
 S.inventory_pin=alias("compile_source/harness/import_inventory.json",inputs.Sample_inventory.pin);
 alias("reference/current_source_proof_API.json",inputs.Sample_proof_API.pin);
 alias("reference/current_source_review_request.json",inputs.Sample_source_request.pin);
 alias("reference/current_source_manifest.json",inputs.Sample_manifest.pin);
 alias("reference/current_source_API_correspondence.json",A.source_correspondence);
 alias("reference/current_source_API_comparisons.json",A.comparison_result);
 const parentFiles=M.paths.map(x=>clone(x));parentFiles.push({path:"source_manifest.json",...inputs.Sample_manifest.pin});parentFiles.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const p of parentFiles){alias("history/current_sample_source/"+p.path,p);S.known_git_blobs.push(p.git_blob);}
 const observed=new Map(provider.root.filter(x=>x.type==="file").map(x=>[x.name,{sha:x.sha,size:x.size}]));
 for(const [dir,tree]of [["metadata",provider.metadata],["reference",provider.reference]]){need(tree.truncated===false,"Complete exact parent subtree");for(const x of tree.tree.filter(x=>x.type==="blob"))observed.set(dir+"/"+x.path,{sha:x.sha,size:x.size});}
 check("new_parent_source_inventory_31_exact",parentFiles.length===31&&observed.size===31&&parentFiles.every(p=>observed.get(p.path)?.sha===p.git_blob&&observed.get(p.path)?.size===p.bytes),{source_commit:C.source_commit,paths:31,custody_recovery_only:true});
 S.parent_inventory_pin=json("history/parent_source_inventory.json",{schema:"p196-native-sample-unit-original-source-inventory-v1",commit:C.source_commit,prefix:C.source_prefix,files:parentFiles,source_bytes_unchanged:true,source_only:true,current_protected_source_snapshot:C.runtime+"/reviewed_input/NativeSampleUnitContinuation.lean.txt",parent_copy_target:C.runtime+"/prepared_source/NativeSampleUnitContinuation.lean.txt",distinct_snapshot_and_parent_copy_destinations:true});
 const donorInventory=old("compile_source/harness/import_inventory.json");
 check("new_operations_keep_same_38_import_pairs",JSON.stringify(I.modules)===JSON.stringify(donorInventory.modules)&&I.modules.length===38&&I.prospective_total_module_closure===39,{inventory:inputs.Sample_inventory.pin,donor:F.mapping["compile_source/harness/import_inventory.json"],old_proof_checks_replayed:0});
 check("new_Source_API_and_Root_binding",A.reviewed_commit===C.source_commit&&A.source_git_blob===inputs.Sample_source.pin.git_blob&&A.source_sha256===inputs.Sample_source.pin.sha256&&A.source_bytes===inputs.Sample_source.pin.bytes&&A.all_checks_pass===true&&A.current_metadata_and_API_comparisons===167&&R.source_commit===C.source_commit&&R.independent_review_commit===C.source_API_commit&&JSON.stringify(R.source)===JSON.stringify(inputs.Sample_source.pin)&&R.all_pass===true&&R.Root_consumer_checks===36,{peer:inputs.Sample_peer.pin,Root:inputs.Sample_Root_API.pin,prior_167_and_221_checks_not_replayed:true});
 check("new_three_endpoint_inventory_exact",A.endpoint_count===3&&P.endpoints.length===3&&P.endpoints.every((e,i)=>e.name===A.ordered_endpoints[i]&&H.sha256(e.statement)===e.statement_sha256)&&JSON.stringify(R.endpoints)===JSON.stringify(A.ordered_endpoints),{count:3,proof_API:inputs.Sample_proof_API.pin});
 const endpoint=old("compile_source/harness/endpoint_plan.json");endpoint.schema="p196-native-sample-unit-continuation-endpoint-plan-v1";endpoint.module=C.module;endpoint.namespace=C.namespace;endpoint.endpoint_count=3;endpoint.endpoints=P.endpoints.map(e=>({name:e.name.split(".").pop(),qualified_name:e.name,full_statement:e.statement,compiled:false,official_audited:false}));endpoint.source=clone(inputs.Sample_source.pin);
 S.endpoint_pin=json("compile_source/harness/endpoint_plan.json",endpoint);
 const accepted=old("accepted_imports.json");accepted.schema="p196-native-sample-unit-continuation-accepted-imports-v1";S.accepted_pin=json("accepted_imports.json",accepted);S.accepted=accepted;
 S.donor_descriptors={};
 for(const [name,path]of [["plan","plan.json"],["inventory","compile_source/harness/import_inventory.json"],["requirements","requirements.json"],["checkout_index","checkout_payload_index.json"],["source_manifest","source_manifest.json"]])S.donor_descriptors[name]=alias("reference/accepted_finite_trace_operations_metadata/"+name+".json",F.mapping[path]);
 S.fulls=[old("derivations/finite_trace_constructor/cache_full_descriptor.json"),old("derivations/finite_trace_constructor/native_full_descriptor.json")];
 S.snapshot_destination=C.root+"/"+C.runtime+"/reviewed_input/NativeSampleUnitContinuation.lean.txt";
 S.donor_counts={imports:donorInventory.modules.length,closure:donorInventory.prospective_total_module_closure,protected_paths:old("requirements.json").destinations.length,payloads:Object.keys(old("requirements.json").contents).length,checkout_payloads:old("checkout_payload_index.json").entries.length};
 S.completed_stages.push("A_EXACT_SOURCE_API_AND_PARENT_BINDINGS");return S;
}