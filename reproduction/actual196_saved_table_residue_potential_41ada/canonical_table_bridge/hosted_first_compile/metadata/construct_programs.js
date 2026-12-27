function buildProgramsAndIndexes(S,D,I,H,U){
 const{patch,patchIf,put,pin,clone,mapJson,ren}=U,c=S.counts;
 function group(path,rows){for(const[a,b]of rows)patch(path,a,b,null,"current executable scalar or exact input identity");}
 for(const path of Object.keys(S.derivations)){
  patchIf(path,D["plan.json"].value.source_sha256,S.source.sha256,"exact unchanged target source");
  patchIf(path,"BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","fourteen accepted dependencies");
 }
 group("compile_source/harness/compile_new_module.py",[
 ['extra["dependency_count"]!=13 or extra["complete_closure_count"]!=14','extra["dependency_count"]!=14 or extra["complete_closure_count"]!=15'],
 ['len(rows)!=36 or len({row["path"] for row in rows})!=36','len(rows)!=40 or len({row["path"] for row in rows})!=40'],
 [D["compile_source/harness/execution_inputs.json"].pin.sha256,pin("compile_source/harness/execution_inputs.json").sha256]]);
 group("run_first_compile.py",[
 ["int('36')","int('40')"],
 ["inventory['required_dependency_modules'] == 13","inventory['required_dependency_modules'] == 14"],
 ["inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14"],
 ["inventory['prospective_total_module_closure'] == 14","inventory['prospective_total_module_closure'] == 15"],
 ['["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]','["P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001"]'],
 ["review['accepted_dependencies'] == 13","review['accepted_dependencies'] == 14"],
 ["review['target_closure'] == 14 and review['required_dependencies'] == 13","review['target_closure'] == 15 and review['required_dependencies'] == 14"],
 ["review['endpoint_count'] == 3","review['endpoint_count'] == 4"],
 ["len(parent_inventory['files']) == 8","len(parent_inventory['files']) == 29"],
 ["Eight exact published current","Twenty-nine exact published current"],
 ["33046","13142"],
 ["len(new_closure) == 14","len(new_closure) == 15"],
 ["'accepted_dependencies': 13","'accepted_dependencies': 14"],
 ["plan['endpoint_count'] == 3","plan['endpoint_count'] == 4"],
 ["plan['accepted_dependencies'] == plan['required_dependencies'] == 13","plan['accepted_dependencies'] == plan['required_dependencies'] == 14"],
 ["plan['target_closure'] == 14","plan['target_closure'] == 15"],
 ["dependency_readback['accepted_dependency_modules'] == 13","dependency_readback['accepted_dependency_modules'] == 14"],
 ["dependency_readback['complete_target_closure'] == 14","dependency_readback['complete_target_closure'] == 15"],
 ["'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'","'PASS_EXACT_ACCEPTED_CORE_AND_RESIDUE_IMPORT_BINDING'"],
 ["official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 4"],
 ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 4"],
 [JSON.stringify(D["plan.json"].value.endpoints.map(ren)),JSON.stringify(S.ep)],
 [D["plan.json"].value.source_api_review_sha256,I["Root_source_API_review.json"].pin.sha256],
 ["Actual13-pair accepted Core","Actual14-pair accepted Core and Residue"]
 ]);
 group("official/run_same_object.py",[
 ["SOURCE_BYTES = 33046","SOURCE_BYTES = 13142"],
 ["endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 4"],
 ['["edges_potential_checked", "terminals_potential_checked", "completed_path_mod9"]',JSON.stringify(S.ep.map(x=>x.split(".").at(-1)))],
 ["inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14"],
 ["inventory['required_dependency_modules'] == 13","inventory['required_dependency_modules'] == 14"],
 ["inventory['prospective_total_module_closure'] == 14 and len(inventory['modules']) == 13","inventory['prospective_total_module_closure'] == 15 and len(inventory['modules']) == 14"],
 ["len(imported) == 13","len(imported) == 14"],
 ["int('36')","int('40')"],["int('37')","int('41')"],["int('59')","int('63')"],
 ["len(closure) == 14","len(closure) == 15"],
 ["review['endpoint_count'] == 3","review['endpoint_count'] == 4"],
 ["plan['accepted_dependencies'] == 13 and plan['target_closure'] == 14","plan['accepted_dependencies'] == 14 and plan['target_closure'] == 15"],
 ["fresh_endpoint_audits=3","fresh_endpoint_audits=4"],
 ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 4"],
 ["Exactly the accepted 13 imports and additive 14-module closure","Exactly the accepted 14 imports and additive 15-module closure"]
 ]);
 for (const path of ["run_first_compile.py","official/run_same_object.py"]){
  patchIf(path,"three-endpoint","four-endpoint","accurate endpoint prose");
  patchIf(path,"three endpoints","four endpoints","accurate endpoint prose");
  patchIf(path,"three exact endpoints","four exact endpoints","accurate endpoint prose");
  patchIf(path,"accepted three endpoint","accepted four endpoint","accurate endpoint prose");
 }
 const oldPrefix=D["plan.json"].value.parent_source_prefix;
 group("workflow.yml.draft",[[oldPrefix,S.sourcePrefix]]);
 S.sparse_checkout_expected=[S.package,S.sourcePrefix,".github/workflows"];
 // Git's immutable checkout tree is computed from exact SHA-named entries, and published later.
 const bytes=[];
 for(const r of S.checkout_entries){bytes.push(...H.utf8Bytes("100644 "+r.sha256+"\0"));for(let j=0;j<40;j+=2)bytes.push(parseInt(r.git_blob.slice(j,j+2),16));}
 const head=H.utf8Bytes("tree "+bytes.length+"\0");
 S.checkout_tree=H.sha1Bytes(new Uint8Array([...head,...bytes]));
 const idx=mapJson(D["checkout_payload_index.json"].value);
 Object.assign(idx,{git_tree:S.checkout_tree,origin_requirements:{path:"requirements.json",bytes:pin("requirements.json").bytes,sha256:pin("requirements.json").sha256},
 entries:S.checkout_entries,entry_count:c.checkout,total_payload_bytes:c.checkout_bytes,maximum_payload_bytes:c.checkout_max,
 direct_content_rows:c.checkout,direct_content_bytes:c.checkout_bytes,requirements_sha256:pin("requirements.json").sha256});
 put("checkout_payload_index.json",idx);
 const tr=mapJson(D["checkout_transport_contract.json"].value);
 Object.assign(tr,{scope:"One strict canonical bridge target compile, same produced object kernel replay, and fresh ordered four-endpoint import audit; thirteen old Core imports plus genuine Residue FULL.",
 accepted_dependency_modules:14,complete_target_closure:15,endpoint_count:4,source_bytes:S.source.bytes,source_sha256:S.source.sha256,
 original_reviewed_source_commit:S.sourceCommit,checkout:{relative_directory:"checkout_payloads",git_tree:S.checkout_tree,unique_payloads:c.checkout,
 total_payload_bytes:c.checkout_bytes,maximum_payload_bytes:c.checkout_max,index:{path:"checkout_payload_index.json",bytes:pin("checkout_payload_index.json").bytes,sha256:pin("checkout_payload_index.json").sha256}},
 donor:{commit:"99ea2f856167ff5b5744c20fc12e7b39f6968a49",requirements:D["requirements.json"].pin,checkout:D["checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2},
 current_records:{paths:c.restore,payloads:c.locators,prospective_compile_protection_entries:c.compile,prospective_official_protection_entries:c.official},
 requirements:{path:"requirements.json",...pin("requirements.json")}});
 put("checkout_transport_contract.json",tr);
 group("restore_inputs.py",[
 [D["requirements.json"].pin.sha256,pin("requirements.json").sha256],
 [D["checkout_payload_index.json"].pin.sha256,pin("checkout_payload_index.json").sha256],
 ["CHECKOUT_INDEX_BYTES = 4805","CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes],
 [D["checkout_payload_index.json"].value.git_tree,S.checkout_tree],
 ["len(index['entries']) == 21","len(index['entries']) == 24"],
 ["index['entry_count'] == 21","index['entry_count'] == 24"],
 ["800836",String(c.checkout_max)],["1277840",String(c.checkout_bytes)],
 ["int('36') and len(contents) == int('36')","int('40') and len(contents) == int('39')"],
 ["'source_object_import_pairs': 13","'source_object_import_pairs': 14"],
 ["requirements['required_paths'] == int('36')","requirements['required_paths'] == int('40')"],
 ["requirements['accepted_dependencies'] == 13 and requirements['target_closure'] == 14","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15"]
 ]);
 const co=mapJson(D["compile_source/first_compile_contract.json"].value);
 Object.assign(co,{status:"BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
 source_boundary_commit:S.sourceCommit,module:S.module,source_sha256:S.source.sha256,source_bytes:S.source.bytes,
 source_review_sha256:I["Root_source_API_review.json"].pin.sha256,source_review_status:I["Root_source_API_review.json"].value.status,
 source_API_evidence_sha256:I["source_API_evidence.json"].pin.sha256,source_API_evidence_status:"EXACT_AUTHOR_API_EVIDENCE_NO_STATUS_FIELD",
 accepted_dependencies:14,target_closure:15,protected_paths:40,prospective_compile_protection_entries:41,prospective_official_protection_entries:63,
 endpoint_count:4,endpoints:S.ep,planned_fresh_endpoint_count:4,target_axiom_print_commands:4,
 Root_source_API_commit:S.RootCommit,Root_source_API_review_sha256:I["Root_source_API_review.json"].pin.sha256});
 put("compile_source/first_compile_contract.json",co);
 group("install_new_source.py",[
 [D["compile_source/first_compile_contract.json"].pin.sha256,pin("compile_source/first_compile_contract.json").sha256],
 [D["compile_source/first_compile_contract.json"].value.source_boundary_commit,S.sourceCommit],
 ["BOUNDED_SOURCE_REVIEW_COMPLETE_EXACT_API_BINDINGS_PENDING",I["Root_source_API_review.json"].value.status],
 ["contract['protected_paths']==36","contract['protected_paths']==40"]
 ]);
 return S;
}