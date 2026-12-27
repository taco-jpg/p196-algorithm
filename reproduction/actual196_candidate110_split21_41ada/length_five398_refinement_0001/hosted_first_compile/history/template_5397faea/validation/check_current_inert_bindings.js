function checkLengthFiveInertBindings(bundle,emit){
 const {config:c,templates:t,parent,peer,root}=bundle;
 function eq(a,b){if(typeof a!==typeof b)return false;if(a===null||b===null)return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>eq(x,b[i]));if(typeof a==="object")return Object.keys(a).length===Object.keys(b).length&&Object.keys(a).every(k=>Object.hasOwn(b,k)&&eq(a[k],b[k]));return a===b;}
 function need(id,value,observation){emit({id,status:value?"PASS":"FAIL",observation});if(!value)throw Error(id);}
 function contains(path,fragment,id){need(id,t[path].raw.includes(fragment),{path,fragment});}
 need("pending-genuine-FULL",c.currently_FULL_dependencies===13&&c.pending_FULL_dependencies===1&&c.generic_length.FULL===null&&c.generic_length.object===null,{accepted:13,pending:1,actual_object:null});
 need("prospective-closure",c.prospective_imports===14&&c.prospective_closure===15&&c.physical_import_paths_after_FULL===28,{imports:14,closure:15,physical_paths:28});
 need("all-future-target-actual-values-null",Object.values(c.actual).every(x=>x===null),c.actual);
 need("no-execution-authorization",c.execution_authorized===false&&c.target_compiled===false&&c.full_kernel_acceptance===false&&c.source_programs_executed===0,{compiler:0,kernel:0,decoder:0,activation:false});
 need("six-current-endpoints",c.endpoint_count===6&&c.short_endpoints.length===6&&eq(c.endpoints,c.short_endpoints.map(x=>c.namespace+"."+x)),c.endpoints);
 need("actual-peer-schema",peer.schema==="p196.independent.lengthfive398.specialization_source_API_review.v1"&&peer.reviewed_Lean_commit===c.source_commit&&peer.module===c.module,{schema:peer.schema,subject:peer.reviewed_Lean_commit});
 need("actual-Root-schema",root.schema==="p196.root.lengthfive398.specialization_source_API.v1"&&root.source_commit===c.source_commit&&root.module===c.module,{schema:root.schema,subject:root.source_commit});
 need("distinct-API-role-identities",c.source_API_roles_alias_one_exact_Root_record===false&&c.source_API.git_blob!==c.Root_source_API.git_blob&&root.independent_review.git_blob===c.source_API.git_blob,{peer:c.source_API,Root:c.Root_source_API});
 need("current-parent-commit-key",parent.commit===c.source_commit&&parent.source_commit===parent.commit,parent.commit);
 need("current-parent-prefix",parent.prefix===c.source_prefix,parent.prefix);
 need("six-parent-rows",parent.files.length===6&&parent.file_count===6&&parent.source_file_count===6&&new Set(parent.files.map(x=>x.path)).size===6,parent.files.map(x=>x.path));
 need("source-parent-exact-target-row",parent.files.some(x=>x.path===c.name+".lean"&&x.sha256===c.source.sha256&&x.bytes===c.source.bytes),c.source);
 need("source-parent-exact-GenericLength-row",parent.files.some(x=>x.path==="inputs/GenericLengthModuloMemory0001.lean"&&x.git_blob===c.generic_length.source.git_blob),c.generic_length.source);
 contains("workflow.yml.draft","            "+c.package+"\n","sparse-current-package");
 contains("workflow.yml.draft","            "+c.source_prefix+"\n","sparse-actual-source-prefix");
 contains("workflow.yml.draft","branches: ["+c.branch+"]","distinct-current-branch");
 contains("run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","coordinator-consumes-parent-commit");
 contains("run_first_compile.py","parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 6","coordinator-consumes-exact-six-parent-files");
 contains("run_first_compile.py","Six exact published current mathematical-source custody inputs","current-parent-description");
 contains("run_first_compile.py",'["'+c.direct_import+'"], \'Exact new direct imports\'',"current-sole-direct-import");
 contains("compile_source/harness/compile_new_module.py",'data["accepted_dependency_modules"]!=14 or data["target_closure_modules"]!=15',"helper-fourteen-fifteen");
 contains("compile_source/harness/compile_new_module.py",'len(rows)!=28 or len({row["path"] for row in rows})!=28',"helper-28-physical-import-paths");
 contains("compile_source/harness/compile_new_module.py",'sha(rp)!="__LENGTHFIVE_ACCEPTED_IMPORT_RECEIPT_SHA256__"',"helper-current-receipt-slot");
 contains("compile_source/harness/compile_new_module.py",'sha(extra_path)!="__LENGTHFIVE_EXECUTION_INPUTS_SHA256__"',"helper-current-execution-map-slot");
 contains("compile_source/harness/compile_new_module.py",'len(rows)!=38 or len({row["path"] for row in rows})!=38',"helper-38-current-inputs");
 contains("restore_inputs.py","int('38') and len(contents) == int('38')","restorer-38-destinations-and-38-locators");
 contains("restore_inputs.py","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15","restorer-current-closure");
 contains("restore_inputs.py","[0-9a-f]{40}","restorer-Git-width-40");
 contains("restore_inputs.py","[0-9a-f]{64}","restorer-SHA-width-64");
 contains("run_first_compile.py","[0-9a-f]{40}","coordinator-Git-width-40");
 contains("official/run_same_object.py","int('39')","official-consumes-39-compile-protections");
 contains("official/run_same_object.py","int('61')","official-consumes-61-official-protections");
 contains("official/run_same_object.py","fresh_endpoint_audits=6","official-invocation-six-endpoints");
 contains("official/run_same_object.py","'fresh_endpoint_audits': 6","official-report-six-endpoints");
 contains("run_first_compile.py","official['fresh_endpoint_audits'] == 6","coordinator-checks-six-endpoints");
 contains("run_first_compile.py","'accepted_dependencies': 14","compiled-report-fourteen-imports");
 contains("run_first_compile.py","'target_axiom_print_commands': 6","compiled-report-six-original-prints");
 contains("require_actual_dependencies.py","source_review['reviewed_Lean_commit']","guard-consumes-actual-peer-subject-key");
 contains("require_actual_dependencies.py","root_review['object'] is None","guard-consumes-actual-Root-object-key");
 contains("require_actual_dependencies.py","typed_equal(source_review[key], expected)","strict-peer-nested-field-comparison");
 contains("require_actual_dependencies.py","typed_equal(root_review[key], expected)","strict-Root-nested-field-comparison");
 contains("require_actual_dependencies.py","raise RuntimeError('GenericLength genuine FULL and saved object must be bound before activation')","missing-FULL-remains-blocking");
 contains("require_actual_dependencies.py","original['endpoint_count'] == 26","original-NativeCNF-26-endpoints-preserved");
 contains("require_actual_dependencies.py","full_contract['accepted_module_row']","additional-dependency-distinct-custody-supplier");
 contains("owned_decoder/decode_owned_original.js",c.decoder_function,"current-owned-decoder-function");
 contains("owned_decoder/decode_owned_original.js",c.protocol,"current-owned-decoder-protocol");
 contains("print_retained_diagnostics.py",c.protocol,"current-owned-producer-protocol");
 need("resource-bound-source-config",eq(c.resources,{compile_seconds:60,kernel_seconds:60,audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true}),c.resources);
 need("historical-source-API-pending-retained",root.accepted_imports===13&&root.pending_imports===1&&root.pending_generic_dependency.full_kernel_acceptance===false,{historical_accepted:13,historical_pending:1});
 need("inert-template-count",Object.keys(t).length===10,Object.keys(t));
 return{schema:"p196.lengthfive398.inert_template_current_checks.v1",status:"PASS_INERT_TEMPLATE_BINDINGS_ONLY_FULL_STILL_PENDING",checks:50,subject_programs_executed:0,proof_claim:false};
}
return checkLengthFiveInertBindings;
