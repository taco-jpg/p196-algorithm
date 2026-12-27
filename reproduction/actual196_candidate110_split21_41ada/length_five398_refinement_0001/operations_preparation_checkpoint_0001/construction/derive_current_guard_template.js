function deriveLengthFiveGuard(donor,c,H){
 let raw=donor,operations=[];
 function edit(label,from,to,count=1){const n=raw.split(from).length-1;if(n!==count){const e=new Error(label+": expected "+count+", got "+n);e.progress={raw,operations};throw e;}if(from===to)return;const before=H.pinText(raw),pieces=raw.split(from),offsets=[];let next=pieces[0];for(let i=1;i<pieces.length;i++){offsets.push(next.length);next+=to+pieces[i];}let inv=next;for(let i=offsets.length-1;i>=0;i--)inv=inv.slice(0,offsets[i])+from+inv.slice(offsets[i]+to.length);if(inv!==raw)throw Error("inverse "+label);raw=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(raw)});}
 edit("current runtime","generic_length_modulo_memory_0001/first_compile",c.runtime);
 edit("current target and sole additional import","MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001'","MODULE = '"+c.module+"'\nADDITIONAL_MODULE = '"+c.direct_import+"'");
 edit("current schema namespace","p196-generic-length-modulo-memory-0001-first-compile","p196-length-five398-refinement-0001-first-compile",4);
 edit("current source size","== 6869","== 4159",2);
 edit("current independent status","PASS_GENERIC_LENGTH_MODULO_MEMORY_SOURCE_API",c.source_API_status);
 edit("actual peer subject field","source_review['reviewed_source_commit']","source_review['reviewed_Lean_commit']");
 const apiStart=raw.indexOf("    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()");
 const apiEnd=raw.indexOf("    need(verification['schema'] == original['report_schema'] == 1 and",apiStart);
 if(apiStart<0||apiEnd<0)throw Error("source API boundaries");
 const before=raw.slice(apiStart,apiEnd);
 const after=[
 "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         binding['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         plan['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         source_review['schema'] == 'p196.independent.lengthfive398.specialization_source_API_review.v1' and",
 "         root_review['schema'] == 'p196.root.lengthfive398.specialization_source_API.v1' and",
 "         root_review['source_commit'] == source_review['reviewed_Lean_commit'] == plan['compile_preparation_commit'] and",
 "         root_review['independent_review_commit'] == plan['source_api_review_commit'] and",
 "         root_review['independent_review']['sha256'] == plan['source_api_review_sha256'] and",
 "         root_review['independent_review']['git_blob'] == source_review_identity['git_blob'] and",
 "         root_review['independent_review']['bytes'] == source_review_identity['bytes'] and",
 "         root_review['source']['sha256'] == source_review['source']['sha256'] == plan['source_sha256'] and",
 "         root_review['source']['git_blob'] == source_review['source']['git_blob'] == plan['source_git_blob'] and",
 "         root_review['source']['bytes'] == source_review['source']['bytes'] == plan['source_bytes'] and",
 "         root_review['module'] == source_review['module'] == MODULE and",
 "         root_review['direct_imports'] == source_review['direct_imports'] == [ADDITIONAL_MODULE] and",
 "         source_review['endpoint_order'] == "+JSON.stringify(c.short_endpoints)+" and",
 "         root_review['endpoints'] == plan['endpoints'] and root_review['endpoint_count'] == 6 and",
 "         root_review['source_status'] == source_review['Lean_status'] == 'UNCOMPILED' and",
 "         root_review['object'] is None and source_review['actual_Lean_object'] is None and",
 "         root_review['actual'] is None and root_review['full_kernel_acceptance'] is False and",
 "         source_review['full_kernel_acceptance'] is False and",
 "         type(root_review['compiler_calls']) is int and root_review['compiler_calls'] == 0 and",
 "         type(root_review['kernel_calls']) is int and root_review['kernel_calls'] == 0 and",
 "         root_review['accepted_imports'] == 13 and root_review['pending_imports'] == 1 and",
 "         root_review['prospective_imports'] == 14 and root_review['target_closure'] == 15 and",
 "         root_review['pending_generic_dependency']['full_kernel_acceptance'] is False and",
 "         root_review['P196'] == source_review['P196'] == 'UNRESOLVED',",
 "         'Distinct genuine current source/API records and explicitly historical pending import')",
 "",
 "    # BEGIN_UNBOUND_GENERIC_LENGTH_FULL_GUARD",
 "    raise RuntimeError('GenericLength genuine FULL and saved object must be bound before activation')",
 "    # END_UNBOUND_GENERIC_LENGTH_FULL_GUARD",
 ""
 ].join("\n")+"\n";
 edit("consume actual distinct peer and Root schemas and block missing FULL",before,after);
 edit("source inventory imports and closure","source_inventory['accepted_import_module_count'] == 13 and\n         source_inventory['target_closure_module_count'] == 14","source_inventory['accepted_import_module_count'] == 14 and\n         source_inventory['target_closure_module_count'] == 15");
 edit("fourteen source rows","len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 13","len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 14");
 edit("fourteen imported modules","inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14");
 edit("fifteen target closure","inventory['prospective_total_module_closure'] == 14","inventory['prospective_total_module_closure'] == 15");
 edit("sole direct GenericLength import","['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],\n         'Exact thirteen accepted imports and direct Core dependency'","[ADDITIONAL_MODULE],\n         'Exact fourteen accepted imports and direct GenericLength dependency'");
 edit("canonical row description","All thirteen accepted rows already use their exact canonical runtime paths","All fourteen accepted rows use their exact canonical runtime paths");
 edit("additional FULL custody supplier","        need(source_row == custody_by_name[name], 'Exact accepted custody row')","        if name == ADDITIONAL_MODULE:\n            need(source_row == full_contract['accepted_module_row'], 'Exact additional FULL source/object row')\n        else:\n            need(source_row == custody_by_name[name], 'Exact inherited accepted custody row')");
 edit("additional source exact acceptance split","        need(row == projected and verification['source_modules_sha256'][name] == row['source_sha256'],\n             'Accepted source/object row and original verification source')","        need(row == projected, 'Accepted source/object row projection')\n        if name != ADDITIONAL_MODULE:\n            need(verification['source_modules_sha256'][name] == row['source_sha256'],\n                 'Inherited original verification source')\n        else:\n            need(row['source_sha256'] == full_source['sha256'] and\n                 row['source_bytes'] == full_source['bytes'] and\n                 row['source_git_blob'] == full_source['git_blob'] and\n                 row['object_sha256'] == full_object['sha256'] and\n                 row['object_bytes'] == full_object['bytes'] and\n                 row['object_git_blob'] == full_object['git_blob'],\n                 'Additional exact genuine FULL source and object')");
 edit("accepted receipt fourteen/fifteen","import_receipt['accepted_dependency_modules'] == 13 and import_receipt['target_closure_modules'] == 14","import_receipt['accepted_dependency_modules'] == 14 and import_receipt['target_closure_modules'] == 15");
 edit("twenty-eight pair paths","len(import_receipt['protected_files']) == 26","len(import_receipt['protected_files']) == 28");
 edit("three current restoration count gates","== 35","== 38",3);
 edit("distinct current contents","binding['distinct_payloads'] == len(contents) == 34","binding['distinct_payloads'] == len(contents) == 38");
 edit("fourteen dependency inputs","requirements['accepted_dependencies'] == inputs['dependency_count'] == 13","requirements['accepted_dependencies'] == inputs['dependency_count'] == 14");
 edit("fifteen input closure","requirements['target_closure'] == inputs['complete_closure_count'] == 14","requirements['target_closure'] == inputs['complete_closure_count'] == 15");
 edit("restoration description","Exact thirty-five protected inputs, thirteen imports and fresh review","Exact thirty-eight protected inputs, fourteen imports and genuine reviews");
 edit("new reviewed source alias","GenericLengthModuloMemory0001.lean.txt",c.name+".lean.txt",2);
 edit("FULL evidence destination","        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),","        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),\n        ('accepted_dependencies/generic_length_Root_FULL.json', 'reference/generic_length_Root_FULL.json'),");
 edit("evidence count description","Exactly twenty-six pair files, two tools and seven evidence files","Exactly twenty-eight pair files, two tools and eight evidence files");
 edit("current checkout count placeholders","== 19","== __LENGTHFIVE_CHECKOUT_COUNT__",3);
 edit("returned fourteen/fifteen","'accepted_dependency_modules': 13, 'complete_target_closure': 14","'accepted_dependency_modules': 14, 'complete_target_closure': 15");
 edit("returned restoration count","'protected_paths': 35","'protected_paths': 38");
 edit("current binding status","BOUND_ACCEPTED_CORE_IMPORTS","BOUND_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORTS");
 edit("current returned status","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","PASS_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORT_BINDING");
 edit("current description","before GenericLength restoration","before LengthFive restoration");
 const typed="def typed_equal(left, right):\n    if type(left) is not type(right):\n        return False\n    if isinstance(left, dict):\n        return set(left) == set(right) and all(typed_equal(left[k], right[k]) for k in left)\n    if isinstance(left, list):\n        return len(left) == len(right) and all(typed_equal(a, b) for a, b in zip(left, right))\n    return left == right\n\n";
 edit("strict nested type helper","\ndef require_dependencies(package, plan):","\n"+typed+"def require_dependencies(package, plan):");
 edit("strict peer field equality","key in source_review and type(source_review[key]) is type(expected) and\n             source_review[key] == expected","key in source_review and typed_equal(source_review[key], expected)");
 edit("strict Root field equality","key in root_review and type(root_review[key]) is type(expected) and\n             root_review[key] == expected","key in root_review and typed_equal(root_review[key], expected)");
 return{raw,pin:H.pinText(raw),donor:H.pinText(donor),operations,operation_count:operations.length,substitutions:operations.reduce((n,o)=>n+o.count,0),subject_executed:false,status:"INERT_TEMPLATE_FULL_BINDING_PENDING"};
}
return deriveLengthFiveGuard;
