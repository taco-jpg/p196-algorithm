function deriveStructural32Guard(donor,cfg,H,fullBlock,typedHelper) {
 let raw=donor,operations=[];
 function edit(label,from,to,expectedCount=1){const n=raw.split(from).length-1;if(n!==expectedCount){const e=new Error(label+": expected "+expectedCount+", got "+n);e.completed_operations=operations;e.partial_raw=raw;throw e;}const before=H.pinText(raw),pieces=raw.split(from),offsets=[];let next=pieces[0];for(let i=1;i<pieces.length;i++){offsets.push(next.length);next+=to+pieces[i];}let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);if(inverse!==raw)throw new Error(label+": inverse mismatch");raw=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(raw)});}
 edit("current owned runtime","rolling_pair_residue_memory_0001/elaboration_repair1_compile",cfg.runtime);
 edit("current target and distinct additional module","MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001'","MODULE = '"+cfg.module+"'\nADDITIONAL_MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001'");
 edit("current schema namespace","p196-rolling-pair-residue-memory-0001-elaboration-repair1","p196-rolling-pair-residue-memory32-0001-first-compile",4);
 edit("current source byte literals","== 6568","== 9311",2);
 edit("current independent source/API status","PASS_ROLLING_PAIR_RESIDUE_MEMORY_SINGLE_SITE_REPAIR1_SOURCE_API",cfg.source_API_status);
 edit("current Root source/API status","UNCOMPILED_SINGLE_SITE_ELABORATION_REPAIR",cfg.source_status);
 edit("fourteen source inventory imports and fifteen closure","source_inventory['accepted_import_module_count'] == 13 and\n         source_inventory['target_closure_module_count'] == 14","source_inventory['accepted_import_module_count'] == 14 and\n         source_inventory['target_closure_module_count'] == 15");
 edit("fourteen source rows","len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 13","len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 14");
 edit("fourteen inventory imports","inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14");
 edit("fifteen inventory closure","inventory['prospective_total_module_closure'] == 14","inventory['prospective_total_module_closure'] == 15");
 edit("generic16 is the single direct import","['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],\n         'Exact thirteen accepted imports and direct Core dependency'","[ADDITIONAL_MODULE],\n         'Exact fourteen accepted imports and direct generic16 dependency'");
 edit("canonical imported paths description","All thirteen accepted rows already use their exact canonical runtime paths","All fourteen accepted rows use their exact canonical runtime paths");
 edit("additional FULL row custody split","        need(source_row == custody_by_name[name], 'Exact accepted custody row')","        if name == ADDITIONAL_MODULE:\n            need(source_row == full_contract['accepted_module_row'], 'Exact additional FULL source/object row')\n        else:\n            need(source_row == custody_by_name[name], 'Exact inherited accepted custody row')");
 edit("additional source has distinct acceptance supplier","        need(row == projected and verification['source_modules_sha256'][name] == row['source_sha256'],\n             'Accepted source/object row and original verification source')","        need(row == projected, 'Accepted source/object row projection')\n        if name != ADDITIONAL_MODULE:\n            need(verification['source_modules_sha256'][name] == row['source_sha256'],\n                 'Inherited original verification source')\n        else:\n            need(row['source_sha256'] == full_source['sha256'] and\n                 row['source_bytes'] == full_source['bytes'] and\n                 row['source_git_blob'] == full_source['git_blob'] and\n                 row['object_sha256'] == full_object['sha256'] and\n                 row['object_bytes'] == full_object['bytes'] and\n                 row['object_git_blob'] == full_object['git_blob'],\n                 'Additional exact genuine FULL source and object')");
 edit("fourteen accepted import receipt","import_receipt['accepted_dependency_modules'] == 13 and import_receipt['target_closure_modules'] == 14","import_receipt['accepted_dependency_modules'] == 14 and import_receipt['target_closure_modules'] == 15");
 edit("twenty-eight exact pair files","len(import_receipt['protected_files']) == 26","len(import_receipt['protected_files']) == 28");
 edit("restoration count slots","== 35","== __STRUCTURAL32_RESTORATION_PATH_COUNT__",4);
 edit("distinct content count slot","binding['distinct_payloads'] == len(contents) == __STRUCTURAL32_RESTORATION_PATH_COUNT__","binding['distinct_payloads'] == len(contents) == __STRUCTURAL32_DISTINCT_PAYLOAD_COUNT__");
 edit("fourteen dependency inputs","requirements['accepted_dependencies'] == inputs['dependency_count'] == 13","requirements['accepted_dependencies'] == inputs['dependency_count'] == 14");
 edit("fifteen complete input closure","requirements['target_closure'] == inputs['complete_closure_count'] == 14","requirements['target_closure'] == inputs['complete_closure_count'] == 15");
 edit("current restoration description","Exact thirty-five protected inputs, thirteen imports and fresh review","Exact current protected inputs, fourteen imports and genuine reviews");
 edit("current target source evidence filename","RollingPairResidueMemory0001.lean.txt","RollingPairResidueMemory32_0001.lean.txt",2);
 edit("protect genuine additional FULL evidence","        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),","        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),\n        ('accepted_dependencies/generic16_Root_FULL.json', 'reference/generic16_Root_FULL.json'),");
 edit("current protected evidence description","Exactly twenty-six pair files, two tools and seven evidence files","Exactly twenty-eight pair files, two tools and eight evidence files");
 edit("checkout exact count slots","== 20","== __STRUCTURAL32_CHECKOUT_PAYLOAD_COUNT__",3);
 edit("return current dependency count","'accepted_dependency_modules': 13, 'complete_target_closure': 14","'accepted_dependency_modules': 14, 'complete_target_closure': 15");
 edit("return current restoration count","'protected_paths': 35","'protected_paths': __STRUCTURAL32_RESTORATION_PATH_COUNT__");
 edit("current accepted binding status","BOUND_ACCEPTED_CORE_IMPORTS","BOUND_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORTS");
 edit("current returned dependency acceptance","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","PASS_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORT_BINDING");
 edit("strict additional FULL field helper","\ndef require_dependencies(package, plan):","\n"+typedHelper+"def require_dependencies(package, plan):");
 edit("actual FULL before inherited acceptance","    need(verification['schema'] == original['report_schema'] == 1 and",fullBlock+"\n    need(verification['schema'] == original['report_schema'] == 1 and");
 return {raw,pin:H.pinText(raw),donor:H.pinText(donor),operations,operation_count:operations.length,substitutions:operations.reduce((n,o)=>n+o.count,0),executed:false};
}
return deriveStructural32Guard;
