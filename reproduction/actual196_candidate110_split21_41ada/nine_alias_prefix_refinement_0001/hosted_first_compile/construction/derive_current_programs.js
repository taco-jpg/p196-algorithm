function deriveNineAlias(s,d,H,p,extra=[],unchanged=false){
 if(s.derivations[p])return s.derivations[p];
 const f=s.files,J=x=>JSON.stringify(x,null,2)+'\n';let raw=d[p].raw;const original=raw,ops=[];
 function rep(before,after,label,required=false){if(before===after)return;const count=raw.split(before).length-1;
 if(!count){if(required)throw Error('Missing derivative '+p+': '+label);return;}
 const offsets=[];let at=0;while((at=raw.indexOf(before,at))!==-1){offsets.push(at);at+=before.length;}
 const before_pin=H.pinText(raw);raw=raw.split(before).join(after);
 ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:offsets,before_pin,after_pin:H.pinText(raw)});}
 if(!unchanged){for(const[a,b]of s.replacements)rep(a,b,'Current target, source or owned scope');for(const op of extra)rep(...op);}
 let inverse=raw;for(const op of [...ops].reverse()){let delta=0;const offsets=op.utf16_offsets_before.map(x=>{const y=x+delta;delta+=op.after.length-op.before.length;return y;});
 for(const at of offsets.reverse()){if(inverse.slice(at,at+op.after.length)!==op.after)throw Error('Inverse span '+p);
 inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);}}
 if(inverse!==original)throw Error('Inverse bytes '+p);
 f['donor_inputs/'+p]={pin:d[p].pin,raw:d[p].raw,existing:true};
 f[p]={raw,pin:H.pinText(raw),existing:unchanged};
 const rec={schema:'p196.nine_alias.exact_program_derivative.v1',source_path:p,donor_commit:s.config.donor_commit,
 donor_pin:d[p].pin,current_pin:f[p].pin,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.count,0),
 operations:ops,inverse_exact:true,unchanged,subject_program_evaluated:false};
 s.derivations[p]=rec;const path='derivations/'+p.replaceAll('/','__')+'.json',rr=J(rec);f[path]={raw:rr,pin:H.pinText(rr),existing:false};return rec;
}
function deriveNineAliasPrograms(s,d,H){
 const C=s.config,f=s.files,op=(a,b,l)=>[a,b,l,true],map=x=>s.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 const count=(key,a,b)=>op(key+a,key+b,'Current '+key.trim()+' cardinality');
 deriveNineAlias(s,d,H,'official/replay_owned_module.py',[],true);
 deriveNineAlias(s,d,H,'compile_source/harness/compile_new_module.py',[
 op(d['accepted_imports.json'].pin.sha256,f['accepted_imports.json'].pin.sha256,'Operative current accepted-import receipt digest'),
 op(d['compile_source/harness/execution_inputs.json'].pin.sha256,f['compile_source/harness/execution_inputs.json'].pin.sha256,'Current protected input digest'),
 count('data["accepted_dependency_modules"]!=',14,15),count('data["target_closure_modules"]!=',15,16),
 op('len(rows)!=28 or len({row["path"] for row in rows})!=28','len(rows)!=30 or len({row["path"] for row in rows})!=30','Thirty actual import source/object paths'),
 count('extra["dependency_count"]!=',14,15),count('extra["complete_closure_count"]!=',15,16),
 op('len(rows)!=38 or len({row["path"] for row in rows})!=38','len(rows)!=41 or len({row["path"] for row in rows})!=41','Forty-one current protected inputs')]);
 deriveNineAlias(s,d,H,'restore_inputs.py',[
 op(d['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,'Current restoration requirements digest'),
 op(d['checkout_payload_index.json'].pin.sha256,f['checkout_payload_index.json'].pin.sha256,'Current checkout index digest'),
 op('CHECKOUT_INDEX_BYTES = '+d['checkout_payload_index.json'].pin.bytes,'CHECKOUT_INDEX_BYTES = '+f['checkout_payload_index.json'].pin.bytes,'Current index byte length'),
 op(d['checkout_payload_index.json'].data.git_tree,C.checkout.tree,'Exact current checkout tree'),
 count("len(index['entries']) == ",22,C.checkout.count),count("index['entry_count'] == ",22,C.checkout.count),
 count("index['total_payload_bytes'] == ",1604543,C.checkout.bytes),
 op("int('38')","int('41')",'Forty-one restoration destinations'),
 op("int('37')","int('41')",'Forty-one distinct restoration bodies'),
 count("'source_object_import_pairs': ",14,15),count("requirements['accepted_dependencies'] == ",14,15),
 count("requirements['target_closure'] == ",15,16),
 op("'BOUND_EXACT_ACCEPTED_CORE_INPUTS'","'"+C.requirements_status+"'",'One strict current requirements status'),
 op("'p196-hosted-adaptive-third-prefix-register-0001-restored-inputs-v1'","'p196-hosted-nine-alias-prefix-refinement-0001-restored-inputs-v1'",'Current restoration receipt schema')]);
 deriveNineAlias(s,d,H,'official/run_same_object.py',[
 op('SOURCE_BYTES = 12036','SOURCE_BYTES = 16767','Exact untouched target byte size'),
 op(JSON.stringify(s.old_config.endpoints).replaceAll(',', ', '),JSON.stringify(C.endpoints).replaceAll(',', ', '),'Current five endpoint names'),
 count("inventory['accepted_dependency_modules'] == ",14,15),count("inventory['required_dependency_modules'] == ",14,15),
 count("inventory['prospective_total_module_closure'] == ",15,16),count("len(inventory['modules']) == ",14,15),
 count('len(imported) == ',14,15),count('len(closure) == ',15,16),
 op("int('38')","int('41')",'Current original input count'),
 op("int('39')","int('42')",'Current compile protection count'),
 op("int('61')","int('64')",'Current official protection count'),
 count("plan['accepted_dependencies'] == ",14,15),count("plan['target_closure'] == ",15,16),
 op('Exactly the accepted 14 imports and additive 15-module closure','Exactly the accepted 15 imports and additive 16-module closure','Current closure description')]);
 deriveNineAlias(s,d,H,'workflow.yml.draft',[
 op('name: NineAliasPrefixRefinement0001 elaboration repair2 and same-object verification','name: NineAliasPrefixRefinement0001 first compile and same-object verification','Current workflow description'),
 op('group: research-41ada-adaptive-third-prefix-register-0001-elaboration-repair2-compile','group: research-41ada-nine-alias-prefix-refinement-0001-first-compile','Distinct concurrency group'),
 op('p196-nine-alias-prefix-refinement-0001-elaboration-repair2-compile-','p196-nine-alias-prefix-refinement-0001-first-compile-','Distinct retained artifact name')]);
 deriveNineAlias(s,d,H,'print_retained_diagnostics.py');
 deriveNineAlias(s,d,H,'owned_decoder/decode_owned_original.js');
 const g=map(d['require_actual_dependencies.py'].raw);
 const oldPeer=g.slice(g.indexOf("    need(contracts['schema']"),g.indexOf("    for key, expected in contracts['source_api']"));
 const newPeer="    need(contracts['schema'] == 'p196-nine-alias-prefix-refinement-0001-acceptance-contracts-v1' and\n"+
 "         contracts['source_api']['required_status'] == source_review['status'] ==\n"+
 "         'PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_SOURCE_API' and\n"+
 "         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$' and\n"+
 "         source_review['schema'] == 'p196.nine_alias.independent_source_API_review.v1' and\n"+
 "         source_review['source_commit'] == plan['compile_preparation_commit'] and\n"+
 "         source_review['module'] == MODULE and source_review['namespace'] == plan['namespace'] and\n"+
 "         source_review['source']['sha256'] == plan['source_sha256'] and\n"+
 "         source_review['source']['bytes'] == plan['source_bytes'] and\n"+
 "         source_review['source']['git_blob'] == plan['source_git_blob'] and\n"+
 "         source_review['source_status'] == 'UNCOMPILED' and source_review['compiled'] is False and\n"+
 "         source_review['full_kernel_acceptance'] is False and\n"+
 "         source_review['ordered_endpoints'] == plan['endpoints'] and len(source_review['ordered_endpoints']) == 5 and\n"+
 "         source_review['dependency_boundary']['direct_import'] ==\n"+
 "         'P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001' and\n"+
 "         source_review['dependency_boundary']['prospective_imports'] == 15 and\n"+
 "         source_review['dependency_boundary']['prospective_target_closure'] == 16 and\n"+
 "         source_review['P196'] == 'UNRESOLVED',\n"+
 "         'Exact original independent source/API; historical pending imports are resolved only by the current Root readiness')\n";
 const oldRoot=g.slice(g.indexOf("    need(root_review == source_review"),g.indexOf("    prefix_contract ="));
 const newRoot="    need(root_review['schema'] == 'p196.root.nine_alias.current_prerequisite_readiness_adoption.v1' and\n"+
 "         root_review['status'] == 'PASS_ROOT_NINE_ALIAS_PREFIX_REFINEMENT0001_CURRENT_READINESS' and\n"+
 "         root_review['source_commit'] == plan['compile_preparation_commit'] and\n"+
 "         root_review['source'] == source_review['source'] and root_review['module'] == MODULE and\n"+
 "         root_review['namespace'] == plan['namespace'] and root_review['source_unchanged'] is True and\n"+
 "         root_review['source_status'] == 'SOURCE_API_REVIEWED_UNCOMPILED' and\n"+
 "         root_review['accepted_imports'] == 15 and root_review['pending_full_imports'] == 0 and\n"+
 "         root_review['total_closure'] == 16 and root_review['physical_source_object_paths'] == 30 and\n"+
 "         root_review['direct_imports'] == ['P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001'] and\n"+
 "         root_review['endpoints'] == plan['endpoints'] and root_review['endpoint_count'] == 5 and\n"+
 "         root_review['source_API_peer_commit'] == plan['source_api_review_commit'] and\n"+
 "         root_review['source_API_peer_sha256'] == plan['source_api_review_sha256'] and\n"+
 "         root_review['Prefix_FULL_commit'] == plan['Prefix_FULL_commit'] and\n"+
 "         root_review['Adaptive_FULL_commit'] == plan['Adaptive_FULL_commit'] and\n"+
 "         root_review['target_compiled'] is False and root_review['target_full_kernel_acceptance'] is False and\n"+
 "         root_review['full_kernel_acceptance'] is False and\n"+
 "         root_review_raw != source_review_raw and\n"+
 "         contracts['single_source_API_authority'] == {\n"+
 "             'authority_count': 2, 'aliases_one_exact_record': False, 'second_reviewer_claimed': True} and\n"+
 "         binding['source_API_authority_count'] == 2 and binding['source_API_roles_alias'] is False,\n"+
 "         'Distinct original independent source/API and genuine current Root prerequisite readiness')\n";
 const adaptiveBlock="    adaptive_contract = contracts['Adaptive_FULL']\n"+
 "    adaptive_full = json.loads(read(package, adaptive_contract['actual_review']))\n"+
 "    need(adaptive_contract['accepted_commit'] == binding['Adaptive_FULL_commit'] == plan['Adaptive_FULL_commit'] and\n"+
 "         adaptive_contract['actual_review'] == binding['Adaptive_FULL_review'] and\n"+
 "         adaptive_contract['actual_review']['sha256'] == plan['Adaptive_FULL_acceptance_sha256'] and\n"+
 "         adaptive_full['schema'] == 'p196.root.adaptive_third_prefix_register0001.repair2.FULL_acceptance.v1' and\n"+
 "         adaptive_full['status'] == 'ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT' and\n"+
 "         adaptive_full['full_kernel_acceptance'] is True and\n"+
 "         adaptive_full['module'] == 'P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001' and\n"+
 "         {'bytes': adaptive_full['source_bytes'], 'sha256': adaptive_full['source_sha256'],\n"+
 "          'git_blob': adaptive_full['source_git_blob']} == adaptive_contract['source'] and\n"+
 "         {'bytes': adaptive_full['object_bytes'], 'sha256': adaptive_full['object_sha256'],\n"+
 "          'git_blob': adaptive_full['object_git_blob']} == adaptive_contract['object'] and\n"+
 "         adaptive_full['source_bytes'] == 12036 and adaptive_full['object_bytes'] == 359040 and\n"+
 "         adaptive_full['actual_compiler']['returncode'] == adaptive_full['actual_kernel']['returncode'] ==\n"+
 "         adaptive_full['actual_fresh_axiom_audit']['returncode'] == 0 and\n"+
 "         adaptive_full['accepted_imports'] == 14 and adaptive_full['total_closure'] == 15 and\n"+
 "         adaptive_full['endpoint_count'] == adaptive_full['fresh_endpoint_audits'] == 5 and\n"+
 "         adaptive_full['new_target_compilations'] == adaptive_full['same_object_kernel_replays'] ==\n"+
 "         adaptive_full['fresh_imported_axiom_audits'] == 1 and\n"+
 "         adaptive_full['accepted_import_compiles'] == adaptive_full['source_recompiles'] == adaptive_full['old_proof_replays'] == 0 and\n"+
 "         adaptive_full['original_requests'] == adaptive_full['decoder_invocations'] == 1 and\n"+
 "         adaptive_full['archive_requests'] == 0 and adaptive_full['original_and_decoder_permanently_closed'] is True and\n"+
 "         root_review['Adaptive_FULL_sha256'] == adaptive_contract['actual_review']['sha256'] and\n"+
 "         root_review['Adaptive_source_sha256'] == adaptive_full['source_sha256'] and\n"+
 "         root_review['Adaptive_object_sha256'] == adaptive_full['object_sha256'] and\n"+
 "         root_review['Prefix_FULL_sha256'] == prefix_contract['actual_review']['sha256'] and\n"+
 "         root_review['Prefix_source_sha256'] == prefix_full['source']['sha256'] and\n"+
 "         root_review['Prefix_object_sha256'] == prefix_full['object']['sha256'],\n"+
 "         'Exact current Adaptive12036 FULL source/object, prerequisite lineage and closed original custody')\n"+
 "    for key, expected in adaptive_contract['required_fields'].items():\n"+
 "        need(key in adaptive_full and type(adaptive_full[key]) is type(expected) and\n"+
 "             adaptive_full[key] == expected, 'Adaptive FULL selector: ' + key)\n";
 const extraAdaptiveRow="        elif name == adaptive_full['module']:\n"+
 "            need(source_row == adaptive_contract['accepted_row'] and\n"+
 "                 source_row['source_sha256'] == adaptive_full['source_sha256'] and\n"+
 "                 source_row['source_bytes'] == adaptive_full['source_bytes'] and\n"+
 "                 source_row['source_git_blob'] == adaptive_full['source_git_blob'] and\n"+
 "                 source_row['object_sha256'] == adaptive_full['object_sha256'] and\n"+
 "                 source_row['object_bytes'] == adaptive_full['object_bytes'] and\n"+
 "                 source_row['object_git_blob'] == adaptive_full['object_git_blob'],\n"+
 "                 'Additional genuine FULL Adaptive source/object pair')\n";
 const extra=[
 op(oldPeer,newPeer,'Actual original independent source/API schema and selectors'),
 op(oldRoot,newRoot,'Actual current Root readiness schema, dependency resolution and distinct authority'),
 op("    need(verification['schema']",adaptiveBlock+"    need(verification['schema']",'Additional exact current Adaptive FULL gate'),
 op("        else:\n            need(source_row == custody_by_name[name]",extraAdaptiveRow+"        else:\n            need(source_row == custody_by_name[name]",'Additional accepted Adaptive inventory row'),
 op("(name == prefix_full['module'] or verification['source_modules_sha256'][name] == row['source_sha256'])",
 "(name in {prefix_full['module'], adaptive_full['module']} or verification['source_modules_sha256'][name] == row['source_sha256'])",'Each added pair bound to its own genuine FULL receipt'),
 op("('accepted_dependencies/PersistentPrefix_FULL_acceptance.json', 'reference/PersistentPrefix_FULL_acceptance.json')]",
 "('accepted_dependencies/PersistentPrefix_FULL_acceptance.json', 'reference/PersistentPrefix_FULL_acceptance.json'),\n        ('accepted_dependencies/AdaptiveThird_FULL_acceptance.json', 'reference/AdaptiveThird_FULL_acceptance.json')]",'Ninth current evidence protection'),
 op("binding['status'] == 'BOUND_ACCEPTED_CORE_IMPORTS'","binding['status'] == '"+C.dependency_binding_status+"'",'Strict current dependency status'),
 op("binding['source_bytes'] == plan['source_bytes'] == 12036","binding['source_bytes'] == plan['source_bytes'] == 16767",'Current target bytes'),
 count("source_inventory['accepted_import_module_count'] == ",14,15),count("source_inventory['target_closure_module_count'] == ",15,16),
 count("source_inventory['source_bytes'] == ",12036,16767),
 count("len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == ",14,15),
 count("inventory['accepted_dependency_modules'] == ",14,15),count("inventory['prospective_total_module_closure'] == ",15,16),
 op("['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'],\n         'Exact fourteen accepted imports and direct Prefix dependency'",
 "['P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001'],\n         'Exact fifteen accepted imports and direct Adaptive dependency'",'Exact direct import and closure'),
 op('All fourteen accepted rows','All fifteen accepted rows','Current import description'),
 count("import_receipt['accepted_dependency_modules'] == ",14,15),count("import_receipt['target_closure_modules'] == ",15,16),
 count("len(import_receipt['protected_files']) == ",28,30),
 count("requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == ",38,41),
 count("requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == ",37,41),
 count("len(destinations) == len({row['path'] for row in destinations}) == ",38,41),
 count("len(protected) == len({row['path'] for row in protected}) == ",38,41),
 count("requirements['accepted_dependencies'] == inputs['dependency_count'] == ",14,15),
 count("requirements['target_closure'] == inputs['complete_closure_count'] == ",15,16),
 op('Exact thirty-eight protected inputs, fourteen FULL imports and current review','Exact forty-one protected inputs, fifteen FULL imports and current review','Current protection description'),
 op('Exactly twenty-eight pair files, two tools and eight evidence files','Exactly thirty pair files, two tools and nine evidence files','Current exact protection union'),
 count("len(git_rows) == ",22,26),count("len(index['entries']) == ",22,26),count("transport['checkout']['unique_payloads'] == ",22,26),
 count("'accepted_dependency_modules': ",14,15),count("'complete_target_closure': ",15,16),count("'protected_paths': ",38,41)];
 deriveNineAlias(s,d,H,'require_actual_dependencies.py',extra);
 return s;
}