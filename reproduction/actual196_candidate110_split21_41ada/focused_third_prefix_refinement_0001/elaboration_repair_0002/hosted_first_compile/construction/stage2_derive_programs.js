function deriveFocused385Programs(state,d,H) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n',mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function add(p,raw,existing=false){f[p]={raw,pin:H.pinText(raw),existing};}
 function derive(p,extra=[],unchanged=false){
  let raw=d[p].raw;const original=raw,ops=[];
  function rep(before,after,label,required=false){if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error('Missing derivative span '+p+': '+label);return;}const offsets=[];let pos=0;while((pos=raw.indexOf(before,pos))!==-1){offsets.push(pos);pos+=before.length;}const before_pin=H.pinText(raw);raw=raw.split(before).join(after);ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:offsets,before_pin,after_pin:H.pinText(raw)});}
  if(!unchanged){for(const[a,b]of state.replacements)rep(a,b,'current source, protocol, path or authority identity');for(const op of extra)rep(...op);}
  let inverse=raw;
  for(const op of [...ops].reverse()){let delta=0;const afterOffsets=op.utf16_offsets_before.map(off=>{const at=off+delta;delta+=op.after.length-op.before.length;return at;});for(const at of afterOffsets.reverse()){if(inverse.slice(at,at+op.after.length)!==op.after)throw Error('Inverse offset '+p);inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);}}
  if(inverse!==original)throw Error('Inverse bytes '+p);
  add(p,raw,unchanged);const rec={schema:'p196.focused385.exact_program_derivative.v1',source_path:p,donor_commit:C.donor_commit,donor_pin:d[p].pin,current_pin:f[p].pin,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};state.derivations[p]=rec;add('derivations/'+p.replaceAll('/','__')+'.json',J(rec));
 }
 const g=d['require_actual_dependencies.py'].raw;
 const ps=g.indexOf("    need(contracts['schema']"),pe=g.indexOf("    for key, expected in contracts['source_api']",ps);
 const rs=g.indexOf("    need(root_review['source_commit']"),re=g.indexOf("    need(verification['schema']",rs);
 if(Math.min(ps,pe,rs,re)<0)throw Error('Exact API source boundaries');
 const peerAfter=String.raw`    need(contracts['schema'] == 'p196-adaptive-third-prefix-register-0001-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_TWO_SITE_REPAIR1_SOURCE_API' and
         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$' and
         source_review['schema'] == 'p196.independent.focused385.two_site_repair1.source_API.v1' and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and
         source_review['module'] == MODULE and source_review['namespace'] == plan['namespace'] and
         source_review['source']['sha256'] == plan['source_sha256'] and
         source_review['source']['bytes'] == plan['source_bytes'] and
         source_review['source']['git_blob'] == plan['source_git_blob'] and
         source_review['source_status'] == 'SOURCE_API_REVIEWED_UNCOMPILED' and
         source_review['compiled'] is False and source_review['object'] is None and
         source_review['full_kernel_acceptance'] is False and
         source_review['material_edit_count'] == 2 and
         source_review['all_24_declaration_headers_unchanged'] is True and
         source_review['all_7_definitions_unchanged'] is True and source_review['imports_unchanged'] is True and
         source_review['ordered_endpoints'] == plan['endpoints'] and len(plan['endpoints']) == 5 and
         source_review['accepted_existing_dependencies'] == 13 and source_review['pending_dependencies'] == 1 and
         source_review['prospective_imports'] == 14 and source_review['prospective_closure'] == 15 and
         source_review['current_PersistentPrefix_FULL_required'] is True and
         type(source_review['source_or_proof_execution_calls']) is int and
         source_review['source_or_proof_execution_calls'] == 0,
         'Exact current source/API record; historical pending Prefix premise resolved separately by genuine FULL')
`;
 const rootAfter=String.raw`    root_review_raw = read(package, root_contract['actual_review'])
    need(root_review == source_review and root_review_raw == source_review_raw and
         root_contract['accepted_commit'] == plan['source_api_review_commit'] == plan['Root_source_API_commit'] and
         plan['Root_source_api_review_sha256'] == plan['source_api_review_sha256'] and
         contracts['single_source_API_authority'] == {
             'authority_count': 1, 'aliases_one_exact_record': True, 'second_reviewer_claimed': False} and
         binding['source_API_authority_count'] == 1 and binding['source_API_roles_alias'] is True,
         'One genuine independent Root source/API authority, two exact declared aliases, no second reviewer fiction')
    prefix_contract = contracts['Prefix_FULL']
    prefix_full = json.loads(read(package, prefix_contract['actual_review']))
    need(prefix_contract['accepted_commit'] == binding['Prefix_FULL_commit'] == plan['Prefix_FULL_commit'] and
         prefix_contract['actual_review'] == binding['Prefix_FULL_review'] and
         prefix_contract['actual_review']['sha256'] == plan['Prefix_FULL_acceptance_sha256'] and
         prefix_full['schema'] == 'p196.root.persistent_prefix_register0001.repair1.full_acceptance.v1' and
         prefix_full['status'] == 'FULL' and prefix_full['full_kernel_acceptance'] is True and
         prefix_full['module'] == 'P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001' and
         prefix_full['source'] == prefix_contract['source'] and prefix_full['source']['bytes'] == 7545 and
         prefix_full['object'] == prefix_contract['object'] and prefix_full['object']['bytes'] == 344744 and
         prefix_full['compile']['returncode'] == prefix_full['same_object_kernel']['returncode'] ==
         prefix_full['fresh_imported_axiom_audit']['returncode'] == 0 and
         prefix_full['accepted_dependencies'] == 13 and prefix_full['total_closure'] == 14 and
         prefix_full['fresh_imported_axiom_audit']['endpoint_count'] == 5 and
         prefix_full['original_scope'] == {'original_requests': 1, 'decoder_invocations': 1,
             'archive_requests': 0, 'permanently_closed': True},
         'Genuine accepted current Prefix7545 source/object and closed original FULL custody')
    for key, expected in prefix_contract['required_fields'].items():
        need(key in prefix_full and type(prefix_full[key]) is type(expected) and
             prefix_full[key] == expected, 'Prefix FULL selector: ' + key)
`;
 const custodyBefore="        need(source_row == custody_by_name[name], 'Exact accepted custody row')";
 const custodyAfter=String.raw`        if name == prefix_full['module']:
            need(source_row == prefix_contract['accepted_row'] and
                 source_row['source_sha256'] == prefix_full['source']['sha256'] and
                 source_row['source_bytes'] == prefix_full['source']['bytes'] and
                 source_row['source_git_blob'] == prefix_full['source']['git_blob'] and
                 source_row['object_sha256'] == prefix_full['object']['sha256'] and
                 source_row['object_bytes'] == prefix_full['object']['bytes'] and
                 source_row['object_git_blob'] == prefix_full['object']['git_blob'],
                 'Additional genuine FULL Prefix source/object pair')
        else:
            need(source_row == custody_by_name[name], 'Exact unchanged accepted custody row')`;
 const verifiedBefore=String.raw`        need(row == projected and verification['source_modules_sha256'][name] == row['source_sha256'],
             'Accepted source/object row and original verification source')`;
 const verifiedAfter=String.raw`        need(row == projected and
             (name == prefix_full['module'] or verification['source_modules_sha256'][name] == row['source_sha256']),
             'Accepted source/object row bound to its genuine original verification or additional Prefix FULL')`;
 const countOps=[
 ["source_inventory['accepted_import_module_count'] == 13","source_inventory['accepted_import_module_count'] == 14"],
 ["source_inventory['target_closure_module_count'] == 14","source_inventory['target_closure_module_count'] == 15"],
 ["len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 13","len(source_rows) == len(original_by_name) == len(rows) == len(by_name) == 14"],
 ["inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14"],
 ["inventory['prospective_total_module_closure'] == 14","inventory['prospective_total_module_closure'] == 15"],
 ["['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],","['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'],"],
 ["import_receipt['schema'] == 'p196-candidate110-seven-cell-accepted-imports-v1'","import_receipt['schema'] == 'p196-adaptive-third-prefix-register-0001-accepted-imports-v1'"],
 ["import_receipt['accepted_dependency_modules'] == 13","import_receipt['accepted_dependency_modules'] == 14"],
 ["import_receipt['target_closure_modules'] == 14","import_receipt['target_closure_modules'] == 15"],
 ["len(import_receipt['protected_files']) == 26","len(import_receipt['protected_files']) == 28"],
 ["plan['protected_paths'] == 35","plan['protected_paths'] == 38"],
 ["binding['distinct_payloads'] == len(contents) == 35","binding['distinct_payloads'] == len(contents) == 37"],
 ["len(destinations) == len({row['path'] for row in destinations}) == 35","len(destinations) == len({row['path'] for row in destinations}) == 38"],
 ["len(protected) == len({row['path'] for row in protected}) == 35","len(protected) == len({row['path'] for row in protected}) == 38"],
 ["requirements['accepted_dependencies'] == inputs['dependency_count'] == 13","requirements['accepted_dependencies'] == inputs['dependency_count'] == 14"],
 ["requirements['target_closure'] == inputs['complete_closure_count'] == 14","requirements['target_closure'] == inputs['complete_closure_count'] == 15"],
 ["len(git_rows) == 20 and len(index['entries']) == 20","len(git_rows) == 22 and len(index['entries']) == 22"],
 ["transport['checkout']['unique_payloads'] == 20","transport['checkout']['unique_payloads'] == 22"],
 ["'accepted_dependency_modules': 13, 'complete_target_closure': 14","'accepted_dependency_modules': 14, 'complete_target_closure': 15"],
 ["'protected_paths': 35","'protected_paths': 38"],
 ["Exact thirteen accepted imports and direct Core dependency","Exact fourteen accepted imports and direct Prefix dependency"],
 ["All thirteen accepted rows already use their exact canonical runtime paths","All fourteen accepted rows use exact canonical runtime paths"],
 ["Exact thirty-five protected inputs, thirteen imports and fresh review","Exact thirty-eight protected inputs, fourteen FULL imports and current review"],
 ["Exactly twenty-six pair files, two tools and seven evidence files","Exactly twenty-eight pair files, two tools and eight evidence files"]
 ].map(([a,b])=>[a,b,'current exact dependency, protection or checkout cardinality',true]);
 derive('require_actual_dependencies.py',[
 ['== 7545','== '+C.source.bytes,'current target source byte size',true],
 [mapString(g.slice(ps,pe)),peerAfter,'actual focused385 source/API schema',true],
 [mapString(g.slice(rs,re)),rootAfter,'single source authority and genuine additional Prefix FULL',true],
 [custodyBefore,custodyAfter,'separate original common closure and additional Prefix custody',true],
 [verifiedBefore,verifiedAfter,'exact additional-source verification branch',true],
 ...countOps,
 ["        ('reviewed_input/"+C.name+".lean.txt', 'compile_source/"+C.name+".lean.txt')]",
  "        ('reviewed_input/"+C.name+".lean.txt', 'compile_source/"+C.name+".lean.txt'),\n        ('accepted_dependencies/PersistentPrefix_FULL_acceptance.json', 'reference/PersistentPrefix_FULL_acceptance.json')]",
  'additional FULL receipt protection',true]
 ]);
 const oi=JSON.parse(d['checkout_payload_index.json'].raw),ix=f['checkout_payload_index.json'].pin;
 derive('restore_inputs.py',[
 [d['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,'requirements digest',true],
 [d['checkout_payload_index.json'].pin.sha256,ix.sha256,'checkout index digest',true],
 ['CHECKOUT_INDEX_BYTES = '+d['checkout_payload_index.json'].pin.bytes,'CHECKOUT_INDEX_BYTES = '+ix.bytes,'checkout index bytes',true],
 ["CHECKOUT_TREE = '"+oi.git_tree+"'","CHECKOUT_TREE = '"+C.checkout.tree+"'",'checkout Git tree',true],
 ['== '+oi.total_payload_bytes,'== '+C.checkout.bytes,'checkout exact byte sum',true],
 ["len(index['entries']) == 20","len(index['entries']) == 22",'checkout entry count',true],
 ["index['entry_count'] == 20","index['entry_count'] == 22",'checkout entry count',true],
 ["len({x['path'] for x in rows}) == int('35') and len(contents) == int('35')","len({x['path'] for x in rows}) == int('38') and len(contents) == int('37')",'restoration path and payload counts',true],
 ["requirements['required_paths'] == int('35')","requirements['required_paths'] == int('38')",'required restoration path count',true],
 ["'source_object_import_pairs': 13","'source_object_import_pairs': 14",'accepted pairs',true],
 ["requirements['accepted_dependencies'] == 13 and requirements['target_closure'] == 14","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15",'closure',true]
 ]);
 derive('compile_source/harness/compile_new_module.py',[
 [d['compile_source/harness/execution_inputs.json'].pin.sha256,f['compile_source/harness/execution_inputs.json'].pin.sha256,'current execution-input digest',true],
 ['p196-candidate110-seven-cell-accepted-imports-v1','p196-adaptive-third-prefix-register-0001-accepted-imports-v1','current accepted import receipt schema',true],
 ['data["accepted_dependency_modules"]!=13 or data["target_closure_modules"]!=14','data["accepted_dependency_modules"]!=14 or data["target_closure_modules"]!=15','receipt closure',true],
 ['extra["dependency_count"]!=13 or extra["complete_closure_count"]!=14','extra["dependency_count"]!=14 or extra["complete_closure_count"]!=15','execution closure',true],
 ['len(rows)!=35 or len({row["path"] for row in rows})!=35','len(rows)!=38 or len({row["path"] for row in rows})!=38','protected source inputs',true]
 ]);
 derive('official/run_same_object.py',[
 ['SOURCE_BYTES = 7545','SOURCE_BYTES = '+C.source.bytes,'source size',true],
 ["inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14",'accepted closure',true],
 ["inventory['required_dependency_modules'] == 13","inventory['required_dependency_modules'] == 14",'required closure',true],
 ["inventory['prospective_total_module_closure'] == 14 and len(inventory['modules']) == 13","inventory['prospective_total_module_closure'] == 15 and len(inventory['modules']) == 14",'closure size',true],
 ['accepted 13 imports and additive 14-module closure','accepted 14 imports and additive 15-module closure','current scope',true],
 ['len(imported) == 13','len(imported) == 14','imported module set',true],
 ["int('35')","int('38')",'original protections',true],
 ["int('36')","int('39')",'compiled protections',true],
 ['len(closure) == 14','len(closure) == 15','closure size',true],
 ["plan['accepted_dependencies'] == 13 and plan['target_closure'] == 14","plan['accepted_dependencies'] == 14 and plan['target_closure'] == 15",'plan closure',true],
 ["int('58')","int('61')",'official protections',true]
 ]);
 derive('official/replay_owned_module.py',[],true);
 derive('workflow.yml.draft');derive('print_retained_diagnostics.py');derive('owned_decoder/decode_owned_original.js');
 state.files=f;return state;
}
