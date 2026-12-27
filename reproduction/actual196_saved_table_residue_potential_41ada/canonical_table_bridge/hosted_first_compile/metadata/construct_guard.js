function buildGuardAndContracts(S,D,I,H,U){
 const{put,patch,patchIf,clone,desc,pin,ren}=U;
 const g="require_actual_dependencies.py";
 const raw=S.raws[g].raw,a=raw.indexOf("    need(contracts['schema']"),b=raw.indexOf("    need(verification['schema']");
 if(a<0||b<a)throw Error("guard source/API span");
 const block=String.raw`    need(contracts['schema'] == 'p196-saved-table-canonical-path-0001-acceptance-contracts-v1' and
         contracts['source_api']['required_status'] == source_review['status'] ==
         'PASS_SAVED_TABLE_CANONICAL_PATH_0001_SOURCE_API' and
         source_review['module'] == MODULE and
         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and
         source_review['source'] == {'bytes':plan['source_bytes'],'sha256':plan['source_sha256'],
                                     'git_blob':plan['source_git_blob']},
         'Exact independent Root source/API acceptance for the unchanged new source')
    for label, record in (('source_api', source_review), ('source_api_evidence', api_evidence)):
        contract = contracts[label]
        for key, expected in contract['required_fields'].items():
            need(key in record and type(record[key]) is type(expected) and record[key] == expected,
                 'Exact source evidence selector: ' + label + '/' + key)
    need(contracts['source_api']['actual_review'] == binding['source_api_review'] ==
         {'path':'compile_source/independent_source_API_review.json',
          'sha256':plan['source_api_review_sha256'],
          'bytes':(package/'compile_source/independent_source_API_review.json').stat().st_size} and
         contracts['source_api_evidence']['actual_review'] == binding['source_api_evidence'] ==
         {'path':'compile_source/independent_Lean_API_evidence.json',
          'sha256':plan['source_api_evidence_sha256'],
          'bytes':(package/'compile_source/independent_Lean_API_evidence.json').stat().st_size},
         'Exact source/API and author evidence descriptors')
    root_contract = contracts['Root_source_api']
    root_review = json.loads(read(package, root_contract['actual_review']))
    need(root_contract['accepted_commit'] == plan['Root_source_API_commit'] and
         root_contract['actual_review'] == binding['Root_source_api_review'] ==
         {'path':'reference/current_Root_source_API_review.json',
          'sha256':plan['Root_source_api_review_sha256'],
          'bytes':(package/'reference/current_Root_source_API_review.json').stat().st_size} and
         root_review == source_review and plan['source_API_roles_alias_one_exact_Root_record'] is True,
         'Two named evidence roles intentionally alias the one genuine independent Root review')
    for key, expected in root_contract['required_fields'].items():
        need(key in root_review and type(root_review[key]) is type(expected) and root_review[key] == expected,
             'Root source/API selector: ' + key)
    need(root_review['ordered_endpoints'] == plan['endpoints'] and
         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_endpoint_axioms'] is None and
         root_review['actual_object'] is None and root_review['compiled'] is False and
         root_review['full_kernel_acceptance'] is False and root_review['resource_proposal'] ==
         {'compile_seconds':120,'kernel_seconds':120,'audit_seconds':60,
          'address_space_bytes':8589934592,'threads':1,'stack_kib':262144,'warnings_fatal':True},
         'Uncompiled target scope and exact accepted proposed process bounds')
    residue_contract = contracts['accepted_residue']
    residue_full = json.loads(read(package, residue_contract['Root_FULL']))
    residue_peer = json.loads(read(package, residue_contract['independent_actual_review']))
    for label, record in (('Root_required_fields', residue_full), ('peer_required_fields', residue_peer)):
        for key, expected in residue_contract[label].items():
            need(key in record and type(record[key]) is type(expected) and record[key] == expected,
                 'Accepted Residue selector: ' + label + '/' + key)
    need(residue_full['source'] == residue_peer['source'] == residue_contract['source'] and
         residue_full['object'] == residue_peer['object'] == residue_contract['object'] and
         residue_full['actual'] == residue_peer['actual'] == residue_contract['actual'] and
         residue_full['independent_actual']['review']['sha256'] ==
         residue_contract['independent_actual_review']['sha256'] and
         api_evidence['same_imported_residue'] == residue_full['source'] and
         root_review['residue_source_sha256'] == residue_full['source']['sha256'] and
         root_review['accepted_imports'] == 13 and root_review['pending_imports'] == 1 and
         root_review['required_imports'] == 14 and root_review['prospective_target_closure'] == 15 and
         binding['historical_source_API_pending_slot_resolved_by_Residue_FULL'] is True,
         'Genuine later FULL resolves the one historical pending import without rewriting that review')
`;
 patch(g,raw.slice(a,b),block,1,"bind actual canonical source/API schema and genuine Residue FULL; retain original proof controls");
 for(const[a,b]of[
 ["binding['source_bytes'] == plan['source_bytes'] == 33046","binding['source_bytes'] == plan['source_bytes'] == 13142"],
 ["source_inventory['accepted_import_module_count'] == 13","source_inventory['accepted_import_module_count'] == 14"],
 ["source_inventory['target_closure_module_count'] == 14","source_inventory['target_closure_module_count'] == 15"],
 ["source_inventory['source_bytes'] == 33046","source_inventory['source_bytes'] == 13142"],
 ["len(rows) == len(by_name) == 13","len(rows) == len(by_name) == 14"],
 ["inventory['accepted_dependency_modules'] == 13","inventory['accepted_dependency_modules'] == 14"],
 ["inventory['prospective_total_module_closure'] == 14","inventory['prospective_total_module_closure'] == 15"],
 ["['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']","['P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001']"],
 ["'Exact thirteen accepted imports and direct Core dependency'","'Exact fourteen accepted imports and direct Residue dependency'"],
 ["'All thirteen accepted rows already use their exact canonical runtime paths'","'All fourteen accepted rows use exact canonical runtime paths'"],
 ["        need(source_row == custody_by_name[name], 'Exact accepted custody row')",
  "        if name != residue_full['module']:\n            need(source_row == custody_by_name[name], 'Exact unchanged accepted Core custody row')\n        else:\n            for role in ('source', 'object'):\n                need(source_row[role + '_sha256'] == residue_full[role]['sha256'] and\n                     source_row[role + '_bytes'] == residue_full[role]['bytes'] and\n                     source_row[role + '_git_blob'] == residue_full[role]['git_blob'],\n                     'Exact genuinely accepted Residue source/object row')"],
 ["verification['source_modules_sha256'][name] == row['source_sha256']","(name == residue_full['module'] or verification['source_modules_sha256'][name] == row['source_sha256'])"],
 ["{row['path']: row for row in import_receipt['protected_files']} == accepted_files","{row['path']: row for row in import_receipt['protected_files']} ==\n         {path: row for path, row in accepted_files.items() if path not in\n          {str(ROOT / by_name[residue_full['module']][role]) for role in ('source', 'object')}}"],
 ["plan['protected_paths'] == 36","plan['protected_paths'] == 40"],
 ["len(contents) == 36","len(contents) == 39"],
 ["len({row['path'] for row in destinations}) == 36","len({row['path'] for row in destinations}) == 40"],
 ["len({row['path'] for row in protected}) == 36","len({row['path'] for row in protected}) == 40"],
 ["inputs['dependency_count'] == 13","inputs['dependency_count'] == 14"],
 ["inputs['complete_closure_count'] == 14","inputs['complete_closure_count'] == 15"],
 ["'Exact thirty-six protected inputs, thirteen imports and fresh review'","'Exact forty protected inputs, fourteen imports and current reviews'"],
 ["('reviewed_input/SavedTableCanonicalPath0001.lean.txt', 'compile_source/SavedTableCanonicalPath0001.lean.txt')]",
  "('reviewed_input/SavedTableCanonicalPath0001.lean.txt', 'compile_source/SavedTableCanonicalPath0001.lean.txt'),\n        ('accepted_dependencies/residue_root_full_acceptance.json', 'reference/residue_root_full_acceptance.json'),\n        ('accepted_dependencies/residue_independent_actual_review.json', 'reference/residue_independent_actual_review.json')]"],
 ["'Exactly twenty-six pair files, two tools and eight evidence files'","'Exactly twenty-eight pair files, two tools and ten evidence files'"],
 ["len(git_rows) == 21 and len(index['entries']) == 21","len(git_rows) == 24 and len(index['entries']) == 24"],
 ["transport['checkout']['unique_payloads'] == 21","transport['checkout']['unique_payloads'] == 24"],
 ["'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'","'PASS_EXACT_ACCEPTED_CORE_AND_RESIDUE_IMPORT_BINDING'"],
 ["'accepted_dependency_modules': 13, 'complete_target_closure': 14","'accepted_dependency_modules': 14, 'complete_target_closure': 15"],
 ["'protected_paths': 36","'protected_paths': 40"]
 ])patch(g,a,b,null,"current import/protection scope preserving thirteen-module original receipt");
 const api=I["Root_source_API_review.json"].value,full=I["Residue_Root_FULL.json"].value,peer=I["Residue_independent_actual_review.json"].value;
 const apiKeys=["schema","status","module","reviewed_commit","source","ordered_endpoints","endpoint_count","accepted_imports","pending_imports","required_imports","prospective_target_closure","Ready_is_derived","additional_table_correspondence_premise","optional_center_preserved_exactly","terminal_extra_appended_once","canonical_signed_delay_preserved","prior_residue_theorem_reused","old_finite_predicate_replays","physical_evaluations","compiler_calls","kernel_calls","original_calls","decoder_calls","ref_mutations","actual_object","full_kernel_acceptance","source_status","compiled","source_only","execution_authorized"];
 const fields=Object.fromEntries(apiKeys.map(k=>[k,api[k]]));
 const A=clone(D["acceptance_contracts.json"].value);
 A.schema=ren(A.schema);A.source_api={required_status:api.status,required_subject_commit:S.sourceCommit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:fields};
 A.Root_source_api={accepted_commit:S.RootCommit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:fields};
 A.source_api_evidence={actual_review:desc("compile_source/independent_Lean_API_evidence.json"),required_fields:Object.fromEntries(["schema","same_imported_residue","canonical_Core","all_old_proof_and_finite_comparison_replays","source_only"].map(k=>[k,I["source_API_evidence.json"].value[k]]))};
 A.source_inventory=desc("reference/accepted_source_inventory.json");
 A.accepted_residue={Root_commit:"2373d53476c735941d79b3a6795c1d7b9c4d4098",Root_FULL:desc("reference/residue_root_full_acceptance.json"),
 independent_actual_commit:"e67237b602dc55e0b4db365ce80bf8d5eb06c8a3",independent_actual_review:desc("reference/residue_independent_actual_review.json"),
 source:full.source,object:full.object,actual:full.actual,
 Root_required_fields:Object.fromEntries(["schema","status","module","source","object","actual","accepted_dependencies","total_closure","full_kernel_acceptance","Root_full_acceptance","source_unchanged","same_object_bytes_verified","original_scope_closed","decoder_scope_closed","archive_requests","P196"].map(k=>[k,full[k]])),
 peer_required_fields:Object.fromEntries(["status","module","source","object","actual","accepted_dependencies","complete_closure","compiler_status","compiler_returncode","kernel_status","kernel_returncode","fresh_axiom_audit_status","fresh_axiom_audit_returncode","endpoint_count","ordered_axioms","only_allowed_axioms","sorryAx_present","same_object_bytes_verified","same_source_bytes_verified","full_kernel_acceptance","original_permanently_closed","decoder_permanently_closed","archive_requests"].map(k=>[k,peer[k]]))};
 put("acceptance_contracts.json",A);
 const bnd=clone(D["dependency_binding.json"].value);
 Object.assign(bnd,{schema:ren(bnd.schema),source_commit:S.sourceCommit,module:S.module,source_sha256:S.source.sha256,source_bytes:S.source.bytes,
 accepted_dependencies:14,target_closure:15,protected_paths:40,distinct_payloads:39,source_api_review:desc("compile_source/independent_source_API_review.json"),
 Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:S.RootCommit,
 source_api_evidence:desc("compile_source/independent_Lean_API_evidence.json"),
 original_source_inventory_sha256:pin("reference/accepted_source_inventory.json").sha256,runtime_inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,
 accepted_module_pins:Object.fromEntries(S.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),
 historical_source_API_pending_slot_resolved_by_Residue_FULL:true,residue_Root_FULL_commit:A.accepted_residue.Root_commit});
 put("dependency_binding.json",bnd);
 return S;
}