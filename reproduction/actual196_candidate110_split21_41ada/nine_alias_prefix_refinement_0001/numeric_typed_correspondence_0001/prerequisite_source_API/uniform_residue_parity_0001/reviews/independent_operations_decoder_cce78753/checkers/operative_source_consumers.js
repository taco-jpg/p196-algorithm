return function inspectUniformOperativeSource(input){
 const rows=[],E=input.envelopes,R=p=>E[p].raw,J=p=>E[p].data;
 const eq=(id,a,b)=>rows.push({id,status:JSON.stringify(a)===JSON.stringify(b)?"PASS":"FAIL",actual:a,expected:b});
 const has=(p,id,s)=>eq(p+"/"+id,R(p).includes(s),true);
 const plan=J("plan.json"),req=J("requirements.json"),ct=J("compile_source/first_compile_contract.json"),cfg=J("metadata/current_construction_config.json"),pin=p=>input.files[p].pin;
 const specs={
 "compile_source/harness/compile_new_module.py":{
 receipt_pin:'if sha(rp)!="'+pin("accepted_imports.json").sha256+'"',
 input_pin:'if sha(extra_path)!="'+pin("compile_source/harness/execution_inputs.json").sha256+'"',
 receipt_schema:'data["schema"]!="'+J("accepted_imports.json").schema+'"',
 receipt_status:'data["status"]!="FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS"',
 receipt_scope:'data["accepted_dependency_modules"]!=13 or data["target_closure_modules"]!=14',
 import_paths:'if len(rows)!=26 or len({row["path"] for row in rows})!=26',
 input_status:'extra["status"]!="FROZEN_ACCEPTED_IMPORTS_ONLY"',
 input_scope:'extra["dependency_count"]!=13 or extra["complete_closure_count"]!=14',
 protections:'if len(rows)!=35 or len({row["path"] for row in rows})!=35',
 target_protected:'checked[str(target)]=sha(target)',
 target_allowlist:'if args.module not in {"'+plan.module+'"}',
 compiler_pin:'if sha(LEAN)!="'+plan.runtime.compiler_sha256+'"',
 fatal_warnings:'"-DwarningAsError=true"',one_thread:'"-j1"'},
 "restore_inputs.py":{
 requirements_pin:"REQUIREMENTS_SHA = '"+pin("requirements.json").sha256+"'",
 index_pin:"CHECKOUT_INDEX_SHA = '"+pin("checkout_payload_index.json").sha256+"'",
 strict_status:"requirements['status'] == '"+req.status+"'",
 source_API_bound:"requirements['source_api_review_pending'] is False",
 scope:"requirements['accepted_dependencies'] == 13 and requirements['target_closure'] == 14",
 checkout_count:"len(index['entries']) == 20",
 index_schema:"index['schema'] == '"+J("checkout_payload_index.json").schema+"'",
 git_width:"re.fullmatch('[0-9a-f]{40}', row['blob'])",
 maximum_checkout:"row['bytes'] <= 800836",
 downloader_alias:"self.package / 'helpers/download_bootstrap_artifacts.py'",
 runtime_alias:"self.package / 'helpers/restore_runtime_portable.py'",
 readiness:"ready['status'] == 'READY_PINNED_TOOLS_ONLY'",
 no_readiness_proofs:"ready['p196_compilations'] == ready['p196_replays'] == 0"},
 "install_new_source.py":{
 contract_pin:"hexdigest()=='"+pin("compile_source/first_compile_contract.json").sha256+"'",
 schema:"contract['schema']=='"+ct.schema+"'",
 status:"contract['status']=='"+ct.status+"'",
 parent:"contract['source_boundary_commit']=='"+plan.compile_preparation_commit+"'",
 API_status:"contract['source_review_status']=='"+ct.source_review_status+"'",
 paths:"contract['protected_paths']==35",
 source:"contract['source_sha256']=='"+plan.source_sha256+"'",
 target_absent:"not target.exists() and not target.with_suffix('.olean').exists()",
 evidence_exact:"dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw",
 exclusive_write:"with dst.open('xb')as f"},
 "require_actual_dependencies.py":{
 schema:"binding['schema'] == '"+J("dependency_binding.json").schema+"'",
 status:"binding['status'] == 'BOUND_ACCEPTED_CORE_IMPORTS'",
 contract_schema:"contracts['schema'] == '"+J("acceptance_contracts.json").schema+"'",
 peer_schema:"source_review['schema'] == '"+cfg.source_API_schema+"'",
 root_schema:"root_review['schema'] == '"+cfg.Root_source_API_schema+"'",
 peer_status:"source_review['status'] == '"+cfg.source_API_status+"'",
 root_status:"root_review['status'] == '"+cfg.Root_source_API_status+"'",
 peer_commit:"plan['source_api_review_commit'] == '"+plan.source_api_review_commit+"'",
 root_commit:"plan['Root_source_API_commit'] == '"+plan.Root_source_API_commit+"'",
 source_inventory_schema:"source_inventory['schema'] == '"+J("reference/accepted_source_inventory.json").schema+"'",
 distinct_authorities:"root_review_raw != source_review_raw",
 pairs:"len(by_name) == 13",closure:"inventory['prospective_total_module_closure'] == 14",
 direct_import:"['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']",
 protections:"plan['protected_paths'] == 35",checkout:"len(git_rows) == 20 and len(index['entries']) == 20"},
 "run_first_compile.py":{
 plan_pin:"PLAN_SHA = '"+pin("plan.json").sha256+"'",
 plan_status:"plan['status'] == '"+plan.status+"'",
 paths:"PROTECTED_COUNT = 35",
 direct_import:"direct == inventory['direct_p196_imports'] ==\n         ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']",
 import_count:"inventory['required_dependency_modules'] == 13",
 closure:"inventory['prospective_total_module_closure'] == 14",
 parent_commit:"parent_inventory['commit'] == plan['compile_preparation_commit']",
 parent_prefix:"parent_inventory['prefix'] == plan['parent_source_prefix']",
 parent_count:"len(parent_inventory['files']) == 4",
 manifest_schema:"manifest['schema'] == '"+J("source_manifest.json").schema+"'",
 source_API_pin:"plan['source_api_review_sha256'] == '"+plan.source_api_review_sha256+"'",
 source_pin:"plan['source_sha256'] == '"+plan.source_sha256+"'",
 source_bytes:"plan['source_bytes'] == 105357",
 endpoint_count:"plan['endpoint_count'] == 1",
 endpoint:"plan['endpoints'] == "+JSON.stringify(plan.endpoints),
 compile_limit:"plan['first_timeout_seconds'] == 120",
 official_limits:"plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}",
 memory:"plan['address_space_limit_bytes'] == 8589934592",
 source_unchanged:"plan['target_source_modified_for_audit'] is False",
 first_push:"env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1'",
 head_width:"re.fullmatch('[0-9a-f]{40}', head)",
 parent_width:"re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent'])",
 sole_parent:"[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]",
 sole_run:"len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching)",
 decoder_gate:"review['diagnostic_role_count'] == 37 and review['decoder_evaluation_calls'] == 0",
 new_roots:"not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists()",
 restore_status:"restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'",
 install_status:"installation['status'] == 'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL'",
 compile_outer:"child(plan['compiler_command'], STATE / 'compile_helper.log', 180, sanitized_environment())",
 official_outer:"child(command, STATE / 'official_wrapper.log', 240, sanitized_environment())",
 fresh_endpoint:"official['fresh_imported_axiom_audits'] == 1 and official['fresh_endpoint_audits'] == 1",
 actual_pending:"official['independent_actual_acceptance_pending'] is True and official['root_full_acceptance'] is False"},
 "official/run_same_object.py":{
 source_pin:"SOURCE_SHA = '"+plan.source_sha256+"'",source_bytes:"SOURCE_BYTES = 105357",
 helper_pin:"HELPER_SHA = '"+pin("official/replay_owned_module.py").sha256+"'",
 endpoint:'["saved_alias_pair_counts_differ"]',endpoint_count:"endpoint['endpoint_count'] == 1",
 review_status:"'"+plan.required_review_status+"'",
 successful_compile:"cr['status'] == 'COMPILER_SUCCESS'",compile_limit:"cr['timeout_seconds'] == 120",
 no_prior_build:"cr['official_replay'] is False and cr['old_import_build'] is False",
 originals:"len(original) == len(inputs['protected_files']) == int('35')",
 compile_protections:"len(original) == int('36')",official_protections:"len(before) == int('58')",
 invocation_count:"fresh_endpoint_audits=1",report_count:"'fresh_endpoint_audits': 1",
 helper_rebinding:"helper.TARGETS = {NAME:",closure:"helper.closure(MODULE) == closure",
 stage_count:"len(steps) == 2",axiom_allowlist:"set(axioms) <= ALLOWED_AXIOMS",audit_order:"order == endpoints",
 fresh_query:"query = 'import ' + MODULE",new_attempt:"not G.exists() and not G.is_symlink()",
 Root_pending:"'root_full_acceptance': False"}
 };
 for(const [p,items] of Object.entries(specs))for(const [id,s] of Object.entries(items))has(p,id,s);
 const workflow=R("workflow.yml.draft"),start=workflow.indexOf("          sparse-checkout: |"),sparse=workflow.slice(start,workflow.indexOf("      - name:",start));
 for(const p of [plan.package,plan.parent_source_prefix,".github/workflows"])eq("workflow/sparse/"+p,sparse.split("\n").map(s=>s.trim()).includes(p),true);
 for(const s of ["contents: read","actions: read","cancel-in-progress: false","fetch-depth: 2","persist-credentials: false","retention-days: 30"])has("workflow.yml.draft",s,s);
 eq("workflow/single_coordinator",(workflow.match(/python3 -B -E "\$PACKAGE\/run_first_compile\.py"/g)||[]).length,1);
 eq("workflow/always_diagnostics_and_retention",(workflow.match(/if: always\(\)/g)||[]).length,2);
 eq("workflow/no_secondary_trigger_or_write_permissions",/workflow_dispatch|schedule:|workflow_run:|contents: write|actions: write/.test(workflow),false);
 return {schema:"p196.independent.uniform_residue_parity.operative_literal_checks.v1",scope:"Current consumer literals and current data; exact derivative and donor behavior reviews adopted without replay.",rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,subject_calls:0,prior_validators_replayed:0};
};
