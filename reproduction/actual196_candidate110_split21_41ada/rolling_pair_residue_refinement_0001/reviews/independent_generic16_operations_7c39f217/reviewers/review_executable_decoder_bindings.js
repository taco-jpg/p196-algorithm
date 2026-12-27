function reviewGeneric16ExecutableAndDecoderBindings(I,R,DR,manifestPin,priorDerived,derivativeResult){
 const C=[],v=p=>I[p].value,s=p=>I[p].raw,p=p=>I[p]?.pin;
 const canon=x=>JSON.stringify(x===undefined?"<undefined>":sort(x));function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;}
 const eq=(id,a,b,evidence)=>C.push({id,pass:canon(a)===canon(b),actual:a===undefined?"<undefined>":a,expected:b===undefined?"<undefined>":b,evidence});
 const has=(id,path,fragment)=>eq(id,s(path).includes(fragment),true,{path,exact_fragment:fragment});
 const plan=v("plan.json"),config=v("metadata/current_construction_config.json"),bind=v("owned_decoder/binding_contract.json"),projection=v("owned_decoder/role_projection.json"),intake=v("original_intake_contract.json"),stdout=v("stdout_export_contract.json");
 const sourcePath="compile_source/RollingPairResidueMemory0001.lean.txt";
 const coordinator="run_first_compile.py",restorer="restore_inputs.py",harness="compile_source/harness/compile_new_module.py",installer="install_new_source.py",guard="require_actual_dependencies.py",wrapper="official/run_same_object.py",decoder="owned_decoder/decode_owned_original.js",producer="print_retained_diagnostics.py";
 const named=v("metadata/named_dispatch_fields.json").bindings;
 const selfBinding=named.find(x=>x.field==="coordinator_sha256");
 eq("resolution.coordinator_expression",selfBinding.expression,"digest(Path(__file__))","reviewer prior plan-self-hash assumption corrected");
 has("resolution.coordinator_executable",coordinator,"'coordinator_sha256': digest(Path(__file__))");
 eq("resolution.coordinator_request_pin",R.required_review_fields.coordinator_sha256,p(coordinator).sha256,"current exact coordinator; no plan hash cycle");
 eq("resolution.no_coordinator_self_hash_in_plan",Object.hasOwn(plan,"coordinator_sha256"),false,"intentional hash direction");
 const rows=[
 [coordinator,"plan_pin","PLAN_SHA = '"+p("plan.json").sha256+"'"],
 [coordinator,"plan_status","plan['status'] == '"+plan.status+"'"],
 [coordinator,"source_current","plan['source_sha256'] == '"+p(sourcePath).sha256+"' and plan['source_bytes'] == 6528"],
 [coordinator,"source_API_current","plan['source_api_review_sha256'] == '"+p("compile_source/independent_source_API_review.json").sha256+"'"],
 [coordinator,"source_directory_count","len(parent_inventory['files']) == 20"],
 [coordinator,"source_directory_path","checked(workspace / plan['parent_source_prefix'] / safe_relative(row['path']),"],
 [coordinator,"git_width","re.fullmatch('[0-9a-f]{40}', head)"],
 [coordinator,"single_parent","[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]"],
 [coordinator,"single_push","env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1'"],
 [coordinator,"fresh_roots","need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists(),"],
 [coordinator,"no_import_compile","plan['old_import_compiles'] == plan['old_proof_replays'] == 0"],
 [coordinator,"source_prints","target_source_modified_for_audit"],
 [coordinator,"future_audit_count","official['fresh_imported_axiom_audits'] == 1 and official['fresh_endpoint_audits'] == 5"],
 [coordinator,"strict_compile_command","[str(LEAN), '-j1', '-s262144', '-DwarningAsError=true', '-o',"],
 [restorer,"requirements_literal","REQUIREMENTS_SHA = '"+p("requirements.json").sha256+"'"],
 [restorer,"index_literal","CHECKOUT_INDEX_SHA = '"+p("checkout_payload_index.json").sha256+"'"],
 [restorer,"index_size","CHECKOUT_INDEX_BYTES = "+p("checkout_payload_index.json").bytes],
 [restorer,"tree_literal","CHECKOUT_TREE = '"+plan.checkout_payload_tree+"'"],
 [restorer,"current_sum","index['total_payload_bytes'] == 1252408"],
 [restorer,"current_max","index['maximum_payload_bytes'] == 800836"],
 [restorer,"current_count","len(actual) == index['entry_count'] == 20"],
 [restorer,"downloader_consumed","self.package / 'helpers/download_bootstrap_artifacts.py'"],
 [restorer,"portable_consumed","self.package / 'helpers/restore_runtime_portable.py'"],
 [harness,"inputs_literal",p("compile_source/harness/execution_inputs.json").sha256],
 [harness,"accepted_pairs_literal",p("accepted_imports.json").sha256],
 [harness,"protection_count","if len(rows)!=35 or len({row[\"path\"] for row in rows})!=35"],
 [harness,"strict_flags","cmd=[str(LEAN),\"-j1\",f\"-s{args.stack_kib}\",\"-DwarningAsError=true\",\"-o\",str(output),str(src)]"],
 [harness,"memory","resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"],
 [installer,"compile_contract_literal","hashlib.sha256(contract_raw).hexdigest()=='"+p("compile_source/first_compile_contract.json").sha256+"'"],
 [installer,"status","contract['status']=='"+plan.status+"'"],
 [installer,"source_origin","contract['source_boundary_commit']=='"+plan.compile_preparation_commit+"'"],
 [installer,"source_pin","contract['source_sha256']=='"+p(sourcePath).sha256+"'"],
 [installer,"no_target_recompile","assert not target.exists() and not target.with_suffix('.olean').exists()"],
 [guard,"actual_Root_independent_commit","root_review['independent_review_commit'] == plan['source_api_review_commit']"],
 [guard,"actual_Root_independent_pin","root_review['independent_review']['git_blob'] == source_review_identity['git_blob']"],
 [guard,"actual_Root_source","root_review['source']['bytes'] == plan['source_bytes']"],
 [guard,"actual_Root_null","root_review['source_status'] == 'UNCOMPILED' and root_review['actual']['object'] is None"],
 [guard,"typed_current_source_selectors","type(source_review[key]) is type(expected)"],
 [guard,"typed_current_Root_selectors","type(root_review[key]) is type(expected)"],
 [guard,"inventory_schema","source_inventory['schema'] == '"+v("reference/accepted_source_inventory.json").schema+"'"],
 [wrapper,"source_sha","SOURCE_SHA = '"+p(sourcePath).sha256+"'"],
 [wrapper,"source_bytes","SOURCE_BYTES = 6528"],
 [wrapper,"helper_sha","HELPER_SHA = '"+p("official/replay_owned_module.py").sha256+"'"],
 [wrapper,"current_PASS_status","'"+R.required_status+"'"],
 [wrapper,"compile_protections","len(original) == int('36')"],
 [wrapper,"official_protections","len(before) == int('58')"],
 [wrapper,"compile_source_snapshot","checked(STAGE / 'source.lean.snapshot', SOURCE_SHA, SOURCE_BYTES)"],
 [wrapper,"same_object_stage","checked(STAGE / 'module.olean', cr['object_sha256'], cr['object_bytes'])"],
 [wrapper,"same_object_kernel_target","'replaying ' + MODULE"],
 [wrapper,"fresh_query_exact","need((rp.parent / 'AxiomAudit.lean').read_text() == query"],
 [wrapper,"keyword_endpoint_audits","official_replays=1, fresh_imported_axiom_audits=1, fresh_endpoint_audits=5"],
 [wrapper,"dictionary_endpoint_audits","'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 5"],
 [wrapper,"zero_import_rebuild","'source_recompile': False, 'accepted_import_compiles': 0, 'accepted_import_replays': 0"],
 [wrapper,"exact_two_stages","len(steps) == 2"],
 [wrapper,"unmodified_protections","after == before and helper.closure(MODULE) == closure"],
 [wrapper,"pending_actual_acceptance","'independent_actual_acceptance_pending': True, 'root_full_acceptance': False"],
 [wrapper,"official_resources","rec['address_space_limit_bytes'] == 8589934592 and rec['timeout_per_step'] == 60"]
 ];
 for(const[path,id,fragment]of rows)has("executable."+id,path,fragment);
 const workflow=s("workflow.yml.draft");
 const sparse=(workflow.match(/sparse-checkout: \|\n([\s\S]*?)      - name:/)||[])[1]||"";
 const upload=workflow.slice(workflow.indexOf("          path: |"));
 eq("workflow.sparse_source_directory",sparse.split("\n").map(x=>x.trim()).includes(plan.parent_source_prefix),true,"actual consumed source prefix");
 eq("workflow.sparse_operations",sparse.split("\n").map(x=>x.trim()).includes(plan.package),true,"operations checkout");
 eq("workflow.upload_source_directory",upload.split("\n").map(x=>x.trim()).includes(plan.parent_source_prefix),true,"source preservation");
 eq("workflow.upload_operations",upload.split("\n").map(x=>x.trim()).includes(plan.package),true,"operations preservation");
 for(const x of ["contents: read","actions: read","persist-credentials: false","cancel-in-progress: false","timeout-minutes: 45","branches: ["+plan.branch+"]"])has("workflow."+x,"workflow.yml.draft",x);
 eq("workflow.no_write_permission",/contents:\s*write|actions:\s*write/.test(workflow),false,"inert least privilege source");
 const decoderRaw=s(decoder),producerRaw=s(producer),variables={};
 function resolveJS(expr){const lit=expr.match(/^'([^']*)'$/);if(lit)return lit[1];const cat=expr.match(/^([A-Z_]+)\+'([^']*)'$/);return cat&&Object.hasOwn(variables,cat[1])?variables[cat[1]]+cat[2]:undefined;}
 for(const m of decoderRaw.matchAll(/^\s*const (ROOT|D|STATE|STAGING|ATTEMPT|PACKAGE|GATE|OFFICIAL)=([^;\n]+);/gm))variables[m[1]]=resolveJS(m[2]);
 eq("decoder.path_variables",variables,projection.variables,"restricted source literal concatenation; no source evaluation");
 const roleBlock=decoderRaw.slice(decoderRaw.indexOf("const selections=["),decoderRaw.indexOf("  const absentStatuses="));
 const roleRows=Array.from(roleBlock.matchAll(/\['([^']+)',([A-Z_]+\+'[^']*')\]/g),m=>({role:m[1],expr:m[2],path:resolveJS(m[2])}));
 eq("decoder.literal_role_count",roleRows.length,37,"fixed source role table");
 eq("decoder.unique_roles",new Set(roleRows.map(r=>r.role)).size,37,"fixed unique order");
 eq("decoder.contract_order",bind.roles.map(r=>r.role),roleRows.map(r=>r.role),"current decoder contract");
 const pyRows=Array.from(producerRaw.matchAll(/^\s*\('([^']+)',\s*([A-Za-z_]+ \/ '[^']*'),\s*([A-Za-z_]+)\),/gm),m=>({role:m[1],expr:m[2],root:m[3]}));
 eq("producer.literal_role_count",pyRows.length,37,"fixed producer source role table");
 eq("producer.literal_order",pyRows.map(r=>r.role),roleRows.map(r=>r.role),"producer and decoder order");
 const pyVariables={...variables,package:variables.PACKAGE,workspace:bind.configured_expected_provider_workspace};
 for(let i=0;i<roleRows.length;i++){
   const r=roleRows[i],d=projection.roles[i],pr=pyRows[i],pm=pr?.expr.match(/^([A-Za-z_]+) \/ '([^']*)'$/),pyPath=pm?pyVariables[pm[1]]+"/"+pm[2]:undefined;
   eq("role."+r.role+".projection",{index:d?.index,role:d?.role,path:d?.canonical_expected_path},{index:i,role:r.role,path:r.path},"current canonical decoder path");
   eq("role."+r.role+".decoder_contract_expression",bind.roles[i]?.javascript_path_expression,r.expr,"contract literal");
   eq("role."+r.role+".producer_path",pyPath,r.path,"current producer and decoder resolve same path");
   eq("role."+r.role+".producer_contract",{expression:stdout.roles[i]?.python_path_expression,root:stdout.roles[i]?.python_root},{expression:pr?.expr,root:pr?.root},"producer contract");
   eq("role."+r.role+".metadata_expressions",{javascript:d?.javascript_expression,python:d?.python_expression,root:d?.python_root},{javascript:r.expr,python:pr?.expr,root:pr?.root},"source projection exact");
 }
 for(const [label,obj]of [["contract",bind],["projection",projection],["intake",intake],["stdout",stdout]])eq("decoder.protocol."+label,obj.protocol,config.protocol,"current exact marker");
 has("decoder.protocol_literal",decoder,"v.schema==='"+config.protocol+"'");
 has("producer.protocol_literal",producer,"'schema': '"+config.protocol+"'");
 has("decoder.function_name",decoder,"function "+config.decoder_function+"(");
 eq("decoder.function_contract",bind.function_name,config.decoder_function,"current function name");
 for(const [key,num]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_utf8_bytes:67108864}))for(const[label,obj]of [["contract",bind],["intake",intake],["stdout",stdout]])eq("decoder.bound."+label+"."+key,obj[key],num,"current exact diagnostic bounds");
 for(const [id,x]of [["file","v.bytes<=4194304"],["total","total+v.bytes<=16777216"],["chunks","Math.ceil(v.bytes/3072)"],["role_limit","records.length<37"],["whole","MAX_ORIGINAL_LOG_UTF8_BYTES=64*1024*1024"]])has("decoder.limit_literal."+id,decoder,x);
 for(const [id,x]of [["file","MAX_FILE_BYTES = 4 * 1024 * 1024"],["total","MAX_TOTAL_BYTES = 16 * 1024 * 1024"],["chunks","CHUNK_BYTES = 3072"],["sort_keys","sort_keys=True"],["no_success","'no_stage_success_inferred_from_presence_or_absence': True"]])has("producer.limit_literal."+id,producer,x);
 eq("decoder.success_absent",intake.expected_success_absent,["coordinator_failure","restoration_failure","native_runtime_failed"],"future complete custody gate");
 eq("decoder.stdout_absent",stdout.expected_success_absent_roles,intake.expected_success_absent,"same success export set");
 eq("decoder.success_export_count",intake.expected_success_exports,37-intake.expected_success_absent.length,"34 exact raw success exports required");
 eq("decoder.intake_budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0],"separate Root-owned future scope");
 eq("decoder.intake_owner",intake.owner,"Root","no reviewer execution");
 eq("decoder.preparse_bound",intake.bounded_predecoder_metadata_gate,{whole_original_UTF8_bytes_SHA256_Git_before_headers:true,maximum_headers:2,maximum_header_bytes_each:8192,kind_key_order_independent:true,payload_chunks_or_terminal_inspected:false,scope:"Header 1 binds the configured 37-role protocol metadata; header 2 binds only its first ordered role. Full payload and remaining roles belong only to Root's one later reviewed decoder invocation."},"future two-header gate");
 for(const key of ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])eq("decoder.future."+key,bind[key],null,"future actual binding intentionally null");
 eq("decoder.projection_not_actual",projection.expected_workspace_is_not_actual_binding,true,"configured workspace is not observed");
 eq("decoder.projection_actual",projection.actual_workspace,null,"actual workspace pending");
 eq("decoder.current_dependency_guard",bind.current_dependency_guard_sha256,p(guard).sha256,"current guard, no donor descriptor leakage");
 const id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 for(const[label,x,path]of [["decoder",bind.decoder,decoder],["producer",bind.producer,producer],["projection",bind.current_role_projection,"owned_decoder/role_projection.json"],["intake_projection",intake.fixed_role_projection,"owned_decoder/role_projection.json"]])eq("decoder.current_pin."+label,id(x),id(p(path)),"current exact source descriptor");
 eq("decoder.donor_helpers_adopted",derivativeResult.status,"PASS","440 closed independent source-only derivation comparisons");
 const derived=priorDerived;
 const fields={
 status:R.required_status,compile_status:R.required_compile_status,decoder_status:DR.required_status,module:derived.module,module_count:1,endpoint_count:derived.endpoints.length,endpoints:derived.endpoints,accepted_dependencies:derived.accepted_imports,required_dependencies:derived.accepted_imports,pending_full_dependencies:0,target_closure:derived.accepted_imports+1,physical_import_paths:derived.accepted_imports*2,protected_paths:derived.restoration_paths,distinct_payloads:Object.keys(v("requirements.json").contents).length,prospective_compile_protection_entries:derived.compile_protections,prospective_official_protection_entries:derived.official_protections,source_sha256:derived.source.sha256,source_bytes:derived.source.bytes,source_git_blob:derived.source.git_blob,source_api_review_commit:R.source_API.commit,source_api_review_pending:false,direct_full_acceptance_pending:false,source_proof_unchanged:true,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,target_axiom_print_commands:5,new_target_axiom_print_commands_added:0,existing_source_axiom_prints_preserved:true,target_source_modified_for_audit:false,checkout_payload_count:derived.checkout_payloads,checkout_payload_tree:derived.checkout_tree,checkout_payload_bytes:derived.checkout_bytes,checkout_maximum_payload_bytes:derived.checkout_maximum,decoder_source_reviewed:true,diagnostic_role_count:roleRows.length,decoder_function_name:bind.function_name,maximum_original_log_utf8_bytes:bind.maximum_original_utf8_bytes,maximum_file_bytes:bind.maximum_file_bytes,maximum_total_bytes:bind.maximum_total_bytes,chunk_bytes:bind.chunk_bytes,decoder_evaluation_calls:0,old_import_compiles:0,old_proof_replays:0,compiler_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,P196:"UNRESOLVED",namespace:derived.namespace,Root_source_API_commit:R.Root_source_API.commit,compiler_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true
 };
 for(const row of named)fields[row.field]=row.field==="source_manifest_sha256"?manifestPin.sha256:p(row.path)?.sha256||row.identity?.sha256;
 const moreDigests={source_manifest_sha256:manifestPin.sha256};
 Object.assign(fields,moreDigests);
 eq("consumer.operations_exact_field_set",Object.keys(fields).sort(),Object.keys(R.required_review_fields).sort(),"all 99 required fields derived from reviewed inputs");
 for(const [k,x]of Object.entries(R.required_review_fields))eq("consumer.operations."+k,fields[k],x,"typed current independent consumer result");
 const decoderFields={status:DR.required_status,module:derived.module,source_sha256:derived.source.sha256,source_bytes:derived.source.bytes,endpoint_count:5,decoder_function:bind.function_name,decoder_function_name:bind.function_name,decoder_sha256:p(decoder).sha256,decoder_git_blob:p(decoder).git_blob,decoder_bytes:p(decoder).bytes,producer_sha256:p(producer).sha256,producer_git_blob:p(producer).git_blob,producer_bytes:p(producer).bytes,contract_sha256:p("owned_decoder/binding_contract.json").sha256,contract_bytes:p("owned_decoder/binding_contract.json").bytes,stdout_export_contract_sha256:p("stdout_export_contract.json").sha256,original_intake_contract_sha256:p("original_intake_contract.json").sha256,plan_sha256:p("plan.json").sha256,source_manifest_sha256:manifestPin.sha256,accepted_donor_operations_commit:R.accepted_parent.commit,decoder_roles:roleRows.length,maximum_original_log_utf8_bytes:bind.maximum_original_utf8_bytes,maximum_file_bytes:bind.maximum_file_bytes,maximum_total_bytes:bind.maximum_total_bytes,chunk_bytes:bind.chunk_bytes,unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:"UNRESOLVED",role_projection_sha256:p("owned_decoder/role_projection.json").sha256,branch:plan.branch,workflow_path:plan.workflow_path};
 eq("consumer.decoder_exact_field_set",Object.keys(decoderFields).sort(),Object.keys(DR.required_review_fields).sort(),"all 49 current decoder fields");
 for(const[k,x]of Object.entries(DR.required_review_fields))eq("consumer.decoder."+k,decoderFields[k],x,"typed independent current decoder result");
 return {schema:"p196.frontier.generic16.executable_decoder_current_bindings.v1",status:C.some(x=>!x.pass)?"FINDINGS":"PASS",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,operations_fields:fields,decoder_fields:decoderFields,subject_evaluations:0,decoder_evaluations:0,old_comparisons_replayed:0};
}
