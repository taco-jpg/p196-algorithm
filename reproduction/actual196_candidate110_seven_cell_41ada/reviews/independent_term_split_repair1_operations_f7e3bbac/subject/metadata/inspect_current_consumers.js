function inspectSevenCellRepair1CurrentConsumers(input,H,T){
 const {files,raw,config:cfg,data,programsB:B,programsC:C,parent}=input,checks=[],selectorRecords=[];
 const eq=(name,actual,expected)=>checks.push({name,passed:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});
 const yes=(name,value)=>eq(name,!!value,true),pin=path=>({bytes:files[path].bytes,sha256:files[path].sha256,git_blob:files[path].git_blob});
 const plan=C.plan,contract=C.contract,harness=raw["compile_source/harness/compile_new_module.py"],guard=raw["require_actual_dependencies.py"],restorer=raw["restore_inputs.py"],installer=raw["install_new_source.py"],coordinator=raw["run_first_compile.py"],producer=raw["print_retained_diagnostics.py"],decoder=raw["decoder/decode_owned_original.js"],workflow=raw["workflow.yml.draft"];
 const programPaths=Object.keys({...B.derivations,...C.derivations});
 eq("eight_program_derivatives",programPaths.length,8);
 const digestMap={workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",parent_source_inventory_sha256:"history/parent_source_inventory.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",Root_source_api_review_sha256:"reference/current_Root_source_API_review.json",decoder_sha256:"decoder/decode_owned_original.js",decoder_contract_sha256:"decoder/new_source_contract.json",decoder_role_projection_sha256:"decoder/role_projection.json",stdout_export_contract_sha256:"stdout_export_contract.json",producer_sha256:"print_retained_diagnostics.py",operations_parent_review_sha256:"reference/accepted_donor_operations_review.json",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py"};
 for(const [field,path]of Object.entries(digestMap))eq("plan_digest:"+field,plan[field],files[path].sha256);
 for(const row of plan.compile_source_files)eq("compile_source_descriptor:"+row.path,[row.bytes,row.sha256],[files["compile_source/"+row.path].bytes,files["compile_source/"+row.path].sha256]);
 eq("compile_source_files_count",plan.compile_source_files.length,7);
 for(const [field,path]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",source_review_sha256:"compile_source/independent_source_API_review.json"}))eq("compile_contract_digest:"+field,contract[field],files[path].sha256);
 eq("plan_contract_status",contract.status,plan.status);
 eq("plan_source",{bytes:plan.source_bytes,sha256:plan.source_sha256}, {bytes:4184,sha256:files["compile_source/Candidate110SevenCellObstruction.lean.txt"].sha256});
 eq("contract_source",[contract.source_bytes,contract.source_sha256],[plan.source_bytes,plan.source_sha256]);
 yes("harness_extra_fixture_digest",harness.includes(files["compile_source/harness/execution_inputs.json"].sha256));
 yes("harness_receipt_digest",harness.includes(files["accepted_imports.json"].sha256));
 yes("harness_44_count",harness.includes('len(rows)!=44 or len({row["path"] for row in rows})!=44'));
 yes("installer_current_contract_digest",installer.includes("hexdigest()=='"+files["compile_source/first_compile_contract.json"].sha256+"'"));
 yes("installer_current_source_digest",installer.includes("=='"+plan.source_sha256+"'"));
 yes("installer_current_status",installer.includes("contract['status']=='"+plan.status+"'"));
 yes("installer_current_subject",installer.includes("contract['source_boundary_commit']=='"+cfg.source_commit+"'"));
 yes("installer_current_peer_status",installer.includes("contract['source_review_status']=='"+cfg.current_source_API_status+"'"));
 yes("installer_current_count",installer.includes("contract['protected_paths']==44"));
 yes("installer_fresh_target",installer.includes("assert not target.exists() and not target.with_suffix('.olean').exists()"));
 yes("installer_protected_snapshot_equality",installer.includes("assert before==after"));
 yes("coordinator_current_plan_pin",coordinator.includes("PLAN_SHA = '"+files["plan.json"].sha256+"'"));
 yes("coordinator_current_protected_count",coordinator.includes("PROTECTED_COUNT = int('44')"));
 yes("coordinator_current_plan_status",coordinator.includes("plan['status'] == '"+plan.status+"'"));
 eq("coordinator_current_source_sizes",coordinator.split("plan['source_sha256'], 4184").length-1,2);
 yes("coordinator_five_source_files",coordinator.includes("len(parent_inventory['files']) == 5"));
 eq("parent_source_file_count",data.parent_inventory.files.length,5);
 eq("parent_source_commit",data.parent_inventory.commit,cfg.source_commit);
 eq("parent_source_prefix",data.parent_inventory.prefix,cfg.source_prefix);
 const restorerLiterals=[
 ["REQUIREMENTS_SHA = '"+files["requirements.json"].sha256+"'",1],
 ["ORIGINAL_REQUIREMENTS_SHA = '"+files["requirements.json"].sha256+"'",1],
 ["CHECKOUT_INDEX_SHA = '"+files["checkout_payload_index.json"].sha256+"'",1],
 ["CHECKOUT_INDEX_BYTES = "+files["checkout_payload_index.json"].bytes,1],
 ["CHECKOUT_TREE = '"+data.counts.checkout_tree+"'",1],
 ["len(index['entries']) == 28",1],
 ["index['entry_count'] == 28",1],
 ["index['total_payload_bytes'] == 1278999",1],
 ["index['maximum_payload_bytes'] == 800836",1],
 ["len(rows) == len({x['path'] for x in rows}) == int('44') and len(contents) == int('43')",1],
 ["requirements['required_paths'] == int('44')",1]
 ];
 for(const [literal,count]of restorerLiterals)eq("restorer_gate:"+literal,restorer.split(literal).length-1,count);
 eq("restorer_800836_body_bounds",restorer.split("row['bytes'] <= 800836").length-1,3);
 eq("index_total_from_rows",data.index.entries.reduce((n,x)=>n+x.bytes,0),data.index.total_payload_bytes);
 eq("index_max_from_rows",Math.max(...data.index.entries.map(x=>x.bytes)),data.index.maximum_payload_bytes);
 eq("index_tree_from_rows",T(data.index.entries.map(x=>({path:x.sha256,git_blob:x.git_blob})),H).tree,data.index.git_tree);
 eq("index_origin",[data.index.origin_requirements.bytes,data.index.origin_requirements.sha256],[files["requirements.json"].bytes,files["requirements.json"].sha256]);
 eq("restoration_count_projection",[plan.protected_paths,contract.protected_paths,data.binding.protected_paths,data.inputs.protected_files.length,data.requirements.destinations.length],[44,44,44,44,44]);
 eq("distinct_payload_projection",[plan.distinct_payloads,data.binding.distinct_payloads,Object.keys(data.requirements.contents).length],[43,43,43]);
 eq("prospective_compile_projection",[plan.prospective_compile_protection_entries,contract.prospective_compile_protection_entries],[45,45]);
 eq("new_source_no_object",data.requirements.destinations.filter(x=>x.path.endsWith("/Candidate110SevenCellObstruction.olean")).length,0);
 const expected=new Map(JSON.parse(parent["requirements.json"]).destinations.map(x=>[x.path,{path:x.path,sha256:x.sha256,bytes:x.bytes}]));
 for(const [dest,path]of data.evidence){const full="/workspace/scratch/41adaf5a294f/"+cfg.runtime+"/"+dest;yes("fresh_current_evidence:"+dest,!expected.has(full));expected.set(full,{path:full,sha256:files[path].sha256,bytes:files[path].bytes});}
 eq("future_guard_expected_map",Array.from(expected.values()),data.inputs.protected_files);
 yes("guard_reads_saved_failure",guard.includes("failure = json.loads(read(package, failure_contract['verification']))"));
 yes("guard_prior_inputs_exact",guard.includes("requirements['destinations'][:35] == previous['destinations']"));
 yes("guard_prior_locators_exact",guard.includes("all(requirements['contents'].get(key) == value for key, value in previous['contents'].items())"));
 yes("guard_failed_scope_closed",guard.includes("failure['original_and_decoder_scopes_permanently_closed'] is True"));
 yes("guard_real_failed_source",guard.includes("'"+cfg.prior_actual_source+"'"));
 yes("guard_failed_run",guard.includes("== "+cfg.prior_run_id));
 yes("guard_failed_job",guard.includes("== "+cfg.prior_job_id));
 yes("guard_requires_material_delta",guard.includes("old_text.replace(operation['old'], operation['new']) == current_text"));
 yes("guard_prior_no_object",guard.includes("failed_receipt.get('object_sha256') is None"));
 yes("guard_no_previous_success_endpoint",guard.includes("failure['accepted_mathematical_endpoints'] == 0"));
 yes("guard_current_source_size",guard.includes("binding['source_bytes'] == plan['source_bytes'] == 4184"));
 yes("guard_current_inventory_size",guard.includes("source_inventory['source_bytes'] == 4184"));
 yes("guard_current_source_API_status",guard.includes("'"+cfg.current_source_API_status+"'"));
 yes("guard_preserved_pair_receipt",guard.includes("len(import_receipt['protected_files']) == 26"));
 const selectorObjects={plan,contract,contracts:data.contracts,binding:data.binding,inventory:data.inventory,inputs:data.inputs,requirements:data.requirements,import_receipt:JSON.parse(raw["accepted_imports.json"]),source_review:JSON.parse(raw["compile_source/independent_source_API_review.json"]),source_inventory:data.source_inventory,root_contract:data.contracts.Root_source_api,root_review:JSON.parse(raw["reference/current_Root_source_API_review.json"]),failure_contract:data.contracts.prior_failed_compile,failure:JSON.parse(raw["reference/prior_failure_verification.json"]),failed_receipt:JSON.parse(raw["reference/prior_failed_compiler_receipt.json"]),material:JSON.parse(raw["reference/current_material_derivation.json"]),operation:JSON.parse(raw["reference/current_material_derivation.json"]).operation,previous:JSON.parse(parent["requirements.json"]),index:data.index,transport:data.transport};
 for(const path of programPaths.filter(x=>x.endsWith(".py"))){
  const text=raw[path];
  for(const [object,value]of Object.entries(selectorObjects)){
   const regex=new RegExp("\\b"+object+"\\[['\"]([^'\"]+)['\"]\\]","g");
   for(const match of text.matchAll(regex)){const key=match[1];const record={source:path,object,key,offset:match.index,exists:Object.prototype.hasOwnProperty.call(value,key)};selectorRecords.push(record);}
  }
 }
 for(const record of selectorRecords)yes("actual_JSON_selector:"+record.source+":"+record.object+"."+record.key+":"+record.offset,record.exists);
 const descChecks=[];
 function walk(value,path){if(!value||typeof value!=="object")return;if(!Array.isArray(value)&&typeof value.path==="string"&&typeof value.sha256==="string"&&typeof value.bytes==="number"&&files[value.path])descChecks.push({context:path,descriptor:value,actual:files[value.path]});for(const[k,v]of Object.entries(value))walk(v,path+"."+k);}
 for(const [name,v]of Object.entries({plan,contract,contracts:data.contracts,binding:data.binding,transport:data.transport,decoder_contract:C.decoder_contract,intake:C.intake,stdout:C.stdout_contract}))walk(v,name);
 for(const row of descChecks){eq("descriptor:"+row.context,[row.descriptor.bytes,row.descriptor.sha256],[row.actual.bytes,row.actual.sha256]);if(row.descriptor.git_blob)eq("descriptor_Git:"+row.context,row.descriptor.git_blob,row.actual.git_blob);}
 const checksSource=[["compiler_60",plan.first_timeout_seconds,60],["memory",plan.address_space_limit_bytes,8589934592],["threads",plan.lean_threads,1],["stack",plan.stack_kib,262144],["one_current_compile",plan.hosted_target_compile_limit,1],["official_not_in_this_stage",plan.official_replays,0],["fresh_audit_not_in_this_stage",plan.fresh_imported_axiom_audits,0]];
 for(const[n,a,b]of checksSource)eq(n,a,b);
 yes("harness_j1_and_fatal",harness.includes('"'+ "-j1"+'"')&&harness.includes('"-DwarningAsError=true"'));
 yes("harness_8GiB_limit",harness.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"));
 yes("harness_success_reuse_gate",harness.includes('raise RuntimeError("reuse successful object")'));
 yes("coordinator_exact_60_command",coordinator.includes("'--group', GROUP, '--seconds', '60', '--stack-kib', '262144'"));
 yes("workflow_read_only_permissions",workflow.includes("contents: read\n  actions: read"));
 yes("workflow_branch",workflow.includes("branches: ["+cfg.branch+"]"));
 yes("workflow_current_package",workflow.includes("PACKAGE: "+cfg.prefix));
 yes("workflow_current_source_prefix",workflow.includes(cfg.source_prefix));
 eq("workflow_single_compile_driver",workflow.split('python3 -B -E "$PACKAGE/run_first_compile.py"').length-1,1);
 eq("workflow_single_bounded_export",workflow.split('python3 -B -E "$PACKAGE/print_retained_diagnostics.py"').length-1,1);
 for(const path of programPaths){yes("no_old_owned_runtime:"+path,!raw[path].includes(input.old_config.runtime));}
 const roots=B.role_projection.roots;
 eq("projection_current_runtime",roots.D,"/workspace/scratch/41adaf5a294f/"+cfg.runtime);
 eq("projection_current_package",roots.PACKAGE,"/home/runner/work/p196-algorithm/p196-algorithm/"+cfg.prefix);
 eq("projection_current_staging",roots.STAGING,cfg.staging+"/Candidate110SevenCellObstruction/attempt_0001");
 yes("producer_protocol",producer.includes("'schema': '"+cfg.protocol+"'"));
 yes("decoder_protocol",decoder.includes("v.schema==='"+cfg.protocol+"'"));
 eq("decoder_function_once",decoder.split("function "+cfg.decoder_function+"(log)").length-1,1);
 const prodBlock=producer.slice(producer.indexOf("    selections = ["),producer.indexOf("    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"));
 const prodRows=Array.from(prodBlock.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)).map(m=>({role:m[1],root:m[2]==="package"?"PACKAGE":m[2],suffix:"/"+m[3],owned_root:m[4]}));
 const decBlock=decoder.slice(decoder.indexOf("  const selections="),decoder.indexOf("  const absentStatuses="));
 const decRows=Array.from(decBlock.matchAll(/\['([^']+)',(PACKAGE|STATE|D|STAGING|ATTEMPT)\+'([^']+)'\]/g)).map(m=>({role:m[1],root:m[2],suffix:m[3]}));
 eq("producer_row_count",prodRows.length,23);eq("decoder_row_count",decRows.length,23);
 for(let i=0;i<23;i++){
  const r=B.role_projection.roles[i],p=prodRows[i],d=decRows[i];
  eq("producer_row:"+i,p,{role:r.role,root:r.root,suffix:r.suffix,owned_root:r.producer_expression.owned_root});
  eq("decoder_row:"+i,d,{role:r.role,root:r.root,suffix:r.suffix});
  eq("actual_fixed_role_path:"+i,roots[r.root]+r.suffix,r.path);
 }
 const helperSpecs=JSON.parse(parent["derivations/decoder_byte_helpers.json"]).helpers;
 const helperRecords=helperSpecs.map(r=>{const start=decoder.indexOf("function "+r.name+"(")-(r.name==="sha256Bytes"?0:2),part=decoder.slice(start,start+r.bytes),p=H.pinText(part);eq("current_unchanged_helper:"+r.name,[p.bytes,p.sha256],[r.bytes,r.sha256]);return{...r,start,current:p};});
 const cap=decoder.slice(decoder.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES="),decoder.indexOf("  const alphabet=")),old=parent["decoder/decode_owned_original.js"],oldCap=old.slice(old.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES="),old.indexOf("  const alphabet="));
 eq("whole_UTF8_guard_bytes",H.pinText(cap).bytes,566);eq("whole_UTF8_guard_unchanged",cap,oldCap);
 yes("key_order_independent_protocol_line_filter",decoder.includes("line.includes('\\\"kind\\\":\\\"OWNED_')")||decoder.includes(`line.includes('"kind":"OWNED_')`));
 for(const obj of [C.decoder_contract,B.role_projection,C.intake])eq("bounds:"+obj.schema,[obj.maximum_file_bytes,obj.maximum_total_bytes,obj.chunk_bytes,obj.maximum_original_log_utf8_bytes],[4194304,16777216,3072,67108864]);
 eq("actual_decoder_tuple_null",Object.values(C.decoder_contract.actual_tuple).every(x=>x===null),true);
 eq("prior_intake_closed_in_plan",[plan.prior_failed_original.original_requests,plan.prior_failed_original.decoder_invocations,plan.prior_failed_original.archive_requests,plan.prior_failed_original.permanently_closed],[1,1,0,true]);
 eq("current_intake_not_started",[C.intake.original_log_requests,C.intake.decoder_calls,C.intake.original_archive_requests],[0,0,0]);
 eq("current_FULL_false",plan.full_kernel_acceptance,false);
 eq("current_object_null",plan.actual_object,null);
 const frozenBlock=coordinator.slice(coordinator.indexOf("    bindings = {"),coordinator.indexOf("    for key, value in bindings.items():"));
 const fields=Array.from(frozenBlock.matchAll(/'([^']+)': (PLAN_SHA|digest\(Path\(__file__\)\)|digest\(package \/ '[^']+'\)|plan\['[^']+'\])/g)).map(m=>({key:m[1],expression:m[2]}));
 eq("actual_dispatch_hash_selectors",fields.length,26);
 const dispatchFields=fields.map(row=>{const expression=row.expression;let value;if(expression==="PLAN_SHA")value=files["plan.json"].sha256;else if(expression==="digest(Path(__file__))")value=files["run_first_compile.py"].sha256;else if(expression==="digest(package / 'source_manifest.json')")value="__CURRENT_SOURCE_MANIFEST_SHA256__";else if(expression==="digest(package / 'original_intake_binding_contract.json')")value=files["original_intake_binding_contract.json"].sha256;else value=plan[expression.match(/^plan\['([^']+)'\]$/)[1]];yes("actual_dispatch_value:"+row.key,value==="__CURRENT_SOURCE_MANIFEST_SHA256__"||/^[0-9a-f]{64}$/.test(value));return{...row,value};});
 const failed=checks.filter(x=>!x.passed);
 return{schema:"p196.seven_cell.repair1.current_consumer_inspection.v1",status:failed.length?"FAILED":"PASS",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,selector_records:selectorRecords,descriptor_records:descChecks.map(x=>({context:x.context,path:x.descriptor.path})),decoder_helpers:helperRecords,dispatch_fields:dispatchFields,execution_scope:"New source/data comparisons only. No program, decoder, producer, proof, compiler, fixture, original, runtime or old validator is executed."};
}
return inspectSevenCellRepair1CurrentConsumers;