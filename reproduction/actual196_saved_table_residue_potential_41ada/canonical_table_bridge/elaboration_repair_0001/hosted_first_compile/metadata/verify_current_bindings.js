function verifyCanonicalRepairCurrent(S,D,root,sourceFiles,H){
 const checks=[],C=S.config,pin=p=>S.raws[p]?.pin||S.aliases[p],raw=p=>S.raws[p]?.raw,val=p=>JSON.parse(raw(p));
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(name,actual,expected)=>{const ok=eq(actual,expected);checks.push({name,passed:ok,actual,expected});return ok;};
 const rename=s=>S.renames.reduce((v,[a,b])=>v.split(a).join(b),s);
 const req=val("requirements.json"),inputs=val("compile_source/harness/execution_inputs.json"),inventory=val("compile_source/harness/import_inventory.json");
 const plan=val("plan.json"),co=val("compile_source/first_compile_contract.json"),contracts=val("acceptance_contracts.json"),binding=val("dependency_binding.json");
 const index=val("checkout_payload_index.json"),shape=val("expected_official_protection_shape.json"),projection=val("owned_decoder/role_projection.json"),dc=val("owned_decoder/binding_contract.json");
 const coordinator=raw("run_first_compile.py"),guard=raw("require_actual_dependencies.py"),installer=raw("install_new_source.py"),harness=raw("compile_source/harness/compile_new_module.py"),restorer=raw("restore_inputs.py"),wrapper=raw("official/run_same_object.py");
 ck("current source exact",pin("compile_source/SavedTableCanonicalPath0001.lean.txt"),C.source);
 ck("genuine current Root alias",pin("compile_source/independent_source_API_review.json"),root.pin);
 ck("two Root aliases same bytes",pin("reference/current_Root_source_API_review.json"),root.pin);
 for(const[k,v]of Object.entries(S.source_API_required_fields))ck("new Root selector/"+k,root.value[k],v);
 ck("source contract current Root status",co.source_review_status,root.value.status);
 ck("source contract current source",co.source_sha256,C.source.sha256);
 ck("current Root first role fields",contracts.source_api.required_fields,S.source_API_required_fields);
 ck("current Root second role fields",contracts.Root_source_api.required_fields,S.source_API_required_fields);
 ck("current Root accepted commit",contracts.Root_source_api.accepted_commit,C.Root_source_API_commit);
 for(const pair of [["source_api","compile_source/independent_source_API_review.json"],["source_api_evidence","compile_source/independent_Lean_API_evidence.json"]]){
  const [label,path]=pair;ck("strict three-field evidence descriptor/"+label,contracts[label].actual_review,{path,sha256:pin(path).sha256,bytes:pin(path).bytes});
 }
 ck("old exact API evidence retained",pin("compile_source/independent_Lean_API_evidence.json"),D["compile_source/independent_Lean_API_evidence.json"].pin);
 ck("same fourteen accepted rows",inventory.modules,D["compile_source/harness/import_inventory.json"].value.modules);
 ck("source inventory same rows",val("reference/accepted_source_inventory.json").modules,inventory.modules);
 const by=new Map(inventory.modules.map(x=>[x.module,x])),seen=new Set(),todo=[...inventory.direct_p196_imports];
 while(todo.length){const m=todo.pop();if(seen.has(m))continue;if(!by.has(m)){ck("missing closure module/"+m,true,false);continue;}seen.add(m);todo.push(...by.get(m).direct_p196_imports);}
 ck("exact fourteen node closure",Array.from(seen).sort(),Array.from(by.keys()).sort());
 ck("exact direct Residue import",inventory.direct_p196_imports,["P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001"]);
 ck("accepted closure counts",[inventory.accepted_dependency_modules,inventory.required_dependency_modules,inventory.prospective_total_module_closure],[14,14,15]);
 ck("unchanged base thirteen import receipt",pin("accepted_imports.json"),D["accepted_imports.json"].pin);
 ck("unchanged Residue FULL pin",pin("reference/residue_root_full_acceptance.json"),D["reference/residue_root_full_acceptance.json"].pin);
 ck("unchanged Residue object pin",pin("reference/residue_object.olean"),D["reference/residue_object.olean"].pin);
 ck("forty unique restored paths",[req.required_paths,req.destinations.length,new Set(req.destinations.map(x=>x.path)).size],[40,40,40]);
 ck("thirty-nine exact locators",[req.distinct_payloads,Object.keys(req.contents).length],[39,39]);
 ck("protected rows equal every destination",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 ck("requirements path-byte sum",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));
 ck("requirements unique-byte sum",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 const pairPaths=inventory.modules.flatMap(x=>["source","object"].map(role=>({path:"/workspace/scratch/41adaf5a294f/"+x[role],sha256:x[role+"_sha256"],bytes:x[role+"_bytes"]})));
 const wanted=new Map(req.destinations.map(x=>[x.path,x]));
 for(const row of pairPaths)ck("current protected accepted pair/"+row.path,wanted.has(row.path)?{path:row.path,sha256:wanted.get(row.path).sha256,bytes:wanted.get(row.path).bytes}:null,row);
 for(const row of req.destinations){const x=req.contents[row.content_key];ck("exact current content/"+row.path,x?{key:x.sha256,bytes:x.bytes}:{},{key:row.sha256,bytes:row.bytes});}
 const newOrigins=Object.values(req.contents).filter(x=>!D["requirements.json"].value.contents[x.sha256]);
 ck("three genuinely changed checkout identities",newOrigins.length,3);
 for(const row of newOrigins)ck("current exact immutable origin/"+row.sha256,typeof row.published_path==="string"&&/^[0-9a-f]{40}$/.test(row.commit),true);
 const checkout=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 ck("checkout exact current Git payloads",index.entries,checkout);
 ck("checkout count sum maximum",[index.entry_count,index.total_payload_bytes,index.maximum_payload_bytes],[24,3711077,2407480]);
 ck("checkout requirements identity",index.origin_requirements,{path:"requirements.json",bytes:pin("requirements.json").bytes,sha256:pin("requirements.json").sha256});
 const treeBody=[];for(const row of checkout){treeBody.push(...H.utf8Bytes("100644 "+row.sha256+"\0"));for(let j=0;j<40;j+=2)treeBody.push(parseInt(row.git_blob.slice(j,j+2),16));}
 ck("exact checkout tree",index.git_tree,H.sha1Bytes([...H.utf8Bytes("tree "+treeBody.length+"\0"),...treeBody]));
 for(const row of checkout)ck("checkout alias/"+row.sha256,pin("checkout_payloads/"+row.sha256),row);
 ck("original official shape exactly current protected inputs",shape.original_fixed_files,inputs.protected_files);
 ck("second official fixed map exactly current",shape.original_fixed_paths,inputs.protected_files);
 ck("official complete map size",[shape.original_fixed_count,shape.newly_bound_count,shape.newly_bound_paths.length,shape.expected_complete_count],[40,23,23,63]);
 ck("compile and official protection counts",[plan.prospective_compile_protection_entries,plan.prospective_official_protection_entries],[41,63]);
 ck("protected target absent before installation",req.destinations.some(x=>x.path.endsWith("/SavedTableCanonicalPath0001.olean")||x.path.endsWith("/SavedTableCanonicalPath0001.lean")),false);
 const parent=val("history/parent_source_inventory.json");
 ck("current source directory tuple",[parent.commit,parent.prefix,parent.file_count],[C.source_commit,C.source_prefix,20]);
 ck("current source directory exact complete inventory",parent.files,Object.entries(sourceFiles).map(([path,row])=>({path,...row.pin})).sort((a,b)=>a.path.localeCompare(b.path)));
 ck("workflow exact source path occurrences",raw("workflow.yml.draft").split(C.source_prefix).length-1,2);
 ck("workflow old source sibling excluded",raw("workflow.yml.draft").includes(D["plan.json"].value.parent_source_prefix),false);
 ck("workflow current branch",raw("workflow.yml.draft").includes("branches: ["+C.branch+"]"),true);
 ck("workflow current workflow path",raw("workflow.yml.draft").includes(C.workflow),true);
 ck("current plan branch/workflow",[plan.branch,plan.workflow_path],[C.branch,C.workflow]);
 for(const stem of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
  ck("bootstrap root alias/"+stem,pin(stem),D[stem].pin);
  ck("bootstrap helper alias/"+stem,pin("helpers/"+stem),pin(stem));
 }
 ck("installer exact current contract digest",installer.includes(pin("compile_source/first_compile_contract.json").sha256),true);
 ck("installer actual Root status",installer.includes(root.value.status),true);
 ck("harness exact current execution-input digest",harness.includes(pin("compile_source/harness/execution_inputs.json").sha256),true);
 ck("harness unchanged forty protection guard",harness.includes('len(rows)!=40 or len({row["path"] for row in rows})!=40'),true);
 ck("restorer exact current requirements digest",restorer.includes(pin("requirements.json").sha256),true);
 ck("restorer exact current checkout digest and size",restorer.includes(pin("checkout_payload_index.json").sha256)&&restorer.includes("CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes),true);
 ck("restorer exact current checkout sum",restorer.includes("index['total_payload_bytes'] == 3711077"),true);
 ck("restorer preserved maximum and counts",restorer.includes("index['maximum_payload_bytes'] == 2407480")&&restorer.includes("int('40') and len(contents) == int('39')"),true);
 ck("Git identity widths not count-substituted",restorer.includes("re.fullmatch('[0-9a-f]{40}'")&&coordinator.includes("re.fullmatch('[0-9a-f]{40}'"),true);
 ck("guard exact current Root schema",guard.includes(root.value.schema),true);
 ck("guard binds all twenty-one headers",guard.includes("root_review['actual_declaration_count'] == 21")&&guard.includes("root_review['all_21_declaration_headers_unchanged'] is True"),true);
 ck("guard prior failed object cannot be retried unchanged",guard.includes("root_review['original_source_unchanged_retry_authorized'] is False"),true);
 ck("coordinator consumes complete twenty-file source inventory",coordinator.includes("len(parent_inventory['files']) == 20"),true);
 ck("coordinator exact final plan hash",coordinator.includes("PLAN_SHA = '"+pin("plan.json").sha256+"'"),true);
 ck("coordinator source-byte literals current",coordinator.includes("plan['source_bytes'] == 13283")&&!coordinator.includes("13142"),true);
 ck("wrapper source identity and size",wrapper.includes("SOURCE_BYTES = 13283")&&wrapper.includes(C.source.sha256),true);
 ck("wrapper endpoint invocation/report both four",wrapper.includes("fresh_endpoint_audits=4")&&wrapper.includes("'fresh_endpoint_audits': 4"),true);
 ck("stage resources",[plan.first_timeout_seconds,plan.official_kernel_timeout_seconds,plan.fresh_axiom_audit_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 ck("single target/kernel/audit stage",[plan.planned_new_target_compiles,plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits,plan.planned_fresh_endpoint_count],[1,1,1,4]);
 ck("old imports and proofs not rebuilt",[plan.old_import_compiles,plan.old_proof_replays],[0,0]);
 ck("prior scopes remain closed",plan.prior_failed_original,C.old_failed_original);
 const planReferences={
 restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",
 execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
 compile_contract_sha256:"compile_source/first_compile_contract.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_api_evidence_sha256:"compile_source/independent_Lean_API_evidence.json",
 endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",
 checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",
 official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",
 owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",
 accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
 dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(planReferences))ck("plan current dependency/"+k,plan[k],pin(p).sha256);
 for(const row of plan.compile_source_files)ck("installer compile-source row/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin("compile_source/"+row.path));
 ck("decoder contract producer/decoder",[dc.producer,dc.decoder],[{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")},{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")}]);
 ck("decoder current source",dc.scope.source,C.source);
 ck("decoder current branch/workflow/package",[dc.branch,dc.workflow_path,dc.package],[C.branch,C.workflow,C.package]);
 ck("producer/decoder protocol bound",raw("print_retained_diagnostics.py").includes(dc.protocol)&&raw("owned_decoder/decode_owned_original.js").includes(dc.protocol),true);
 ck("current 37 exact roles",[dc.role_count,projection.role_count,dc.roles.map(x=>x.role)],[37,37,D["owned_decoder/binding_contract.json"].value.roles.map(x=>x.role)]);
 const expectedProjection=JSON.parse(rename(JSON.stringify(D["owned_decoder/role_projection.json"].value.roles)));
 ck("same ordered roles and exact fresh canonical paths",projection.roles,expectedProjection);
 ck("role projection producer/decoder pins",[projection.producer,projection.decoder],[{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")},{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")}]);
 ck("decoder fixed bounds",[dc.maximum_file_bytes,dc.maximum_total_bytes,dc.chunk_bytes,dc.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
 const named=val("metadata/named_dispatch_fields.json"),dispatch=val("activation_dispatch_contract.json");
 ck("28 named dispatch fields and source descriptor",[named.field_count,named.fields.length,named.source],[28,28,pin("run_first_compile.py")]);
 ck("dispatch fields match named fields",dispatch.named_digest_fields,named.fields);
 for(const row of named.fields){
  const expected=row.field==="plan_sha256"?pin("plan.json").sha256:row.field==="coordinator_sha256"?pin("run_first_compile.py").sha256:row.field==="source_manifest_sha256"?"EXACT_FINAL_SOURCE_MANIFEST_SHA256_FROM_OUTER_REVIEW_REQUEST":plan[row.field];
  ck("dispatch current literal/"+row.field,row.expected_value,expected);
  ck("dispatch actual source expression/"+row.field,coordinator.includes("'"+row.field+"': "+row.expression),true);
 }
 ck("unchanged generic kernel helper",pin("official/replay_owned_module.py"),D["official/replay_owned_module.py"].pin);
 for(const[p,d]of Object.entries(S.derivations)){
  let forward=D[p].raw;
  for(let k=0;k<d.operations.length;k++){const op=d.operations[k];const actual=[];for(let i=0;(i=forward.indexOf(op.before,i))>=0;i+=op.before.length)actual.push(i);
   ck("new derivative occurrence/"+p+"/"+k,actual,op.positions);forward=forward.split(op.before).join(op.after);}
  ck("new exact forward/"+p,forward===raw(p),true);
  let inverse=raw(p);
  for(const op of [...d.operations].reverse()){
   for(let i=op.positions.length-1;i>=0;i--){const at=op.positions[i]+i*(op.after.length-op.before.length);
    if(inverse.slice(at,at+op.after.length)!==op.after){ck("inverse position/"+p+"/"+at,false,true);continue;}
    inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
   }
  }
  ck("new exact inverse/"+p,inverse===D[p].raw,true);
 }
 ck("all current execution fields remain unbound",[plan.actual_source_commit,plan.actual_run_id,plan.actual_job_id,plan.actual_object,plan.actual_compile_receipt,plan.actual_kernel_receipt,plan.actual_axiom_receipt],[null,null,null,null,null,null,null]);
 ck("source-only no activation",[plan.source_only,plan.execution_authorized,plan.target_compiled,plan.full_kernel_acceptance],[true,false,false,false]);
 ck("source-only zero calls",[plan.compiler_calls,plan.checker_calls,plan.decoder_calls,plan.original_requests,plan.workflow_activations,plan.ref_mutations],[0,0,0,0,0,0]);
 return{schema:"p196-canonical-repair1-new-current-source-data-comparisons-v1",status:checks.every(x=>x.passed)?"PASS_NEW_CURRENT_SOURCE_DATA":"CURRENT_FINDINGS_RETAINED",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,old_validator_replays:0,subject_calls:0,source_execution_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0,activation_calls:0};
}
