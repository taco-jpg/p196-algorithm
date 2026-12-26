function validateFactoredResourceCompile(s, old, rep, H) {
 const checks=[]; const need=(ok,label)=>{checks.push({check:label,pass:!!ok});if(!ok)throw Error(label);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const json=p=>JSON.parse(s.F[p]);
 const canonicalMap=rows=>Object.fromEntries(rows.map(r=>[r.path,r.sha256]));
 const sameMap=(a,b)=>equal(Object.entries(a).sort(),Object.entries(b).sort());
 for(const [path,raw] of Object.entries(s.F)) {
  const d=H.describe(raw), a=s.A[path];
  need(!!a&&d.git_blob===a.git_blob&&d.sha256===a.sha256&&d.bytes===a.bytes,"Raw metadata identity "+path);
 }
 need(s.plan.source_sha256===H.sha256(rep.F[rep.sourcePath])&&s.plan.source_bytes===19315,"Exact reviewed repaired mathematical source");
 need(s.F["compile_source/ProfileFactoredNumericCorrespondence.lean.txt"]===rep.F[rep.sourcePath],"Installed source equals reviewed successor");
 need(equal(s.plan.endpoints,old.plan.endpoints)&&s.plan.endpoint_count===4,"Four original endpoint statements and order");
 need(s.inventory.modules.length===87&&s.plan.accepted_dependencies===87&&s.plan.target_closure===88,"Exact 87/88 closure");
 s.inventory.modules.forEach((row,i)=>need(equal(row,old.inventory.modules[i]),"Unchanged accepted source/object/import row "+i));
 need(s.inventory.source_sha256===s.plan.source_sha256&&s.inventory.source_bytes===19315,"Current inventory source hash and byte header");
 need(equal(s.inventory.direct_p196_imports,old.inventory.direct_p196_imports)&&equal(s.inventory.direct_imports,old.inventory.direct_imports),"Original direct imports");
 need(s.requirements.destinations.length===2368&&Object.keys(s.requirements.contents).length===1393,"2368 destinations and 1393 payloads");
 const paths=new Set(), restored={};
 for(const row of s.requirements.destinations) {
  need(typeof row.path==="string"&&row.path.startsWith(s.ROOT+"/")&&!row.path.includes("/../")&&!paths.has(row.path),"Unique exact destination "+row.path);
  paths.add(row.path); restored[row.path]=row.sha256;
  const content=s.requirements.contents[row.content_key];
  need(!!content&&row.sha256===row.content_key&&row.sha256===content.sha256&&Number.isInteger(row.bytes)&&row.bytes===content.bytes,"Destination content binding "+row.path);
 }
 old.requirements.destinations.forEach((row,i)=>need(equal(row,s.requirements.destinations[i]),"Unchanged original destination "+i));
 for(const [key,row] of Object.entries(old.requirements.contents))need(equal(row,s.requirements.contents[key]),"Unchanged original content locator "+key);
 need(equal(old.requirements.artifacts,s.requirements.artifacts)&&equal(old.requirements.runtime,s.requirements.runtime),"All original artifact/runtime locators unchanged");
 need(s.requirements.required_bytes===s.requirements.destinations.reduce((n,r)=>n+r.bytes,0)&&s.requirements.unique_bytes===Object.values(s.requirements.contents).reduce((n,r)=>n+r.bytes,0),"Exact byte totals");
 need(s.inputs.protected_files.length===2368&&sameMap(canonicalMap(s.inputs.protected_files),restored),"Complete compile input map equals restoration map");
 old.inputs.protected_files.forEach((row,i)=>need(equal(row,s.inputs.protected_files[i]),"Unchanged original protection "+i));
 need(s.inputs.source_sha256===s.plan.source_sha256&&s.inputs.import_inventory_sha256===s.plan.inventory_sha256&&s.inputs.requirements_sha256===s.plan.requirements_sha256,"Current execution input pins");
 need(s.newAdditions.length===5,"Only five repair evidence aliases added");
 for(const row of s.newAdditions) {
  const d=s.A[row.packet_path];
  need(!!d&&d.sha256===row.sha256&&d.bytes===row.bytes&&restored[row.path]===row.sha256,"Exact repair evidence alias "+row.packet_path);
  need(s.requirements.contents[row.sha256].blob===d.git_blob,"Exact repair evidence Git transport "+row.packet_path);
 }
 const target=s.ROOT+"/anchored_successor_normalization/native/lean/"+s.plan.module.replaceAll(".","/")+".lean";
 need(!(target in restored)&&!(target.slice(0,-5)+".olean" in restored),"New target source and object are not restored as old inputs");
 need(![...paths].some(p=>p.startsWith(s.D+"/hosted_runtime/")),"Fresh runtime cannot collide with any original protection");
 need(s.requirements.new_runtime_destination===s.D+"/hosted_runtime","Runtime metadata uses the isolated current directory");
 const receipt=json("original_failure/compile_receipt.json"), failure=json("original_failure/verification.json");
 const expected=canonicalMap(old.inputs.protected_files);expected[target]=old.plan.source_sha256;
 need(Object.keys(expected).length===2364&&sameMap(receipt.protected_inputs_before,expected)&&sameMap(receipt.protected_inputs_after,expected),"Original OOM protects exactly original inputs and old source");
 need(receipt.status==="COMPILER_ERROR"&&receipt.returncode===1&&receipt.protected_inputs_unchanged===true&&!('object_sha256' in receipt),"Original failure has no successful object");
 need(receipt.harness_sha256===old.plan.harness_sha256&&receipt.source_sha256===old.plan.source_sha256&&receipt.compiler_sha256===old.plan.runtime.compiler_sha256,"Original compiler/source/harness identities");
 need(failure.source_commit==="a5decfda8c1583d42861b25874d7498425def640"&&failure.run_id===51874758817&&failure.job_id===160379998899&&failure.run_attempt===1,"Exact original failed execution identity");
 need(failure.actual_compile_calls===1&&failure.official_replays===0&&failure.old_import_compiles===0&&failure.old_proof_replays===0&&failure.actual_object===null,"Original failure counters remain separate");
 need(s.F["original_failure/compiler.log"]==="INTERNAL PANIC: out of memory\n"&&H.sha256(s.F["original_failure/compiler.log"])===receipt.compiler_log_sha256,"Exact original 30-byte panic");
 need(s.F["original_failure/source.lean.snapshot"]===old.F["compile_source/ProfileFactoredNumericCorrespondence.lean.txt"],"Exact failed source snapshot preserved");
 need(receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592,"Original strict limits");
 for(const key of ["first_timeout_seconds","per_attempt_maximum_seconds","address_space_limit_bytes","lean_threads","stack_kib"])need(s.plan[key]===old.plan[key],"Unchanged resource limit "+key);
 const peer=s.peer.json;
 need(peer.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR_SOURCE_API"&&peer.reviewed_commit===s.sourceCommit&&peer.source_sha256===s.plan.source_sha256&&peer.source_bytes===19315,"Actual changed-source independent review");
 for(const k of ["all_endpoint_statements_unchanged","mathematical_definitions_unchanged","same_witness_preserved","resource_limits_unchanged","source_only"])need(peer[k]===true,"Source peer boolean "+k);
 need(peer.target_compiler_calls===0&&peer.old_proof_replays===0&&peer.accepted_dependencies===87&&peer.target_closure===88&&peer.endpoint_count===4,"Source peer exact scope/counters");
 need(s.F["history/independent_source_api_review.json"]===s.peer.raw&&s.F["compile_source/independent_source_API_review.json"]===s.peer.raw,"Both current source-review consumers bind the genuine peer");
 need(s.F["reference/original_source_API_review.json"]===old.F["compile_source/independent_source_API_review.json"],"Original semantic review remains unchanged");
 for(const d of s.derivations) {
  let forward=old.F[d.path];
  for(const e of d.edits){need(forward.split(e.before).length-1===e.replacements,"Exact source replacement count "+d.path+" "+e.label);forward=forward.split(e.before).join(e.after);}
  need(forward===s.F[d.path],"Exact forward derivative "+d.path);
  let inverse=s.F[d.path];
  for(const e of [...d.edits].reverse())for(const at of [...e.derived_offsets].reverse()){need(inverse.slice(at,at+e.after.length)===e.after,"Exact inverse span "+d.path+" "+e.label);inverse=inverse.slice(0,at)+e.before+inverse.slice(at+e.after.length);}
  need(inverse===old.F[d.path],"Full original source restored "+d.path);
 }
 need(s.derivations.length===7,"Only seven operational source derivatives");
 const named = {
  "plan_sha256":"plan.json","harness_sha256":"compile_source/harness/compile_new_module.py",
  "execution_inputs_sha256":"compile_source/harness/execution_inputs.json",
  "inventory_sha256":"compile_source/harness/import_inventory.json",
  "endpoint_plan_sha256":"compile_source/harness/endpoint_plan.json",
  "compile_contract_sha256":"compile_source/first_compile_contract.json",
  "dependency_guard_sha256":"require_actual_dependencies.py","dependency_binding_sha256":"dependency_binding.json",
  "acceptance_contracts_sha256":"acceptance_contracts.json","requirements_sha256":"requirements.json",
  "restorer_sha256":"restore_inputs.py","installer_sha256":"install_new_source.py",
  "workflow_sha256":"workflow.yml.draft","source_api_review_sha256":"compile_source/independent_source_API_review.json",
  "source_preparation_review_sha256":"history/independent_source_api_review.json",
  "parent_source_inventory_sha256":"history/parent_source_inventory.json",
  "resource_repair_record_sha256":"reference/resource_repair_source_record.json",
  "resource_repair_derivation_sha256":"reference/resource_repair_derivation.json"
 };
 for(const [key,path] of Object.entries(named)){if(key==="plan_sha256")continue;need(s.plan[key]===H.sha256(s.F[path]),"Named plan/file digest "+key);}
 need(s.F["run_first_compile.py"].includes("PLAN_SHA = '"+H.sha256(s.F["plan.json"])+"'"),"Coordinator exact PLAN_SHA");
 need(s.F["restore_inputs.py"].includes("REQUIREMENTS_SHA = '"+H.sha256(s.F["requirements.json"])+"'"),"Restorer exact REQUIREMENTS_SHA");
 need(s.F["compile_source/harness/compile_new_module.py"].includes(s.plan.execution_inputs_sha256),"Harness exact input digest");
 need(s.F["install_new_source.py"].includes(s.plan.compile_contract_sha256)&&s.F["install_new_source.py"].includes(s.plan.source_sha256)&&s.F["install_new_source.py"].includes(s.peer.descriptor.sha256),"Installer exact contract/source/peer pins");
 need(s.F["run_first_compile.py"].split("plan['source_sha256'], 19315)").length-1===2&&!s.F["run_first_compile.py"].includes("18475"),"Both postcompile 19315-byte source guards");
 need(s.sourceInventory.files.length===71&&s.sourceInventory.commit===s.sourceCommit&&s.sourceInventory.prefix===s.sourcePrefix,"Actual source inventory and checkout scope");
 need(s.F["run_first_compile.py"].includes("len(parent_inventory['files']) == 71"),"Exact source inventory length guard");
 for(const row of s.plan.compile_source_files){const d=s.A["compile_source/"+row.path];need(!!d&&d.sha256===row.sha256&&d.bytes===row.bytes,"Exact seven-file compile boundary "+row.path);}
 need(s.plan.compile_source_files.length===7,"Seven compile inputs only");
 const programs=["require_actual_dependencies.py","run_first_compile.py","restore_inputs.py"];
 for(const path of programs)for(const m of s.F[path].matchAll(/\bplan\['([^']+)'\]/g))need(m[1] in s.plan,"Plan consumer exists "+path+" "+m[1]);
 for(const [variable,obj] of [["contracts",s.contracts],["repair_review",peer],["repair",rep.record],["source_inventory",json("reference/recovered_dependency_inventory.json")],["source_review",json("reference/original_source_API_review.json")],["failure",failure],["prior",receipt],["previous_requirements",old.requirements],["previous_inputs",old.inputs]]) {
  const pattern=new RegExp("\\b"+variable+"\\['([^']+)'\\]","g");
  for(const m of s.F["require_actual_dependencies.py"].matchAll(pattern))need(m[1] in obj,"Actual metadata consumer exists "+variable+"."+m[1]);
 }
 for(const m of s.F["install_new_source.py"].matchAll(/\bcontract\['([^']+)'\]/g))need(m[1] in s.compileContract,"Installer contract consumer "+m[1]);
 need(s.F["workflow.yml.draft"].includes(s.P)&&s.F["workflow.yml.draft"].includes(s.sourcePrefix)&&s.F["workflow.yml.draft"].includes(s.branch),"Exact new workflow checkout/branch");
 need(!s.F["workflow.yml.draft"].includes(old.P+"\n")&&!s.F["print_retained_diagnostics.py"].includes("D = ROOT / 'profile_factored_numeric_correspondence/first_compile'"),"New workflow/producer use fresh owned paths");
 need(s.plan.stdout_diagnostic.fixed_paths===23&&s.plan.stdout_diagnostic.maximum_file_bytes===2097152&&s.plan.stdout_diagnostic.maximum_total_bytes===8388608&&s.plan.stdout_diagnostic.chunk_bytes===3072,"Unchanged 23-role diagnostic caps");
 need(s.plan.stdout_diagnostic.sha256===H.sha256(s.F["print_retained_diagnostics.py"]),"Exact current diagnostic producer");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])need(s.plan[k]===null,"Future execution slot remains null "+k);
 need(s.plan.hosted_target_compile_limit===1&&s.plan.new_changed_source_compile_limit===1&&s.plan.old_source_reruns===0&&s.plan.official_replays===0&&s.plan.old_import_compiles===0&&s.plan.old_proof_replays===0&&s.plan.native_queries===0,"One changed-source compile boundary with all old holds");
 need(s.F["require_actual_dependencies.py"].includes("previous_requirements, failure_protections = require_original_failure(package, plan)"),"Original OOM gate enters current dependency guard");
 need(s.F["run_first_compile.py"].indexOf("guard.require_dependencies(package, plan)")<s.F["run_first_compile.py"].indexOf("ROOT.mkdir()"),"All source/old-failure checks precede restoration");
 return {schema:"p196-factored-resource-repair-compile-source-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY_NO_EXECUTION",checks:checks.length,results:checks,source_sha256:s.plan.source_sha256,endpoint_count:4,accepted_dependencies:87,target_closure:88,protected_paths:2368,distinct_payloads:1393,prospective_compile_protections:2369,original_paths_preserved:2363,original_payloads_preserved:1388,operational_derivatives:7,source_operations:s.derivations.reduce((n,d)=>n+d.operations,0),source_substitutions:s.derivations.reduce((n,d)=>n+d.replacements,0),subject_calls:0,AST_calls:0,target_compiler_calls:0,old_proof_replays:0,original_provider_reads:0,activation_calls:0};
}
