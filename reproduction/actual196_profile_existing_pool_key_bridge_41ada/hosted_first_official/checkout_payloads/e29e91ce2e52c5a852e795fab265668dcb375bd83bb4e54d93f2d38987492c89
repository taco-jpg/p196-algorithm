function validateExistingPoolRepair1(s,b,H) {
 const checks=[]; const ok=(name,value,detail=null)=>checks.push({name,pass:!!value,...(detail===null?{}:{detail})});
 const canonical=value=>JSON.stringify(value&&typeof value==="object"?Array.isArray(value)?value.map(x=>JSON.parse(canonical(x))):Object.fromEntries(Object.entries(value).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,JSON.parse(canonical(v))])):value);
 const eq=(a,b)=>canonical(a)===canonical(b);
 const desc=(p)=>s.A[p]; const target=s.ROOT+"/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileExistingPoolKeyBridge.lean";
 const sourceRecord=JSON.parse(s.raw["source_record.json"]),sourceReview=JSON.parse(s.raw.source_review),sourceInventory=JSON.parse(s.raw["dependency_inventory.json"]),sourceEndpoints=JSON.parse(s.raw["endpoint_plan.json"]);
 for(const [p,raw]of Object.entries(s.F))ok("raw_descriptor:"+p,eq(H.describe(raw),s.A[p]));
 ok("new_source_exact",s.F["compile_source/ProfileExistingPoolKeyBridge.lean.txt"]===s.raw.source && H.bytes(s.raw.source)===12160 && H.sha256(s.raw.source)==="00408812c7e7188ae5c7e647e807d1832ec5cfb66cd2156473cd580a46505079");
 ok("new_source_distinct",s.descriptors.source.sha256!==b.sourceDescriptor.sha256);
 ok("new_source_peer",sourceReview.status==="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_CONGRUENCE_REPAIR1_SOURCE_API" && sourceReview.source_commit===s.sourceCommit && sourceReview.source_sha256===s.descriptors.source.sha256 && sourceReview.source_bytes===12160);
 ok("source_endpoint_plan_exact",eq(sourceEndpoints.endpoints,s.plan.endpoints) && sourceReview.endpoint_plan_sha256===H.sha256(s.raw["endpoint_plan.json"]));
 ok("all_three_endpoints_exact",s.plan.endpoints.length===3 && eq(s.plan.endpoints,b.plan.endpoints) && eq(s.plan.endpoints,s.compileEndpoints.endpoints) && eq(s.plan.endpoints,sourceRecord.qualified_endpoints));
 ok("all_86_source_rows_unchanged",eq(sourceInventory.modules,b.compileInventory.modules));
 ok("all_86_compile_rows_unchanged",eq(s.compileInventory.modules,b.compileInventory.modules));
 const rows=Object.fromEntries(s.compileInventory.modules.map(r=>[r.module,r]));
 ok("86_unique_imports",Object.keys(rows).length===86 && s.compileInventory.modules.length===86);
 const reached=new Set(),todo=[...s.compileInventory.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;ok("closure_row:"+n,!!rows[n]);if(!rows[n])continue;reached.add(n);todo.push(...rows[n].direct_p196_imports);}
 ok("exact_86_transitive_closure",reached.size===86 && [...reached].every(n=>rows[n]) && !reached.has(s.plan.module));
 ok("exact_source_import",s.raw.source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause");
 const req=s.requirements,base=b.requirements;
 ok("2355_paths_1384_payloads",req.required_paths===2355 && req.destinations.length===2355 && new Set(req.destinations.map(x=>x.path)).size===2355 && req.distinct_payloads===1384 && Object.keys(req.contents).length===1384);
 ok("original_2350_row_objects_exact",eq(req.destinations.slice(0,2350),base.destinations));
 ok("original_2350_input_row_objects_exact",eq(s.inputs.protected_files.slice(0,2350),b.inputs.protected_files));
 for(const[k,v]of Object.entries(base.contents))ok("original_content_locator:"+k,eq(req.contents[k],v));
 ok("original_runtime_exact",eq(req.runtime,base.runtime) && eq(s.plan.runtime,b.plan.runtime));
 ok("original_artifacts_exact",eq(req.artifacts,base.artifacts));
 const protection=Object.fromEntries(s.inputs.protected_files.map(r=>[r.path,r.sha256]));
 for(const r of req.destinations){const c=req.contents[r.content_key];ok("destination_pin:"+r.path,r.path.startsWith(s.ROOT+"/") && !r.path.split("/").includes("..") && c && r.content_key===r.sha256 && c.sha256===r.sha256 && c.bytes===r.bytes && protection[r.path]===r.sha256);}
 ok("all_2355_input_objects_exact",eq(s.inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
 ok("target_not_restored",!(target in protection) && !(target.replace(/\.lean$/,".olean") in protection));
 ok("fresh_runtime_disjoint",!Object.keys(protection).some(p=>p.startsWith(s.ROOT+"/"+s.D+"/hosted_runtime/")) && req.new_runtime_destination===s.ROOT+"/"+s.D+"/hosted_runtime");
 ok("exact_five_additions",s.additions.length===5 && s.additions.every(r=>r.path.startsWith(s.ROOT+"/"+s.D+"/")));
 ok("total_bytes",req.required_bytes===req.destinations.reduce((n,r)=>n+r.bytes,0) && req.unique_bytes===Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 for(const r of s.compileInventory.modules){ok("source_protection:"+r.module,protection[s.ROOT+"/"+r.source]===r.source_sha256);ok("object_protection:"+r.module,protection[s.ROOT+"/"+r.object]===r.object_sha256);}
 const v=JSON.parse(s.raw.failure_verification),r=JSON.parse(s.raw.failed_compile_receipt),oldMap=Object.fromEntries(base.destinations.map(x=>[x.path,x.sha256]));oldMap[target]=b.sourceDescriptor.sha256;
 ok("original_failure_identity",v.source_commit==="8d5cd32a51e0cdd24564e828ae5908cd68ad5852" && v.run_id===51882009477 && v.job_id===160403319876 && v.attempt===1 && v.original_intake_closed===true);
 ok("original_error_and_no_object",v.status==="COMPILER_ERROR_UNAVAILABLE_CONGRUENCE_API_NO_OBJECT" && v.actual_object===null && v.compiled_only_report===null && v.failed_elaboration_sorryAx_rejected===true && !("object_sha256" in r));
 ok("original_map_2351_exact",Object.keys(oldMap).length===2351 && eq(r.protected_inputs_before,oldMap) && eq(r.protected_inputs_after,oldMap) && r.protected_inputs_unchanged===true);
 ok("original_limits_exact",r.timeout_seconds===60 && r.virtual_memory_limit_bytes===8589934592 && r.returncode===1 && r.status==="COMPILER_ERROR" && r.command.includes("-DwarningAsError=true") && r.command.includes("-j1"));
 ok("original_error_specific",s.raw.failed_compiler_log.includes("unknown identifier 'congrArg₂'") && H.sha256(s.raw.failed_compiler_log)===v.compiler_log.sha256);
 ok("original_calls_closed",v.actual_target_compiler_calls===1 && v.original_log_acquisitions===1 && v.original_decoder_invocations===1 && v.old_import_compiles===0 && v.old_proof_replays===0 && v.official_replays===0);
 for(const x of s.failureRows)ok("original_body_alias:"+x.name,s.F["prior_failed_compile/"+x.name]===x.raw && eq(H.describe(x.raw),x.descriptor));
 ok("failure_contract_pinned",s.plan.original_failure_contract_sha256===desc("original_failure_contract.json").sha256 && s.compileContract.original_failure_contract_sha256===desc("original_failure_contract.json").sha256);
 for(const [p,d]of Object.entries(s.derivations)){let current=b.F[p];for(const op of d.operations){const found=[];let pos=0;while((pos=current.indexOf(op.before,pos))>=0){found.push(pos);pos+=op.before.length;}ok("edit_count:"+p+":"+op.label,found.length===op.replacements && eq(found,op.offsets_before));current=current.split(op.before).join(op.after);}ok("exact_forward:"+p,current===s.F[p]);let inv=current;for(const op of [...d.operations].reverse()){for(const pos of op.offsets_before){ok("inverse_span:"+p+":"+op.label+":"+pos,inv.slice(pos,pos+op.after.length)===op.after);inv=inv.slice(0,pos)+op.before+inv.slice(pos+op.after.length);}}ok("exact_inverse:"+p,inv===b.F[p]);ok("derivative_hash:"+p,eq(d.derived,desc(p)) && eq(d.parent,H.describe(b.F[p])));}
 const planPins={harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"history/independent_source_api_review.json",parent_source_inventory_sha256:"history/parent_source_inventory.json"};
 for(const[k,p]of Object.entries(planPins))ok("plan_named_file:"+k,s.plan[k]===desc(p).sha256);
 for(const row of s.plan.compile_source_files)ok("compile_source_file:"+row.path,row.sha256===desc("compile_source/"+row.path).sha256 && row.bytes===desc("compile_source/"+row.path).bytes);
 ok("seven_compile_files",s.plan.compile_source_files.length===7 && new Set(s.plan.compile_source_files.map(x=>x.path)).size===7);
 ok("current_parent_source_inventory",s.parentSourceInventory.commit===s.sourceCommit && s.parentSourceInventory.prefix===s.sourcePrefix && s.parentSourceInventory.files.length===8 && s.plan.parent_source_files===8);
 for(const row of s.parentSourceInventory.files)ok("source_checkout:"+row.path,s.A["history/repaired_source/"+row.path].git_blob===row.git_blob);
 const co=s.F["run_first_compile.py"],guard=s.F["require_actual_dependencies.py"],installer=s.F["install_new_source.py"],restore=s.F["restore_inputs.py"],harness=s.F["compile_source/harness/compile_new_module.py"],wf=s.F["workflow.yml.draft"];
 const constants=[
 ["run_first_compile.py","PLAN_SHA",desc("plan.json").sha256],
 ["restore_inputs.py","REQUIREMENTS_SHA",desc("requirements.json").sha256],
 ["require_actual_dependencies.py","BOUNDARY_SHA",desc("reference/original_source_record.json").sha256],
 ["require_actual_dependencies.py","BASE_REQUIREMENTS_SHA",desc("reference/accepted_first_compile_requirements.json").sha256],
 ["require_actual_dependencies.py","IMPORT_PINS_SHA",desc("reference/accepted_dependency_inventory.json").sha256],
 ["require_actual_dependencies.py","INVENTORY_SHA",desc("reference/accepted_numeric_import_inventory.json").sha256],
 ["require_actual_dependencies.py","SOURCE_REVIEW_SHA",desc("compile_source/independent_source_API_review.json").sha256]
 ];
 for(const[p,name,pin]of constants){const m=s.F[p].match(new RegExp("^"+name+" = '([a-f0-9]{64})'","m"));ok("named_constant:"+p+":"+name,m&&m[1]===pin);}
 ok("installer_contract_pin",installer.includes("hexdigest()=='"+desc("compile_source/first_compile_contract.json").sha256+"'"));
 ok("installer_source_peer_pin",installer.includes("contract['source_review_sha256']=='"+s.descriptors.source_review.sha256+"'"));
 ok("both_current_12160_guards",(co.match(/plan\['source_sha256'\], 12160/g)||[]).length===2 && !co.includes("11932"));
 ok("coordinator_exact_endpoints",co.includes("plan['endpoints'] == "+JSON.stringify(s.plan.endpoints).replaceAll('"',"'").replaceAll("','","', '")));
 ok("coordinator_counts",(co.match(/endpoint_count'\] == 3/g)||[]).length===2 && co.includes("review['accepted_dependencies'] == 86") && co.includes("target_closure'] == 87"));
 ok("fresh_paths",co.includes("D = ROOT / '"+s.D+"'") && co.includes("STAGING = Path('"+s.STAGING+"')") && restore.includes(s.D+"/hosted_runtime") && !restore.includes("profile_existing_pool_key_bridge/first_compile"));
 ok("fresh_workflow",wf.includes("branches: ["+s.branch+"]") && wf.includes("PACKAGE: "+s.P) && wf.includes(s.sourcePrefix) && wf.includes(s.workflowPath) && wf.includes(s.STAGING));
 ok("unchanged_bounds",s.plan.first_timeout_seconds===60 && s.plan.address_space_limit_bytes===8589934592 && s.plan.lean_threads===1 && s.plan.stack_kib===262144 && harness.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"));
 ok("new_source_compiler_ordinals",s.plan.new_target_compile_ordinal===2 && s.plan.changed_source_compile_ordinal===1 && s.plan.same_source_retry===false && s.plan.old_failed_source_recompiled===false);
 ok("original_failure_gate_before_restore",guard.indexOf("failure = prior_failure(")>0 && co.indexOf("dependency_readback = guard.require_dependencies(")<co.indexOf("state['phase'] = 'EXACT_INPUT_RESTORATION'"));
 ok("23_diagnostic_roles",s.diagnosticContract.roles.length===23 && eq(s.diagnosticContract.roles,b.diagnosticContract.roles) && s.plan.stdout_diagnostic.fixed_paths===23);
 ok("diagnostic_caps_unchanged",s.plan.stdout_diagnostic.maximum_file_bytes===2097152 && s.plan.stdout_diagnostic.maximum_total_bytes===8388608 && s.plan.stdout_diagnostic.chunk_bytes===3072);
 for(const[key,value]of Object.entries(s.plan))if(["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256","native_pool_binding"].includes(key))ok("future_null:"+key,value===null);
 const consumerRegions=[
 ["source_boundary",guard.slice(guard.indexOf("def require_dependencies(")),"boundary",sourceRecord],
 ["source_peer",guard.slice(guard.indexOf("def require_dependencies(")),"source_review",sourceReview],
 ["source_inventory",guard.slice(guard.indexOf("def require_dependencies(")),"source_inventory",sourceInventory],
 ["compile_inventory",guard.slice(guard.indexOf("def require_dependencies(")),"inventory",s.compileInventory],
 ["original_failure",s.priorFailureFunction,"verification",v],
 ["original_receipt",s.priorFailureFunction,"receipt",r],
 ["failure_contract",s.priorFailureFunction,"contract",s.failureContract],
 ["coordinator_plan",co,"plan",s.plan],
 ["guard_plan",guard,"plan",s.plan],
 ["installer_contract",installer,"contract",s.compileContract]
 ];
 for(const[role,code,name,obj]of consumerRegions){const re=new RegExp("\\b"+name+"\\['([^']+)'\\]","g");for(const key of new Set([...code.matchAll(re)].map(x=>x[1])))ok("actual_consumer_key:"+role+":"+key,Object.prototype.hasOwnProperty.call(obj,key));}
 return {schema:"p196-existing-pool-repair1-source-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,subject_calls:0,compiler_calls:0,AST_calls:0,original_intake_calls:0};
}
