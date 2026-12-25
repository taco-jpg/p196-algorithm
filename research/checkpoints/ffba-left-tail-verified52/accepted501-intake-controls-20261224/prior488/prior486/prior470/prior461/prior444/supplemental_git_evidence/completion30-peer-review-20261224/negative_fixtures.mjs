import fs from 'node:fs';
const validate = function(d) {
 const checks=[], canon=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>canon(a)===canon(b),c=d.candidate,s=d.source_manifest,a=d.source_aggregate,b=d.source_binding,reg=d.registry;
 ck("current_commit_identity",d.commit.sha===c.commit&&d.commit.tree.sha===c.tree);
 ck("current_sole_parent",eq(d.commit.parents.map(x=>x.sha),[c.predecessor]));
 ck("predecessor_has_four_ordered_history_parents",eq(d.predecessor.parents.map(x=>x.sha),["5c9cdd304cc9a556044387bdf12b47512fff70c5","1da02c9a925314d09b7e9839ce4eb9918fbcd999","b444fb8bdb6c699a413e75429f16f8e310a8b80f","3d60116749eaae84e0ce25da9317cbce0fd51d0d"]));
 ck("complete_scoped_closure835",Object.keys(d.closure).length===835&&Object.keys(d.actual_tree).length===835);
 for(const [p,f]of Object.entries(d.closure)){const t=d.actual_tree[p];ck("actual_tree:"+p,!!t&&t.sha===f.git_blob_sha&&t.size===f.bytes&&t.mode==="100644"&&t.type==="blob");}
 for(const r of d.raw_content_rechecks)ck("exact_raw_sha_bytes:"+r.path,r.matches);
 ck("fresh_or_cached_full_content188",d.raw_content_rechecks.length===188);
 ck("prior647_unchanged_merkle_and_bound_metadata",d.prior647.status==="PASS_EXACT_PRIOR647_TREE_REUSE"&&d.prior647.tree_equal&&d.prior647.files===647&&d.prior647.mismatches.length===0);
 const pins=d.control_manifest.files;
 ck("execution_pins824_unique",pins.length===824&&new Set(pins.map(x=>x.path)).size===824);
 for(const f of pins){const z=d.closure[f.path];ck("pin:"+f.path,!!z&&z.sha256===f.sha256&&z.bytes===f.bytes);}
 const sp=b.source_prefix,ip="research/checkpoints/ffba-left-tail-verified52/accepted439-intake-controls-20261224/";
 const partition={source:pins.filter(x=>x.path.startsWith(sp+"/")).length,intake:pins.filter(x=>x.path.startsWith(ip)).length,controller:pins.filter(x=>x.path.startsWith(c.prefix+"/")).length,downloader:pins.filter(x=>x.path.endsWith("/inventory.py")&&!x.path.startsWith(sp+"/")&&!x.path.startsWith(ip)).length};
 ck("partition117_698_8_1",eq(partition,{source:117,intake:698,controller:8,downloader:1}),partition);
 ck("current_manifest_and_scopes",s.new_module_count===36&&s.endpoint_audit_count===68&&s.accepted_count===439&&s.targets.length===36&&eq(s.scope,a.scope)&&eq(s.scope,d.embedded.TARGET_SCOPE)&&eq(s.accepted_context,a.accepted_context)&&eq(s.accepted_context,d.embedded.ACCEPTED_CONTEXT));
 ck("review_binding_array_contract",Array.isArray(b.new_registry_roots)&&b.new_registry_roots.length===3&&eq(b.new_registry_roots,a.source_packet.roots)&&Array.isArray(b.accepted_direct_dependencies)&&b.accepted_direct_dependencies.length===24&&eq(b.accepted_direct_dependencies,a.accepted_direct_dependencies));
 ck("source117_tree_binding_contract",b.frozen_file_count===117&&b.actual_tree_file_readbacks.length===117&&b.frozen_utf8_bytes===1309626&&b.status==="ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS");
 const core=d.core.pairs,accepted=new Map(core.map(x=>[x.module,x])),newNames=new Set(s.targets.map(x=>x.module));
 ck("exact439_unique",core.length===439&&accepted.size===439);
 ck("new36_unique_disjoint",newNames.size===36&&s.targets.every(x=>!accepted.has(x.module)));
 ck("registry_exact_order",eq(reg.modules,s.targets.map(x=>x.module))&&eq(reg.endpoints,s.targets.flatMap(x=>x.endpoints))&&reg.endpoints.length===68&&new Set(reg.endpoints).size===68);
 const seen=new Set(accepted.keys()),direct=new Set(),usedNew=new Set();
 for(const t of s.targets){
   const z=d.closure[sp+"/"+t.source_path];ck("new_source_pin:"+t.module,!!z&&z.sha256===t.source_sha256&&z.bytes===t.source_utf8_bytes);
   ck("new_endpoints_owner:"+t.module,t.endpoints.every(e=>reg.endpoint_modules[e]===t.module));
   ck("topological_imports:"+t.module,t.imports.every(i=>i==="Init"||i==="Std"||i.startsWith("Lean")||seen.has(i)));
   for(const i of t.imports){if(accepted.has(i))direct.add(i);if(newNames.has(i))usedNew.add(i);}
   seen.add(t.module);
 }
 ck("accepted_direct24_exact",direct.size===24&&eq([...direct].sort(),b.accepted_direct_dependencies.map(x=>x.module).sort()));
 for(const t of b.accepted_direct_dependencies)ck("accepted_direct_tuple:"+t.module,eq(t,accepted.get(t.module)));
 ck("new_roots3_exact",eq([...newNames].filter(x=>!usedNew.has(x)).sort(),[...b.new_registry_roots].sort()));
 ck("new_target_rows_full_exact",eq(d.embedded.REVIEWED_TARGET_ROWS,s.targets));
 ck("source_all_pending_and_no_execution",b.all_selected_proof_checks==="PENDING"&&["compiler_calls","checker_calls","numeric_queries","intake_calls","accepted_proof_reruns"].every(k=>b[k]===0)&&s.accepted_context.all_selected_proof_checks==="PENDING");
 for(const [k,v]of Object.entries(d.exact_correction))ck("exact_correction:"+k,v===true);
 for(const q of d.baseline)ck("baseline_exact:"+q.name,q.exact);
 ck("baseline_three_function_names",eq(d.baseline.map(x=>x.name),["gate_targets","read_plan","main"]));
 ck("current439_adapter_filename",d.runner.includes('INTAKE_DIR/"intake_reuse439.py"')&&!d.runner.includes('INTAKE_DIR/"intake_reuse426.py"'));
 ck("current_array_length_and_equality_predicates",d.runner.includes('len(b["new_registry_roots"]) == 3')&&d.runner.includes('b["new_registry_roots"] == s["source_packet"]["roots"]')&&d.runner.includes('len(b["accepted_direct_dependencies"]) == 24')&&d.runner.includes('b["accepted_direct_dependencies"] == s["accepted_direct_dependencies"]'));
 ck("same_original_artifact",s.accepted_context.completion29.original_artifact===17834065800&&s.accepted_context.completion29.original_artifact_bytes===339026645&&s.accepted_context.completion29.original_artifact_sha256==="9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d");
 ck("original29_individual_acceptance_only",d.intake_root_review.previous_pairs===426&&d.intake_root_review.new_original_passes===13&&d.intake_root_review.accepted_pairs===439&&d.intake_root_review.new_original_imported_endpoint_audits===24&&!d.intake_root_review.original_evidence.whole_original_gate_passed);
 ck("439_first_runtime_explicit_pending",d.intake_root_review.current_adapter_runtime_metadata_validated===false&&d.intake_root_review.prepare_calls===0&&d.intake_root_review.read_intake_calls===0&&d.intake_root_review.first_runtime==="PENDING_BLOCKING_STATIC_IMPORT_AND_PREPARE_IN_COMPLETION30");
 ck("only_fresh_push_trigger",d.workflow.includes("research/ffba-completion30-20261224")&&!d.workflow.includes("workflow_dispatch")&&!d.workflow.includes("schedule:")&&d.workflow.includes("cancel-in-progress: false")&&!d.workflow.includes("continue-on-error"));
 ck("read_only_permissions_no_checkout_credentials",d.workflow.includes("contents: read")&&d.workflow.includes("actions: read")&&d.workflow.includes("persist-credentials: false"));
 ck("bounded_installer_retry",d.workflow.includes("--retry 4")&&d.workflow.includes("--retry-max-time 90")&&d.workflow.includes("--connect-timeout 15")&&d.workflow.includes("--max-time 60"));
 ck("always_preservation_twice",(d.workflow.match(/if: always\(\)/g)||[]).length===2&&d.workflow.includes("retention-days: 90")&&d.workflow.includes("if-no-files-found: error"));
 ck("process_wall_limit1200",d.helper_contract.run_process.includes("timeout=1200")&&d.helper_contract.run_process.includes('code = "WALL_TIMEOUT_1200"'));
 ck("failed_object_quarantine_preserves_hash",d.helper_contract.quarantine_target.includes("target.rename(destination)")&&d.helper_contract.quarantine_target.includes("sha(destination) == wanted")&&d.helper_contract.quarantine_target.includes('"accepted":False'));
 ck("validator_blocks_subprocess",d.validator.includes("subprocess")&&d.validator.includes("validate_imports")&&d.validator.includes("gate_targets")&&d.validator.includes("read_intake"));
 return {schema:"p196-completion30-independent-v8-data-validation/v1",execution:"FUNCTIONS_V8_TEXT_JSON_HASH_AND_TREE_METADATA_ONLY",native_python_ast:false,native_validator:false,adapter_imports:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,numeric_queries:0,artifact_downloads:0,object_member_reads:0,ref_updates:0,candidate:c.commit,tree:c.tree,checks,check_count:checks.length,all_passed:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass)};
};
const runFixtures = function(input,validate) {
 const cases=[
 ["duplicate_execution_pin",d=>d.control_manifest.files[1]={...d.control_manifest.files[0]}],
 ["modified_execution_pin_hash",d=>d.control_manifest.files[0].sha256="0".repeat(64)],
 ["path_not_in_actual_tree",d=>d.control_manifest.files[0].path="../unbound.py"],
 ["old_integer_root_schema",d=>d.source_binding.new_registry_roots=3],
 ["same_count_wrong_root",d=>d.source_binding.new_registry_roots[0]="P196.UnreviewedRoot"],
 ["same_count_wrong_accepted_tuple",d=>d.source_binding.accepted_direct_dependencies[0].object_sha256="0".repeat(64)],
 ["stale426_adapter_filename",d=>d.runner=d.runner.replace('INTAKE_DIR/"intake_reuse439.py"','INTAKE_DIR/"intake_reuse426.py"')],
 ["accepted_module_selected",d=>d.source_manifest.targets[0].module=d.core.pairs[0].module],
 ["wrong_endpoint_owner",d=>d.registry.endpoint_modules[d.registry.endpoints[0]]="P196.UnreviewedOwner"],
 ["wrong_original_artifact",d=>d.source_manifest.accepted_context.completion29.original_artifact=0],
 ["changed_review_scope",d=>d.source_manifest.scope.original29_accepted13_selected=1],
 ["selected_proofs_falsely_accepted",d=>d.source_binding.all_selected_proof_checks="PASS"],
 ["omitted_failure_preservation",d=>d.workflow=d.workflow.replace("if: always()","if: success()")],
 ["unexpected_manual_trigger",d=>d.workflow+="\nworkflow_dispatch:\n"],
 ["reduced_accepted_core",d=>d.core.pairs.pop()],
 ["changed_actual_git_blob",d=>d.actual_tree[Object.keys(d.actual_tree)[0]].sha="0".repeat(40)],
 ["wrong_executable_file_mode",d=>d.actual_tree[Object.keys(d.actual_tree)[0]].mode="120000"],
 ["false_current439_runtime_claim",d=>d.intake_root_review.current_adapter_runtime_metadata_validated=true],
 ["weakened_exact_array_predicate",d=>d.runner=d.runner.replace('b["new_registry_roots"] == s["source_packet"]["roots"]',"True")],
 ["incomplete_original_artifact_acceptance",d=>d.intake_root_review.original_evidence.whole_original_gate_passed=true]
 ];
 const rows=cases.map(([name,mutate])=>{
   const d=JSON.parse(JSON.stringify(input));mutate(d);
   try{const r=validate(d);return{name,rejected:!r.all_passed,failed_checks:r.failures.map(x=>x.name),mode:"V8_DATA_CONTRACT_PROJECTION_ONLY"};}
   catch(e){return{name,rejected:true,structural_error:String(e),mode:"V8_DATA_CONTRACT_PROJECTION_ONLY"};}
 });
 return{schema:"p196-completion30-targeted-metadata-negative-fixtures/v1",scope:"Copies of the exact read metadata; not execution of Python controller, Lean proofs, intake or source arithmetic.",fixtures:rows,count:rows.length,all_rejected:rows.every(x=>x.rejected),native_python_calls:0,proof_calls:0,intake_calls:0};
};
const input=JSON.parse(fs.readFileSync(process.argv[2] ?? 'validation_input.json','utf8'));
const report=runFixtures(input,validate);
process.stdout.write(JSON.stringify(report,null,2)+'\n');
process.exitCode=report.all_rejected?0:1;
