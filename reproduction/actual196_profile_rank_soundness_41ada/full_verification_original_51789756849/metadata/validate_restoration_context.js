function validateRankRestorationContext(d,requirements,hosted,sourceFiles,dispatch,activation,run,artifact,H){
 const checks=[];const need=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)throw Error(l);},norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b,l)=>need(JSON.stringify(norm(a))===JSON.stringify(norm(b)),l);
 const j=r=>JSON.parse(d.files[r].utf8),restored=j("restored_inputs"),freeze=j("actual_freeze_receipt"),context=j("coordinator_context"),layout=j("runtime_layout_receipt"),ready=j("new_runtime_ready"),report=j("official_execution_report"),inv=j("official_invocation"),off=j("official_stage_receipt");
 need(restored.status==="EXACT_973_SOURCE_BOUND_INPUTS_RESTORED"&&restored.requirements_sha256===hosted.requirements_sha256,"actual restored inputs bind frozen requirements");
 eq([restored.source_object_import_pairs,restored.original_protected_paths,restored.actual_compile_protected_paths,restored.original_bytes_reconstructed_or_recompiled,restored.compiled_target_restored_without_recompile,restored.p196_compilations,restored.p196_replays],[79,819,820,false,true,0,0],"restoration exact scope");
 const expected={};for(const row of requirements.destinations){need(!(row.path in expected),"unique restored path "+row.path);expected[row.path]=row.sha256;need(restored.restored_files[row.path]===row.sha256,"actual restored original bytes "+row.path);}
 eq(restored.restored_files,expected,"all973 restored paths exact");need(Object.keys(expected).length===973,"973 restoration entries");
 for(const k of ["plan_sha256","wrapper_sha256","template_sha256","freezer_sha256","helper_sha256","source_sha256","object_sha256","compile_receipt_sha256"]){const key=k==="plan_sha256"?"official_plan_sha256":k;need(freeze[k]===hosted[key],"actual freezer "+k);}
 eq([freeze.modules,freeze.endpoints,freeze.accepted_imports,freeze.closure_modules,freeze.protected_files,freeze.compiler_calls,freeze.checker_calls,freeze.controls_executed,freeze.old_proof_replays],[1,3,79,80,944,0,0,0,0],"metadata freezer no proof");
 eq(context.dispatch,dispatch,"source-bound dispatch literal exact");
 need(context.independent_review_sha256===activation.root_review_sha256&&context.source_commit.sha===run.head_sha,"original context review/source");
 eq(context.source_commit.parents.map(x=>x.sha),[activation.parent],"original context one reviewed parent");
 eq([context.original_run.id,context.original_run.head_sha,context.original_run.run_attempt],[run.id,run.head_sha,1],"original context run");
 need(context.source_run_listing.total_count===1&&context.source_run_listing.workflow_runs.length===1&&context.source_run_listing.workflow_runs[0].id===run.id,"source listing one original invocation");
 for(const [k,v] of Object.entries(context.bindings)){need(dispatch[k]===v,"dispatch actual binding "+k);}
 eq([context.compiler_helper_invocations,context.official_replays],[0,0],"context before first official has no proof");
 need(context.bindings.hosted_plan_sha256===H(sourceFiles["plan.json"])&&context.bindings.coordinator_sha256===H(sourceFiles["run_first_official.py"])&&context.bindings.source_manifest_sha256===H(sourceFiles["source_manifest.json"]),"original context exact reviewed code");
 need(ready.status==="READY_PINNED_TOOLS_ONLY"&&ready.lean_sha256===hosted.runtime.compiler_sha256&&ready.checker_sha256===hosted.runtime.checker_sha256&&ready.manifest_sha256===hosted.runtime.manifest_sha256&&ready.bundle_sha256===hosted.runtime.bundle_sha256,"exact isolated official runtime");
 need(ready.lean.startsWith(hosted.new_official_runtime_directory+"/")&&ready.checker.startsWith(hosted.new_official_runtime_directory+"/"),"new runtime distinct owned path");
 need(requirements.destinations.every(x=>x.path!==hosted.new_official_runtime_directory&&!x.path.startsWith(hosted.new_official_runtime_directory+"/")),"runtime separate from all973 retained inputs");
 eq([ready.p196_compilations,ready.p196_replays,layout.p196_compilations,layout.p196_replays],[0,0,0,0],"restoration did not compile/replay P196");
 need(layout.original_ready_sha256===d.files.new_runtime_ready.sha256&&layout.compiler_sha256===hosted.runtime.compiler_sha256&&layout.checker_sha256===hosted.runtime.checker_sha256,"actual canonical runtime layout matches isolated exact tools");
 eq(ready.tool_probes,["lean --version","ldd lean","ldd lean4checker"],"only original runtime version/link probes");
 need(ready.whole_workflow_catalog_failure_preserved===true&&ready.repository_catalog_outcome==="failure","historical runtime catalogue outcome retained without upgrading it");
 need(ready.dynamic_link_evidence.every(x=>x.returncode===0)&&ready.version_output.includes("version 4.19.0"),"actual restored runtime version/link evidence");
 need(inv.LEAN_SYSROOT==="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux"&&off.environment.LEAN_PATH==="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean"&&off.environment.LEAN_NUM_THREADS==="1","actual wrapper sysroot and helper-recorded import/thread environment");
 need(report.all_restored_bytes_unchanged===true,"terminal report records all restored bytes unchanged");
 need(artifact.id===17850830773&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.size_in_bytes===12559951&&artifact.digest==="sha256:1ee630fca40c43b544ec0ea5495fac17172cd5ae8e87a074db33220fe366ceb5","original complete artifact descriptor");
 return {schema:"p196-rank-original-restoration-context-readback-v1",status:"PASS_EXACT_ORIGINAL_RESTORATION_AND_PROVENANCE",checks:checks.length,restored_paths:973,accepted_dependencies:79,new_official_runtime:hosted.new_official_runtime_directory,original_runtime_ready_preserved:true,historical_runtime_catalogue_failure_preserved:true,original_archive_downloads:0,original_archive_scans:0,new_proof_calls:0,new_compiler_calls:0,check_records:checks};
}
