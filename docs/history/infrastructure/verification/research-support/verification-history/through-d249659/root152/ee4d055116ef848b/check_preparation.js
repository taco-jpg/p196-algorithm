function check(input, hash) {
  const rows=[];
  function need(label, ok, detail=null) { rows.push({label,pass:!!ok,detail}); }
  const files=input.files, plan=JSON.parse(files["SOURCE_PLAN.json"]);
  const old=JSON.parse(files["ORIGINAL_SOURCE_PLAN.json"]);
  need("literal22_original_provider_rows", JSON.stringify(plan.providers)===JSON.stringify(old.providers));
  need("provider_count22",Object.keys(plan.providers).length===22);
  need("source_plan_exact_pin",hash(files["SOURCE_PLAN.json"]).git_blob==="dc6fb972aedc28a7ac5087a2ad93633d705024b7");
  let total=0;const done=new Set(),graph={};
  for(const module of plan.provider_build_order) {
    const row=plan.providers[module],path="source/"+module.replaceAll(".","/")+".lean.txt",body=files[path];
    need("provider_present:"+module,typeof body==="string");
    if(typeof body!=="string")continue;
    const p=hash(body);total+=p.bytes;
    need("provider_pin:"+module,["bytes","sha256","git_blob"].every(k=>p[k]===row.source[k]));
    const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    need("provider_header_imports:"+module,JSON.stringify(imports)===JSON.stringify(row.imports));
    need("provider_topological:"+module,imports.every(x=>done.has(x)||x==="Std"||x==="Lean"));
    graph[module]=imports;done.add(module);
  }
  need("provider_source_bytes557776",total===557776,total);
  const expected=["46e4b8b79620644f5e981787599049f26875683c","092900c3fe86bd68ec4d91112a65ebcad634fae0","002416e3d382d77d80e515dd44c75b620343dcfb"];
  const counts=[5,3,2];let full=0;
  for(let i=0;i<plan.targets.length;i++) {
    const target=plan.targets[i];full+=target.full_type_assertions;
    need("target_source:"+i,target.source.git_blob===expected[i]);
    need("target_count:"+i,target.full_type_assertions===counts[i]&&target.predicate_bodies===0);
    for(const role of ["source","full_audit","imported_audit"]) {
      const row=target[role],body=files[row.archive_path],p=hash(body);
      need("target_pin:"+i+":"+role,["bytes","sha256","git_blob"].every(k=>p[k]===row[k]));
      need("hierarchical_source_path:"+i+":"+role,row.archive_path==="source/"+row.materialized_path+".txt");
      const commands=body.split("\n").filter(l=>l.trimStart().startsWith("#"));
      need("query_inventory:"+i+":"+role,JSON.stringify(commands)===JSON.stringify(row.commands)&&row.queries.length===counts[i]);
      const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
      need("target_imports:"+i+":"+role,JSON.stringify(imports)===JSON.stringify(row.imports));
      if(role==="full_audit")need("full_literal_examples:"+i,[...body.matchAll(/^example(?:\s|\{|\()/gm)].length===counts[i]);
    }
    need("new_target_topological:"+i,target.source.imports.every(x=>done.has(x)));
    graph[target.module]=target.source.imports;done.add(target.module);
  }
  const visited=new Set();
  function visit(n){if(n==="Std"||n==="Lean"||visited.has(n))return;visited.add(n);for(const p of graph[n]||[])visit(p);}
  visit(plan.targets[2].module);
  need("minimal25_nodes",visited.size===25&&visited.size===Object.keys(graph).length);
  need("exact29_project_edges",Object.values(graph).flat().filter(x=>done.has(x)).length===29);
  need("exact10_full_types",full===10);
  const peers=JSON.parse(files["SOURCE_REVIEWS.json"]);
  need("three_complete_peer_records",peers.records.length===3);
  for(let i=0;i<3;i++){
    const p=peers.records[i],t=plan.targets[i];
    need("peer_whole_contract:"+i,p.module===t.module&&JSON.stringify(p.source)===JSON.stringify(t.source)&&JSON.stringify(p.full_audit)===JSON.stringify(t.full_audit)&&JSON.stringify(p.imported_audit)===JSON.stringify(t.imported_audit)&&p.observed_checks[1]===0);
    for(const role of ["map","report"])need("peer_pin:"+i+":"+role,hash(files[p[role].path]).git_blob===p[role].git_blob);
  }
  const official=JSON.parse(files["runtime/OFFICIAL_LEAN_MANIFEST.json"]);
  need("official_manifest_exact",hash(files["runtime/OFFICIAL_LEAN_MANIFEST.json"]).git_blob==="d392341c9f9b15cef158bac0b339345a934ddbd8");
  need("runtime4617",official.files.length===4617);
  need("runtime4605_regular",official.files.filter(x=>x.type==="file").length===4605);
  need("runtime12_links",official.files.filter(x=>x.type==="symlink").length===12);
  need("common_literal_pin",hash(files["native_common.py"]).git_blob==="f11b611f6815f44ae6f966712e0df0a22e49fc83");
  need("runtime_selected_pin",hash(files["restore_runtime.py"]).git_blob==="1200836533ac014fc57f8be9f532a70b0173ad12");
  need("runtime_matching_import",files["restore_runtime.py"].includes("import native_common as common")&&files["restore_runtime.py"].includes("from native_common import "));
  const workflow=files["workflow.yml.txt"];
  for(const [name,file] of [["common","native_common.py"],["guard","guard.py"],["maintenance","maintenance.py"],["native","run_native.py"]])
    need("workflow_bootstrap_pin:"+name,workflow.includes(hash(files[file]).sha256));
  need("maintenance_receipt_env_key",workflow.includes("          TERMINAL_MAINTENANCE_SHA256:")&&files["run_native.py"].includes('os.environ.get("TERMINAL_MAINTENANCE_SHA256")'));
  need("runtime_direct_function_call",files["run_native.py"].includes("runtime_before = restore(")&&!files["run_native.py"].includes('"tooling", "restore'));
  need("permissions_read_only",workflow.includes("  contents: read\n  actions: read\n")&&!/\bwrite\b/.test(workflow));
  need("temporary_ref_only",workflow.includes("      - research/direct196-terminal-three-5c8c\n")&&!/branches:\s*\[main\]/.test(workflow));
  need("native_needs_maintenance",workflow.includes("    needs: maintenance")&&workflow.includes("needs.maintenance.outputs.native_ready == 'true'"));
  need("checkout_shallow",workflow.includes("fetch-depth: 1")&&!workflow.includes("fetch-depth: 0"));
  need("credentials_not_persisted",workflow.split("persist-credentials: false").length===3);
  need("three_artifact_exports",workflow.split("uses: actions/upload-artifact@").length===4);
  need("unmodified_required_script_names",["tools/research_catalog.py","tools/check_references.py","tools/audit_checkpoints.py","tools/audit_preservation.py","tools/check_documentation_language.py","tools/verify.py"].every(x=>files["maintenance.py"].includes(x)));
  need("generator_owned_outputs",files["maintenance.py"].includes("catalog.OUTPUTS")&&files["maintenance.py"].includes("catalog.OBSOLETE_OUTPUTS"));
  need("unchanged_provider_build_scope",files["run_native.py"].includes('"unchanged_source_compile"')&&files["run_native.py"].includes('"old_provider_replay_invocations": 0'));
  need("only_new_module_replay",files["run_native.py"].split("[str(checker), module]").length===2);
  need("all_four_new_gates",["strict_compile","official_same_object_replay","imported_axiom_audit","full_literal_audit"].every(x=>files["run_native.py"].includes('"'+x+'"')));
  need("no_automatic_retry",!files["run_native.py"].includes("retry")||files["run_native.py"].includes("no retry or reconstruction"));
  need("guard_whole_raw_workflow",files["guard.py"].includes("WORKFLOW in files")&&files["guard.py"].includes("disk.read_bytes() == raw"));
  need("guard_modes_and_whole_delta",files["guard.py"].includes('old.get(path) == row["old"] and new.get(path) == row["new"]'));
  need("guard_first_run_attempt",files["guard.py"].includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
  need("guard_normal_push",files["guard.py"].includes('not event.get("deleted") and not event.get("forced")'));
  for(const path of Object.keys(files))need("no_active_lean_archive:"+path,!path.endsWith(".lean"));
  return {schema:"p196.terminal.preparation-static-checks.v1",status:rows.every(x=>x.pass)?"PASS_STATIC_SOURCE_METADATA_CHECKS":"FINDINGS",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,
    qualification:"Actual JavaScript source/metadata checks only. Python parsing, runtime restoration, Lean compilation and Actions execution have not been performed.",
    native_actions:0,provider_compilations:0,ref_mutations:0};
}
