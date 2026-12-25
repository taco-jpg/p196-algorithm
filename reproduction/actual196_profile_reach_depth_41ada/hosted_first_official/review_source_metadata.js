function validateDepthHostedSources(files,parent,baseline,receipt,officialSourceManifest,remoteRows,verify,H,U){
 const checks=[];function need(ok,label){checks.push({label,pass:!!ok});if(!ok)throw Error(label);}
 const parsed=n=>JSON.parse(files[n]),p=parsed("plan.json"),r=parsed("requirements.json"),q=parsed("expected/plan.json"),inv=parsed("reference/import_inventory.json"),spec=parsed("reference/endpoint_plan.json"),report=parsed("reference/original_compiled_only_report.json");
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_reach_depth/compile_repair_0001",g=d+"/official_gate";
 const map=new Map(r.destinations.map(x=>[x.path,x]));
 need(r.destinations.length===map.size&&map.size===1030&&Object.keys(r.contents).length===688,"Exact1030/688");
 need(baseline.destinations.length===819&&Object.keys(baseline.contents).length===542,"Original819/542");
 for(const row of baseline.destinations)need(JSON.stringify(row)===JSON.stringify(map.get(row.path)),"Original destination "+row.path);
 for(const[k,v]of Object.entries(baseline.contents))need(JSON.stringify(v)===JSON.stringify(r.contents[k]),"Original content "+k);
 for(const row of r.destinations){
  const c=r.contents[row.content_key];
  need(row.path.startsWith(root+"/")&&!row.path.includes("/../")&&row.sha256===row.content_key&&c&&c.sha256===row.sha256&&c.bytes===row.bytes,"Destination/content "+row.path);
  need(!row.path.startsWith(d+"/hosted_official_runtime/"),"Runtime disjoint "+row.path);
 }
 need(r.required_paths===1030&&r.distinct_payloads===688&&r.required_bytes===r.destinations.reduce((s,x)=>s+x.bytes,0),"Requirements counts");
 need(JSON.stringify(r.runtime)===JSON.stringify(baseline.runtime)&&JSON.stringify(r.artifacts)===JSON.stringify(baseline.artifacts),"Original runtime/archive descriptors");
 need(p.protected_paths===1030&&p.distinct_payloads===688&&p.official_plan_files===1030&&p.actual_official_expected_protection_entries===1188,"Plan scopes");
 need(Object.keys(q.files).length===1030,"Strict file count");
 for(const[name,pin]of Object.entries(q.files)){const row=map.get(root+"/"+name);need(row&&row.sha256===pin.sha256&&row.bytes===pin.bytes,"Strict input "+name);}
 need(Object.keys(receipt.protected_inputs_before).length===820&&JSON.stringify(receipt.protected_inputs_before)===JSON.stringify(receipt.protected_inputs_after),"Original compile820");
 for(const[path,h]of Object.entries(receipt.protected_inputs_before))need(map.get(path)?.sha256===h&&q.files[path.slice(root.length+1)]?.sha256===h,"Original compile key "+path);
 need(receipt.status==="COMPILER_SUCCESS"&&receipt.object_sha256===p.object_sha256&&receipt.object_bytes===649728&&receipt.source_sha256===p.source_sha256,"Genuine original repaired object");
 need(receipt.harness_sha256===p.harness_sha256&&receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592,"Actual strict compile bounds");

 need(p.module==="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth"&&p.module_count===1&&p.endpoint_count===8,"Exact one/eight");
 need(inv.modules.length===79&&Object.keys(q.accepted_module_pins).length===79&&Object.keys(q.closures.ProfileReachDepth).length===80,"Accepted79/complete80");
 for(const row of inv.modules){
  need(JSON.stringify(q.accepted_module_pins[row.module])===JSON.stringify({source:row.source_sha256,object:row.object_sha256}),"Accepted module "+row.module);
  for(const kind of ["source","object"])need(map.get(root+"/"+row[kind])?.sha256===row[kind+"_sha256"]&&receipt.protected_inputs_before[root+"/"+row[kind]]===row[kind+"_sha256"],"Imported "+kind+" "+row.module);
 }
 need(Object.keys(report.complete_closure).length===80&&Object.entries(report.complete_closure).every(([m,pin])=>q.closures.ProfileReachDepth[m]?.source===pin.source&&q.closures.ProfileReachDepth[m]?.object===pin.object),"Genuine compiled closure");
 need(p.object_sha256===report.object_sha256&&p.object_bytes===report.object_bytes&&p.compile_receipt_sha256===report.compile_receipt_sha256,"Original object chain");
 need(JSON.stringify(p.endpoints)===JSON.stringify(spec.endpoints.map(n=>spec.namespace+"."+n)),"Exact endpoint order");
 need(q.source_endpoint_plan_sha256===H(files["reference/endpoint_plan.json"])&&q.published_endpoint_plan_sha256===q.source_endpoint_plan_sha256,"Actual endpoint references");
 const ready=map.get(d+"/hosted_runtime/NATIVE_RUNTIME_READY.json");
 need(ready?.sha256==="f7dade2d0662ac6b3b7f7aefeb21dd85779fbb48e6050d834801431e5200213a"&&ready.bytes===3953&&H(files["reference/original_runtime_READY.json"])===ready.sha256,"Original READY");
 need(p.new_official_runtime_directory===d+"/hosted_official_runtime"&&r.new_runtime_destination===p.new_official_runtime_directory,"Separate runtime");
 const pins={workflow_sha256:"workflow.yml.draft",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",official_plan_sha256:"expected/plan.json",wrapper_sha256:"expected/run_first_replay.py",scope_template_review_sha256:"independent_scope_template_review.json",freezer_source_review_sha256:"independent_freezer_source_review.json",original_intake_review_sha256:"independent_compiled_evidence_review.json",diagnostic_printer_sha256:"print_retained_diagnostics.py",parent_source_inventory_sha256:"history/parent_source_inventory.json",compiled_report_sha256:"reference/original_compiled_only_report.json",compile_receipt_sha256:"reference/original_compile_receipt.json",inventory_sha256:"reference/import_inventory.json",endpoint_plan_sha256:"reference/endpoint_plan.json"};
 for(const[key,path]of Object.entries(pins))need(p[key]===H(files[path]),"Plan pin "+key);
 need(files["run_first_official.py"].includes("PLAN_SHA = '"+H(files["plan.json"])+"'"),"Coordinator plan pin");
 need(files["restore_inputs.py"].includes("REQUIREMENTS_SHA = '"+H(files["requirements.json"])+"'"),"Restorer pin");

 for(const[name,path]of [["coordinator","run_first_official.py"],["restorer","restore_inputs.py"],["workflow","workflow.yml.draft"],["diagnostic_printer","print_retained_diagnostics.py"]]){
  const x=parsed("derivations/"+name+".json");need(x.operation_count===x.operations.length,"Operation count "+name);
  verify(parent[path],files[path],x.operations);need(true,"Exact forward/inverse "+name);
  need(x.parent_identity.sha256===H(parent[path])&&x.output_identity.sha256===H(files[path]),"Derivation identity "+name);
 }
 const pd=parsed("derivations/plan.json"),restored=JSON.parse(files["plan.json"]);
 for(const x of pd.changes){need(JSON.stringify(restored[x.field])===JSON.stringify(x.after),"Plan field "+x.field);if(x.had_before)restored[x.field]=x.before;else delete restored[x.field];}
 need(JSON.stringify(restored,null,2)+"\n"===parent["plan.json"],"Plan exact inverse");
 for(const path of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])need(files[path]===parent[path],"Unchanged helper "+path);
 need(p.per_stage_timeout_seconds===1200&&p.official_wrapper_outer_timeout_seconds===2460&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1,"Unchanged proof limits");
 need(files["run_first_official.py"].includes("lean-4.19.0-linux")&&files["restore_inputs.py"].includes("lean-4.19.0-linux"),"Pinned Lean version");
 need(!["original_extra_rows","original_compile_entries","original_official_entries"].some(k=>Object.prototype.hasOwnProperty.call(p,k)),"No stale counters");
 need(files["run_first_official.py"].includes("metadata_http_failure")&&files["restore_inputs.py"].includes("diagnostic_response_body_reads")&&p.HTTP_diagnostics.additional_requests===0,"Safe HTTP diagnostics");
 need(p.same_job_diagnostic_files===25&&p.diagnostic_max_file_bytes===2097152&&p.diagnostic_max_total_bytes===8388608,"Bounded original diagnostics");
 need(files["print_retained_diagnostics.py"].includes("('imported_axiom_source', ATTEMPT / 'AxiomAudit.lean', ROOT)")&&files["print_retained_diagnostics.py"].includes("('actual_official_plan', GATE / 'plan.json', ROOT)"),"Original audit source and plan retained");
 const pi=parsed("history/parent_source_inventory.json");need(pi.files.length===107&&pi.commit===p.compile_preparation_commit&&pi.prefix===p.parent_source_prefix,"All107 preparation identities");
 for(const row of pi.files){const remote=remoteRows.find(x=>x.path==="compile_preparation/"+row.path),pin=officialSourceManifest.files["compile_preparation/"+row.path];need(remote?.git_blob===row.git_blob&&remote.bytes===row.bytes&&pin.sha256===row.sha256,"Preparation "+row.path);}
 need(H(files["reference/original_failed_compile_receipt.json"])===p.original_failed_compile.receipt_sha256&&parsed("reference/original_failed_compile_receipt.json").status==="COMPILER_ERROR","Original failed compilation preserved");
 need(p.global_target_compile_ordinal===2&&p.repaired_source_local_attempt===1&&p.original_compile_archive_downloaded===false,"Original attempt/custody history");
 for(const k of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt"])need(p[k]===null,"Future actual field null "+k);
 return {status:"PASS_SOURCE_ONLY_METADATA_CORRESPONDENCE_NOT_EXECUTION",checks_passed:checks.length,checks,requirements:1030,payloads:688,original_paths:819,original_compile_keys:820,accepted_imports:79,closure:80,expected_plan_files:1030,expected_invocation_keys:1188,source_compiles:0,freezer_calls:0,wrapper_calls:0,restoration_calls:0,AST_calls:0,YAML_calls:0,proof_calls:0,archive_calls:0,controls:0,native_queries:0};
}
