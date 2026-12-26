function validateConstructorOfficialSource(F,A,H) {
  const checks=[],selectors=[],unchanged=[];
  const check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}"):JSON.stringify(x);
  const eq=(a,b)=>canonical(a)===canonical(b),J=p=>JSON.parse(F[p]),pin=p=>H(F[p]);
  const O="original_hosted_compile_source/",d="native_seed196_constructor/first_compile",root="/workspace/scratch/41adaf5a294f";
  const p=J("plan.json"),seed=J("plan_seed.json"),strict=J("expected/plan.json"),frozen=J("frozen_inputs.json"),req=J("requirements.json"),index=J("checkout_payload_index.json"),bind=J("actual_compile_acceptance.json");
  const inp=J(O+"compile_source/harness/execution_inputs.json"),inv=J(O+"compile_source/harness/import_inventory.json"),ep=J(O+"compile_source/harness/endpoint_plan.json");
  const receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),peer=J("original_compile_evidence/independent_strict_review.json"),custody=J("original_compile_evidence/decoded_custody.json");
  const oldreq=J(O+"requirements.json"),oldIndex=J(O+"checkout_payload_index.json");
  const mod="P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor",group="Seed196Constructor",ns="Agent104.DFASafety.NativeCNF.Seed196Constructor",row=seed.modules[0];
  const qualified=["constructor196_facts_sound","constructor196_rules_checked","constructor196_relabel","constructor196_same_assignment"].map(x=>ns+"."+x);
  check("exact-1-4-30-31-scope",p.module===mod&&p.module_count===1&&p.endpoint_count===4&&p.accepted_dependencies===30&&p.target_closure===31);
  check("genuine-original-compile",receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.module===mod&&receipt.source_sha256===p.source_sha256&&receipt.object_sha256===p.object_sha256&&receipt.object_bytes===1417416);
  check("original-tools-limits",receipt.harness_sha256===p.harness_sha256&&receipt.compiler_sha256===p.runtime.compiler_sha256&&receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.official_replay===false&&receipt.old_import_build===false);
  check("closed-original-intake",custody.original_log_requests===1&&custody.decoder_invocations===1&&custody.original_intake_closed===true&&custody.original_artifact_reads===0&&custody.new_source_compiler_calls===1&&custody.global_constructor_compiler_calls===2);
  check("genuine-binding",bind.source_commit===custody.source_commit&&bind.run_id===51903072892&&bind.job_id===160470853999&&bind.attempt===1&&bind.custody_commit===p.compiled_result_commit&&bind.original_log_and_decoder_closed===true&&bind.original_artifact_acquisitions===0);
  check("independent-peer",pin("original_compile_evidence/independent_strict_review.json").sha256===p.independent_actual_strict_review_sha256&&peer.status==="PASS_NATIVE_SEED196_CONSTRUCTOR_ORIGINAL_STRICT_COMPILE"&&peer.compile_status==="ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING");
  for(const a of bind.independent_acceptance.assertions){let v=peer;for(const k of a.path){check("peer-path-"+a.path.join("."),v!==null&&typeof v==="object"&&Object.hasOwn(v,k));v=v[k];}check("peer-value-"+a.path.join("."),eq(v,a.equals));selectors.push({file:"original_compile_evidence/independent_strict_review.json",path:a.path,expected:a.equals});}
  const old=Object.fromEntries(inp.protected_files.map(x=>[x.path,x.sha256]));
  check("71-original-inputs",Object.keys(old).length===inp.protected_files.length&&inp.protected_files.length===71);
  old[root+"/"+row.source]=p.source_sha256;
  check("72-protected-before-after",Object.keys(old).length===72&&eq(receipt.protected_inputs_before,old)&&eq(receipt.protected_inputs_after,old)&&receipt.protected_inputs_unchanged===true);
  for(const r of inp.protected_files){const rel=r.path.slice(root.length+1);check("original-input-"+rel,r.path.startsWith(root+"/")&&strict.files[rel]?.sha256===r.sha256&&strict.files[rel]?.bytes===r.bytes);}
  const pairs=Object.fromEntries(inv.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  const closure={...pairs,[mod]:{source:p.source_sha256,object:p.object_sha256}};
  check("30-imports-31-closure",inv.modules.length===30&&Object.keys(pairs).length===30&&inv.accepted_dependency_modules===30&&inv.prospective_total_module_closure===31&&eq(seed.accepted_module_pins,pairs)&&eq(seed.closures,{[group]:closure})&&eq(report.complete_closure,closure));
  check("actual-endpoint-schema",ep.new_module_count===1&&ep.endpoint_count===4&&eq(ep.endpoints,qualified)&&ep.module===mod&&ep.source_bytes===14445&&ep.source_sha256===p.source_sha256);
  check("actual-import-schema",eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"])&&!Object.hasOwn(inv,"direct_imports"));
  const source=F["original_compile_evidence/compiler_stage_source_snapshot.lean"];
  const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.split("--")[0].slice(7).trim().split(/\s+/).filter(x=>x.startsWith("P196.")));
  check("actual-source",eq(imports(source),inv.direct_p196_imports)&&pin("original_compile_evidence/compiler_stage_source_snapshot.lean").sha256===p.source_sha256&&pin("original_compile_evidence/compiler_stage_source_snapshot.lean").bytes===14445);
  const graph=Object.fromEntries(inv.modules.map(r=>[r.module,r.direct_p196_imports])),reached=new Set(),todo=[...inv.direct_p196_imports];
  while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("graph-"+n,Array.isArray(graph[n]));reached.add(n);todo.push(...graph[n]);}
  check("complete-graph",reached.size===30&&Object.keys(graph).every(x=>reached.has(x)));
  for(const r of inv.modules)for(const k of ["source","object"])check("accepted-pair-"+r.module+"-"+k,old[root+"/"+r[k]]===r[k+"_sha256"]&&strict.files[r[k]].sha256===r[k+"_sha256"]&&strict.files[r[k]].bytes===r[k+"_bytes"]);
  check("actual-report",report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.source_commit===custody.source_commit&&report.run_id===custody.run_id&&report.run_attempt===1&&report.object_sha256===p.object_sha256&&report.object_bytes===p.object_bytes&&report.compile_receipt_sha256===p.compile_receipt_sha256&&report.original_protected_paths===71&&report.actual_compile_protection_entries===72&&report.old_inputs_unchanged===true&&report.official_replays===0&&report.fresh_imported_axiom_audits===0&&report.old_import_compiles===0&&report.old_proof_replays===0);
  const bindings={
    "original_compile_evidence/compiler_stage_receipt.json":"compile_receipt_sha256","original_compile_evidence/compiled_only_report.json":"compiled_report_sha256",
    [O+"compile_source/harness/compile_new_module.py"]:"harness_sha256",[O+"compile_source/harness/execution_inputs.json"]:"execution_inputs_sha256",
    [O+"compile_source/harness/import_inventory.json"]:"inventory_sha256",[O+"compile_source/harness/endpoint_plan.json"]:"endpoint_plan_sha256",
    "workflow_draft.yml":"workflow_sha256","requirements.json":"requirements_sha256","restore_inputs.py":"restorer_sha256","checkout_payload_index.json":"checkout_payload_index_sha256",
    "freeze_actual_plan.py":"freezer_sha256","source_scope.py.inc":"source_scope_sha256","run_first_replay.py.template":"template_sha256","replay_owned_module.py":"helper_sha256",
    "plan_seed.json":"plan_seed_sha256","frozen_inputs.json":"frozen_input_inventory_sha256","actual_compile_acceptance.json":"actual_compile_binding_sha256",
    "expected/plan.json":"official_plan_sha256","expected/run_first_replay.py":"wrapper_sha256","print_retained_diagnostics.py":"diagnostic_printer_sha256",
    "history/parent_source_inventory.json":"parent_source_inventory_sha256"};
  for(const [path,key]of Object.entries(bindings))check("named-file-"+key,p[key]===pin(path).sha256);
  const header=(file,name)=>{const m=F[file].match(new RegExp("^"+name+" = '([^']+)'","m"));check("header-exists-"+name,!!m);return m[1];};
  check("coordinator-plan-pin",header("run_first_official.py","PLAN_SHA")===pin("plan.json").sha256);
  for(const [name,path]of Object.entries({REQUIREMENTS_SHA:"requirements.json",CHECKOUT_INDEX_SHA:"checkout_payload_index.json",ORIGINAL_REQUIREMENTS_SHA:O+"requirements.json"}))check("restorer-pin-"+name,header("restore_inputs.py",name)===pin(path).sha256);
  check("restorer-checkout-tree",header("restore_inputs.py","CHECKOUT_TREE")===index.git_tree);
  const freezerPins={SOURCE:"original_compile_evidence/compiler_stage_source_snapshot.lean",RECEIPT:"original_compile_evidence/compiler_stage_receipt.json",COMPILED_REPORT:"original_compile_evidence/compiled_only_report.json",INPUTS:O+"compile_source/harness/execution_inputs.json",IMPORTS:O+"compile_source/harness/import_inventory.json",ENDPOINTS:O+"compile_source/harness/endpoint_plan.json",HARNESS:O+"compile_source/harness/compile_new_module.py",HELPER:"replay_owned_module.py",TEMPLATE:"run_first_replay.py.template",SCOPE:"source_scope.py.inc",INPUT_INVENTORY:"frozen_inputs.json",PLAN_SEED:"plan_seed.json",ACCEPTANCE_BINDING:"actual_compile_acceptance.json",ORIGINAL_READY:"original_compile_evidence/native_runtime_ready.json"};
  for(const [name,path]of Object.entries(freezerPins))check("freezer-pin-"+name,header("freeze_actual_plan.py",name)===pin(path).sha256);
  check("freezer-object-pin",header("freeze_actual_plan.py","OBJECT")===p.object_sha256);
  check("template-pins",header("run_first_replay.py.template","SOURCE_PLAN_SHA")===p.endpoint_plan_sha256&&header("run_first_replay.py.template","INVENTORY_SHA")===p.inventory_sha256&&header("run_first_replay.py.template","COMPILE_HARNESS_SHA")===p.harness_sha256);
  const fm=Object.fromEntries(frozen.files.map(r=>[r.path,{sha256:r.sha256,bytes:r.bytes}]));
  check("350-explicit-frozen-files",frozen.files.length===350&&Object.keys(fm).length===350);
  for(const path of ["frozen_inputs.json","freeze_actual_plan.py"])fm[d+"/official_gate/"+path]=pin(path);
  check("exact352-plan",eq(strict.files,fm)&&Object.keys(strict.files).length===352&&Object.keys(seed.files).length===0&&eq({...seed,files:strict.files},strict));
  check("exact-wrapper-render",F["run_first_replay.py.template"].split("__ACTUAL_PLAN_SHA__").length===2&&F["expected/run_first_replay.py"]===F["run_first_replay.py.template"].replace("__ACTUAL_PLAN_SHA__",pin("expected/plan.json").sha256));
  const scope=F["source_scope.py.inc"],wrapper=F["run_first_replay.py.template"];
  check("exact-scope-embedded",wrapper.split(scope).length===2);
  check("helper-module",wrapper.includes("helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'")&&"P196.FoldedDFAMonitor.NativeEncodingCompleteness."+group===mod);
  const suffix=wrapper.match(/helper\.TARGETS = \{args\.name: \('([^']+)'/)[1];
  check("exact-four-audit-names",eq(row.endpoints.map(e=>"Agent104.DFASafety."+suffix+"."+e),qualified)&&eq(row.endpoints.map(e=>ns+"."+e),ep.endpoints));
  check("exact-closure-no-foreign-overlay",wrapper.includes("need(allowed == expected_closure,")&&!wrapper.includes("accepted_imports_restoration.json")&&!wrapper.includes("PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS"));
  const full=Object.fromEntries(Object.entries(strict.files).map(([k,v])=>[k,v.sha256]));
  for(const r of inv.modules){full[root+"/"+r.source]=r.source_sha256;full[root+"/"+r.object]=r.object_sha256;}
  check("exact412-full-protections",Object.keys(full).length===412&&p.actual_official_expected_protection_entries===412&&p.official_plan_files===352);
  const dest=Object.fromEntries(req.destinations.map(r=>[r.path,r]));
  check("352-paths-228-payloads",req.required_paths===352&&req.destinations.length===352&&Object.keys(dest).length===352&&req.distinct_payloads===228&&Object.keys(req.contents).length===228);
  for(const r of oldreq.destinations)check("original-destination-"+r.path,eq(dest[r.path],r));
  for(const [sha,r]of Object.entries(oldreq.contents))check("original-content-"+sha,eq(req.contents[sha],r));
  for(const r of req.destinations){check("frozen-destination-"+r.path,eq(strict.files[r.path.slice(root.length+1)],{sha256:r.sha256,bytes:r.bytes}));check("content-binding-"+r.path,r.content_key===r.sha256&&req.contents[r.content_key].sha256===r.sha256&&req.contents[r.content_key].bytes===r.bytes);}
  check("original-runtime-artifacts",eq(req.artifacts,oldreq.artifacts)&&eq(req.runtime,oldreq.runtime)&&eq(req.artifacts.map(r=>r.artifact_id),[17786433755,17789011542]));
  check("runtime-disjoint",req.new_runtime_destination===root+"/"+d+"/hosted_official_runtime"&&req.destinations.every(r=>!r.path.startsWith(req.new_runtime_destination+"/")));
  const ready=root+"/"+d+"/hosted_runtime/NATIVE_RUNTIME_READY.json";
  check("original-ready",dest[ready].sha256===pin("original_compile_evidence/native_runtime_ready.json").sha256&&dest[ready].bytes===3963);
  const payload={};for(const r of Object.values(req.contents)){if(r.kind==="git_blob")payload[r.sha256]={sha256:r.sha256,git_blob:r.blob,bytes:r.bytes};else check("supported-original-content-"+r.sha256,["artifact_member","runtime_manifest_field"].includes(r.kind));}
  check("exact198-checkout",eq(Object.fromEntries(index.entries.map(r=>[r.sha256,r])),payload)&&index.entry_count===198&&index.entries.length===198&&index.total_payload_bytes===8909180&&index.maximum_payload_bytes===3154488);
  for(const r of oldIndex.entries)check("old-checkout-"+r.sha256,eq(payload[r.sha256],r));
  check("checkout-origin",index.origin_requirements.sha256===pin(O+"requirements.json").sha256&&index.git_tree===p.checkout_payload_tree&&p.checkout_payload_count===198);
  const pi=J("history/parent_source_inventory.json"),om=J(O+"source_manifest.json");
  check("all268-prepared-source",pi.files.length===268&&pi.commit===p.compile_preparation_commit&&pi.prefix===p.parent_source_prefix);
  for(const r of pi.files){const a=A[O+r.path];check("prepared-source-"+r.path,a&&a.git_blob===r.git_blob&&a.sha256===r.sha256&&a.bytes===r.bytes);}
  for(const r of om.files){const a=A[O+r.path];check("original-source-manifest-"+r.path,a&&a.git_blob===r.git_blob&&a.sha256===r.sha256&&a.bytes===r.bytes);}
  const recipes=[["history/stage1_scope_source_parent.py.inc","source_scope.py.inc"],["history/stage1_wrapper_source_parent.py.template","run_first_replay.py.template"],["history/accepted_stage1_freezer.py","freeze_actual_plan.py"],["history/accepted_checkout_restorer.py","restore_inputs.py"],["history/stage1_printer_source_parent.py","print_retained_diagnostics.py"],["history/stage1_workflow_source_parent.yml","workflow_draft.yml"],["history/accepted_stage1_coordinator.py","run_first_official.py"]];
  let operations=0,replacements=0;
  for(const [before,after]of recipes){
    const r=J("derivations/"+after+".json");let v=F[before];check("derivation-parent-"+after,H(v).sha256===r.parent_sha256);
    for(const o of r.operations){check("derivation-count-"+after,v.split(o.from).length-1===o.count);check("derivation-input-"+after,H(v).sha256===o.input_sha256);v=v.split(o.from).join(o.to);check("derivation-output-"+after,H(v).sha256===o.output_sha256);}
    check("complete-forward-"+after,v===F[after]&&H(v).sha256===r.output_sha256&&H(v).bytes===r.output_bytes);
    for(const o of r.operations.slice().reverse()){for(const at of o.positions_in_output.slice().reverse()){check("inverse-literal-"+after,v.slice(at,at+o.to.length)===o.to);v=v.slice(0,at)+o.from+v.slice(at+o.to.length);}check("inverse-step-"+after,H(v).sha256===o.input_sha256);}
    check("complete-inverse-"+after,v===F[before]&&r.forward_exact&&r.inverse_exact);
    check("derivation-aggregate-"+after,r.operation_count===r.operations.length&&r.replacement_count===r.operations.reduce((n,o)=>n+o.count,0));operations+=r.operation_count;replacements+=r.replacement_count;
  }
  const block=(s,n)=>{const m=s.match(new RegExp("^(?:    )?def "+n+"\\(","m"));if(!m)return null;const tail=s.slice(m.index),indent=m[0].startsWith("    ")?"    ":"",next=new RegExp("\\n"+indent+"(?:def |class |if __name__)").exec(tail.slice(1));return next?tail.slice(0,next.index+1):tail;};
  const spans=[
    ["history/accepted_stage1_freezer.py","freeze_actual_plan.py",["need","sha","load","dumped","write","imports"]],
    ["history/accepted_stage1_coordinator.py","run_first_official.py",["need","digest","checked","dump","load_json","safe_relative","api","safe_metadata_http_failure","imported","copy_exact","sanitized_environment","child"]],
    ["history/accepted_checkout_restorer.py","restore_inputs.py",["need","digest","checked","dump","safe_member","unique_member","blob","artifact","payload","download_artifacts"]],
    ["history/stage1_wrapper_source_parent.py.template","run_first_replay.py.template",["need","sha","write","_audit"]]];
  for(const [before,after,names]of spans)for(const n of names){const a=block(F[before],n),b=block(F[after],n);if(a===null&&b===null)continue;check("unchanged-"+after+"-"+n,a!==null&&a===b);unchanged.push({file:after,name:n,...H(b)});}
  const objects=[
    ["source_scope.py.inc",{plan:strict,row,endpoint:ep,inventory:inv,inputs:inp,compiled:receipt}],
    ["freeze_actual_plan.py",{inventory:frozen,binding:bind,accepted:bind.independent_acceptance,descriptor:bind.independent_acceptance.descriptor,inputs:inp,compiled:receipt,imports_inventory:inv,report,seed,endpoint:ep,plan:strict}],
    ["run_first_official.py",{inputs:inp,inventory:inv,plan:{...p,_package:p.package},parent_inventory:pi,frozen:strict,requirements:req,original:report}],
    ["restore_inputs.py",{index,requirements:req,expected:req.runtime}]];
  for(const [file,roots]of objects)for(const m of F[file].matchAll(/\b([A-Za-z_]\w*)((?:\['[A-Za-z_]\w*'\])+(?:\[\d+\])?)/g)){
    if(!Object.hasOwn(roots,m[1]))continue;const path=[...m[2].matchAll(/\['([^']+)'\]|\[(\d+)\]/g)].map(x=>x[1]??Number(x[2]));let v=roots[m[1]];
    for(const k of path){check("actual-selector-"+file+"-"+m[1]+m[2],v!==null&&typeof v==="object"&&Object.hasOwn(v,k));v=v[k];}selectors.push({source_file:file,variable:m[1],path});
  }
  check("workflow-owned",F["workflow_draft.yml"].includes("branches: ["+p.branch+"]")&&F["workflow_draft.yml"].includes("permissions:\n  contents: read\n  actions: read")&&!F["workflow_draft.yml"].includes("workflow_dispatch"));
  check("future-results-null",p.actual_freezer_receipt===null&&p.actual_official_run===null&&p.actual_official_job===null&&p.actual_official_artifact===null&&p.actual_official_receipt===null);
  check("held-scope",p.source_recompiles===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.solver_calls===0&&p.native_queries===0&&p.invariant_existence_asserted===false&&p.full_native_cnf_equivalence_claimed===false);
  return {schema:"p196-native-constructor-first-official-source-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",check_count:checks.length,checks,actual_json_selectors:selectors,exact_derivation_operations:operations,exact_derivation_substitutions:replacements,unchanged_blocks:unchanged,original_inputs:71,compile_protections:72,accepted_dependencies:30,target_closure:31,restoration_paths:352,distinct_payloads:228,full_protected_keys:412,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_log_calls:0,original_archive_calls:0,decoder_calls:0};
}
