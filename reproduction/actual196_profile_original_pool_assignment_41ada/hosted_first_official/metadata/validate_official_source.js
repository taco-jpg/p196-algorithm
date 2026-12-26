function validateOriginalPoolOfficialSource(F,A,H) {
  const checks=[],selectors=[],unchanged=[];
  const check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}"):JSON.stringify(x);
  const eq=(a,b)=>canonical(a)===canonical(b),J=p=>JSON.parse(F[p]),pin=p=>{const x=H(F[p]);return {sha256:x.sha256,bytes:x.bytes};};
  const O="original_hosted_compile_source/",d="profile_original_pool_assignment/first_compile",root="/workspace/scratch/41adaf5a294f";
  const p=J("plan.json"),seed=J("plan_seed.json"),strict=J("expected/plan.json"),frozen=J("frozen_inputs.json"),req=J("requirements.json"),index=J("checkout_payload_index.json"),bind=J("actual_compile_acceptance.json");
  const inp=J(O+"compile_source/harness/execution_inputs.json"),inv=J(O+"compile_source/harness/import_inventory.json"),ep=J(O+"compile_source/harness/endpoint_plan.json");
  const receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),peer=J("original_compile_evidence/independent_strict_review.json"),custody=J("original_compile_evidence/recovered_custody.json");
  const oldreq=J(O+"requirements.json"),oldIndex=J(O+"checkout_payload_index.json");
  const mod="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalPoolAssignment",group="ProfileOriginalPoolAssignment",ns="Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment",row=seed.modules[0];
  const qualified=["original_assignment_interprets_pool","direct_rows_original_cnf_and_checked_cuts"].map(x=>ns+"."+x);
  check("exact-1-3-89-90-scope",p.module===mod&&p.module_count===1&&p.endpoint_count===2&&p.accepted_dependencies===89&&p.target_closure===90);
  check("genuine-original-compile",receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.module===mod&&receipt.source_sha256===p.source_sha256&&receipt.object_sha256===p.object_sha256&&receipt.object_bytes===190568);
  check("original-tools-limits",receipt.harness_sha256===p.harness_sha256&&receipt.compiler_sha256===p.runtime.compiler_sha256&&receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.official_replay===false&&receipt.old_import_build===false);
  check("closed-original-intake",custody.intake.originalLogRetries===0&&custody.intake.recoveryLogRequests===1&&custody.decoder.invocations===1&&custody.intake.closed===true&&custody.intake.actualOriginalArchiveDownloads===1&&report.new_target_compilations===1&&peer.original_compile.current_source_compiler_invocations===1);
  check("genuine-binding",bind.source_commit==="86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6"&&bind.run_id===51920499791&&bind.job_id===160526351542&&bind.attempt===1&&bind.custody_commit===p.compiled_result_commit&&bind.original_log_attempt_closed===true&&bind.original_log_outcome==="UNKNOWN_NO_BYTES_RETURNED"&&bind.original_decoder_invocations===0&&bind.original_artifact_acquisitions===1&&bind.recovery_run===custody.intake.run&&bind.recovery_job===custody.intake.job&&bind.recovery_source===custody.intake.source);
  check("independent-peer",pin("original_compile_evidence/independent_strict_review.json").sha256===p.independent_actual_strict_review_sha256&&peer.status==="PASS_PROFILE_ORIGINAL_POOL_ASSIGNMENT_ORIGINAL_STRICT_COMPILE"&&peer.compile_status==="ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING");
  for(const a of bind.independent_acceptance.assertions){let v=peer;for(const k of a.path){check("peer-path-"+a.path.join("."),v!==null&&typeof v==="object"&&Object.hasOwn(v,k));v=v[k];}check("peer-value-"+a.path.join("."),eq(v,a.equals));selectors.push({file:"original_compile_evidence/independent_strict_review.json",path:a.path,expected:a.equals});}
  const old=Object.fromEntries(inp.protected_files.map(x=>[x.path,x.sha256]));
  check("2853-original-inputs",Object.keys(old).length===inp.protected_files.length&&inp.protected_files.length===2853);
  old[root+"/"+row.source]=p.source_sha256;
  check("2854-protected-before-after",Object.keys(old).length===2854&&eq(receipt.protected_inputs_before,old)&&eq(receipt.protected_inputs_after,old)&&receipt.protected_inputs_unchanged===true);
  for(const r of inp.protected_files){const rel=r.path.slice(root.length+1);check("original-input-"+rel,r.path.startsWith(root+"/")&&strict.files[rel]?.sha256===r.sha256&&strict.files[rel]?.bytes===r.bytes);}
  const pairs=Object.fromEntries(inv.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  const closure={...pairs,[mod]:{source:p.source_sha256,object:p.object_sha256}};
  check("89-imports-90-closure",inv.modules.length===89&&Object.keys(pairs).length===89&&inv.accepted_dependency_modules===89&&inv.prospective_total_module_closure===90&&eq(seed.accepted_module_pins,pairs)&&eq(seed.closures,{[group]:closure})&&eq(report.complete_closure,closure));
  check("actual-endpoint-schema",ep.module_count===1&&ep.endpoint_count===2&&eq(ep.qualified_endpoints,qualified)&&ep.module===mod&&ep.source_bytes===7758&&ep.source_sha256===p.source_sha256);
  check("actual-import-schema",eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge","P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"])&&eq(inv.direct_imports,inv.direct_p196_imports));
  const source=F["original_compile_evidence/compiler_stage_source_snapshot.lean"];
  const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.split("--")[0].slice(7).trim().split(/\s+/).filter(x=>x.startsWith("P196.")));
  check("actual-source",eq(imports(source),inv.direct_p196_imports)&&pin("original_compile_evidence/compiler_stage_source_snapshot.lean").sha256===p.source_sha256&&pin("original_compile_evidence/compiler_stage_source_snapshot.lean").bytes===7758);
  const graph=Object.fromEntries(inv.modules.map(r=>[r.module,r.direct_p196_imports])),reached=new Set(),todo=[...inv.direct_p196_imports];
  while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("graph-"+n,Array.isArray(graph[n]));reached.add(n);todo.push(...graph[n]);}
  check("complete-graph",reached.size===89&&Object.keys(graph).every(x=>reached.has(x)));
  for(const r of inv.modules)for(const k of ["source","object"])check("accepted-pair-"+r.module+"-"+k,old[root+"/"+r[k]]===r[k+"_sha256"]&&strict.files[r[k]].sha256===r[k+"_sha256"]&&strict.files[r[k]].bytes===r[k+"_bytes"]);
  check("actual-report",report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.source_commit===bind.source_commit&&report.run_id===bind.run_id&&report.run_attempt===1&&report.object_sha256===p.object_sha256&&report.object_bytes===p.object_bytes&&report.compile_receipt_sha256===p.compile_receipt_sha256&&report.original_protected_paths===2853&&report.actual_compile_protection_entries===2854&&report.old_inputs_unchanged===true&&report.official_replays===0&&report.fresh_imported_axiom_audits===0&&report.old_import_compiles===0&&report.old_proof_replays===0);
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
  const freezerPins={SOURCE:"original_compile_evidence/compiler_stage_source_snapshot.lean",RECEIPT:"original_compile_evidence/compiler_stage_receipt.json",COMPILED_REPORT:"original_compile_evidence/compiled_only_report.json",INPUTS:O+"compile_source/harness/execution_inputs.json",IMPORTS:O+"compile_source/harness/import_inventory.json",ENDPOINTS:O+"compile_source/harness/endpoint_plan.json",HARNESS:O+"compile_source/harness/compile_new_module.py",HELPER:"replay_owned_module.py",TEMPLATE:"run_first_replay.py.template",SCOPE:"source_scope.py.inc",INPUT_INVENTORY:"frozen_inputs.json",PLAN_SEED:"plan_seed.json",ACCEPTANCE_BINDING:"actual_compile_acceptance.json"};
  for(const [name,path]of Object.entries(freezerPins))check("freezer-pin-"+name,header("freeze_actual_plan.py",name)===pin(path).sha256);
  check("freezer-object-pin",header("freeze_actual_plan.py","OBJECT")===p.object_sha256);
  check("template-pins",header("run_first_replay.py.template","SOURCE_PLAN_SHA")===p.endpoint_plan_sha256&&header("run_first_replay.py.template","INVENTORY_SHA")===p.inventory_sha256&&header("run_first_replay.py.template","COMPILE_HARNESS_SHA")===p.harness_sha256);
  const fm=Object.fromEntries(frozen.files.map(r=>[r.path,{sha256:r.sha256,bytes:r.bytes}]));
  check("3291-explicit-frozen-files",frozen.files.length===3291&&Object.keys(fm).length===3291);
  for(const path of ["frozen_inputs.json","freeze_actual_plan.py"])fm[d+"/official_gate/"+path]=pin(path);
  check("exact386-plan",eq(strict.files,fm)&&Object.keys(strict.files).length===3293&&Object.keys(seed.files).length===0&&eq({...seed,files:strict.files},strict));
  check("exact-wrapper-render",F["run_first_replay.py.template"].split("__ACTUAL_PLAN_SHA__").length===2&&F["expected/run_first_replay.py"]===F["run_first_replay.py.template"].replace("__ACTUAL_PLAN_SHA__",pin("expected/plan.json").sha256));
  const scope=F["source_scope.py.inc"],wrapper=F["run_first_replay.py.template"];
  check("exact-scope-embedded",wrapper.split(scope).length===2);
  check("helper-module",wrapper.includes("helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'")&&"P196.FoldedDFAMonitor.AnchoredReachableOrder."+group===mod);
  const suffix=wrapper.match(/helper\.TARGETS = \{args\.name: \('([^']+)'/)[1];
  check("exact-two-audit-names",eq(row.endpoints.map(e=>"Agent104.DFASafety."+suffix+"."+e),qualified)&&eq(row.endpoints.map(e=>ns+"."+e),ep.qualified_endpoints));
  check("exact-closure-no-foreign-overlay",wrapper.includes("need(allowed == expected_closure,")&&!wrapper.includes("accepted_imports_restoration.json")&&!wrapper.includes("PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS"));
  const full=Object.fromEntries(Object.entries(strict.files).map(([k,v])=>[k,v.sha256]));
  for(const r of inv.modules){full[root+"/"+r.source]=r.source_sha256;full[root+"/"+r.object]=r.object_sha256;}
  check("exact412-full-protections",Object.keys(full).length===3471&&p.actual_official_expected_protection_entries===3471&&p.official_plan_files===3293);
  const dest=Object.fromEntries(req.destinations.map(r=>[r.path,r]));
  check("3293-paths-1845-payloads",req.required_paths===3293&&req.destinations.length===3293&&Object.keys(dest).length===3293&&req.distinct_payloads===1845&&Object.keys(req.contents).length===1845);
  for(const r of oldreq.destinations)check("original-destination-"+r.path,eq(dest[r.path],r));
  for(const [sha,r]of Object.entries(oldreq.contents))check("original-content-"+sha,eq(req.contents[sha],r));
  for(const r of req.destinations){check("frozen-destination-"+r.path,eq(strict.files[r.path.slice(root.length+1)],{sha256:r.sha256,bytes:r.bytes}));check("content-binding-"+r.path,r.content_key===r.sha256&&req.contents[r.content_key].sha256===r.sha256&&req.contents[r.content_key].bytes===r.bytes);}
  check("original-runtime-artifacts",eq(req.artifacts,oldreq.artifacts)&&eq(req.runtime,oldreq.runtime)&&eq(req.artifacts.map(r=>r.artifact_id),[17786433755,17789011542,17794383142]));
  check("runtime-disjoint",req.new_runtime_destination===root+"/"+d+"/hosted_official_runtime"&&req.destinations.every(r=>!r.path.startsWith(req.new_runtime_destination+"/")));
  const ready=root+"/"+d+"/hosted_runtime/NATIVE_RUNTIME_READY.json";
  check("unrecovered-target-ready-not-fabricated",!Object.hasOwn(dest,ready)&&!Object.hasOwn(old,ready)&&p.original_runtime_ready===null&&p.original_target_ready_recovered===false&&bind.original_target_ready_in_compile_map===false);
  const inherited=inp.protected_files.filter(x=>x.path.endsWith("/NATIVE_RUNTIME_READY.json"));
  check("seven-inherited-ready-records",inherited.length===7&&eq(inherited,p.inherited_runtime_ready_records)&&eq(inherited,bind.preserved_inherited_runtime_ready));
  for(const r of inherited)check("inherited-ready-"+r.path,eq(strict.files[r.path.slice(root.length+1)],{sha256:r.sha256,bytes:r.bytes}));
  const payload={};for(const r of Object.values(req.contents)){if(r.kind==="git_blob")payload[r.sha256]={sha256:r.sha256,git_blob:r.blob,bytes:r.bytes};else if(["gzip_decode","zip_member","base64_zip_member"].includes(r.kind)){const x=r.carrier;check("nested-carrier-"+r.sha256,x.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(x.blob));payload[x.sha256]={sha256:x.sha256,git_blob:x.blob,bytes:x.bytes};}else check("supported-original-content-"+r.sha256,["artifact_member","runtime_manifest_field"].includes(r.kind));}
  check("exact269-checkout",eq(Object.fromEntries(index.entries.map(r=>[r.sha256,r])),payload)&&index.entry_count===1732&&index.entries.length===1732&&index.total_payload_bytes===155542089&&index.maximum_payload_bytes===5361593);
  for(const r of oldIndex.entries)check("old-checkout-"+r.sha256,eq(payload[r.sha256],r));
  check("checkout-origin",index.origin_requirements.sha256===pin(O+"requirements.json").sha256&&index.git_tree===p.checkout_payload_tree&&p.checkout_payload_count===1732);
  const pi=J("history/parent_source_inventory.json"),om=J(O+"source_manifest.json");
  check("all314-prepared-source",pi.files.length===1900&&pi.commit===p.compile_preparation_commit&&pi.prefix===p.parent_source_prefix);
  for(const r of pi.files){const a=A[O+r.path];check("prepared-source-"+r.path,a&&a.git_blob===r.git_blob&&a.sha256===r.sha256&&a.bytes===r.bytes);}
  for(const r of om.files){const a=A[O+r.path];check("original-source-manifest-"+r.path,a&&a.git_blob===r.git_blob&&a.sha256===r.sha256&&a.bytes===r.bytes);}
  const recipes=[["history/accepted_native_official/source_scope.py.inc","source_scope.py.inc"],["history/accepted_native_official/run_first_replay.py.template","run_first_replay.py.template"],["history/accepted_native_official/print_retained_diagnostics.py","print_retained_diagnostics.py"],["history/accepted_native_official/workflow_draft.yml","workflow_draft.yml"],["history/accepted_native_official/metadata/build_frozen_inputs.js","metadata/build_frozen_inputs.js"],["history/accepted_native_official/metadata/build_restoration.js","metadata/build_restoration.js"],["history/accepted_native_official/freeze_actual_plan.py","freeze_actual_plan.py"],["history/accepted_native_official/restore_inputs.py","restore_inputs.py"],["history/accepted_native_official/run_first_official.py","run_first_official.py"]];
  let operations=0,replacements=0;
  for(const [before,after] of recipes){
    const r=J("derivations/"+after+".json");let text=F[before];
    check("derivation-parent-"+after,H(text).sha256===r.parent.sha256&&H(text).bytes===r.parent.bytes);
    for(const op of r.operations){check("forward-occurrences-"+after,text.split(op.before).length-1===op.occurrences);text=text.split(op.before).join(op.after);}
    check("forward-exact-"+after,text===F[after]&&H(text).sha256===r.output.sha256&&H(text).bytes===r.output.bytes);
    for(const op of r.operations.slice().reverse()){check("inverse-occurrences-"+after,text.split(op.after).length-1===op.occurrences);text=text.split(op.after).join(op.before);}
    check("inverse-exact-"+after,text===F[before]&&r.forward_exact===true&&r.inverse_exact===true);
    check("derivation-aggregate-"+after,r.operation_count===r.operations.length&&r.substitutions===r.operations.reduce((n,x)=>n+x.occurrences,0));
    operations+=r.operation_count;replacements+=r.substitutions;
  }
  const blocks=s=>{const ls=s.split("\n"),out={};for(let i=0;i<ls.length;i++){const m=/^( *)(?:def|class) ([A-Za-z_]\w*)[(:]/.exec(ls[i]);if(!m)continue;let j=i+1;for(;j<ls.length;j++){if(!ls[j].trim())continue;const indentation=(ls[j].match(/^ */)||[""])[0].length;if(indentation<=m[1].length)break;}out[m[1].length+":"+m[2]]=ls.slice(i,j).join("\n").trimEnd()+"\n";}return out;};
  for(const [before,after]of recipes.filter(x=>!x[1].startsWith("metadata/")&&!x[1].endsWith(".yml"))){const a=blocks(F[before]),b=blocks(F[after]);for(const[name,body]of Object.entries(a))if(b[name]===body){check("unchanged-block-"+after+"-"+name,true);unchanged.push({file:after,name,...H(body)});}}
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
  const rootReview=J("original_compile_evidence/root_strict_adoption.json");
  check("root-strict-adoption",pin("original_compile_evidence/root_strict_adoption.json").sha256===p.root_actual_strict_adoption_sha256&&rootReview.status==="ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING"&&rootReview.all_checks_pass===true&&rootReview.source_sha256===p.source_sha256&&rootReview.object_sha256===p.object_sha256&&rootReview.compile_receipt_sha256===p.compile_receipt_sha256&&rootReview.accepted_dependencies===89&&rootReview.complete_target_closure===90&&rootReview.actual_compile_protection_entries===2854&&rootReview.recovery.closed===true&&rootReview.official_replays===0&&rootReview.fresh_imported_axiom_audits===0&&rootReview.full_kernel_acceptance===false);
  const decoderPeer=J("matching_decoder/independent_review.json");
  check("genuine-current-decoder-approval",p.diagnostic_decoder_source_commit===decoderPeer.reviewed_commit&&p.diagnostic_decoder_peer_commit==="91bc8fa10c2dc2f2c1d1ba8507aec4ff8f3bab27"&&p.diagnostic_decoder_source_sha256===pin("matching_decoder/decode_owned_stdout.js").sha256&&p.diagnostic_decoder_peer_sha256===pin("matching_decoder/independent_review.json").sha256&&p.diagnostic_decoder_source_pending===false);
  check("current-decoder-verdict",decoderPeer.status==="PASS_PROFILE_ORIGINAL_POOL_ASSIGNMENT_FIRST_OFFICIAL_DECODER_SOURCE_REVIEW"&&decoderPeer.all_checks_pass===true&&decoderPeer.producer_sha256===p.diagnostic_printer_sha256&&decoderPeer.decoder_sha256===p.diagnostic_decoder_source_sha256&&decoderPeer.contract_sha256===pin("matching_decoder/decoder_contract.json").sha256&&decoderPeer.fixed_roles===25&&decoderPeer.actual_future_fields_null===true&&decoderPeer.decoder_invocations===0&&decoderPeer.original_reads===0&&decoderPeer.proof_calls===0);
  check("exact-freezer-input-count",F["freeze_actual_plan.py"].includes("INPUT_COUNT = 3291"));
  check("restorer-count-and-status",F["restore_inputs.py"].includes("int('3293')")&&F["restore_inputs.py"].includes("int('1845')")&&req.status==="BOUND_EXACT_ORIGINAL_COMPILED_OBJECT_FIRST_OFFICIAL_PENDING"&&F["restore_inputs.py"].includes("'"+req.status+"'"));
  check("coordinator-count-and-status",F["run_first_official.py"].includes("review['protected_paths'] == 3293")&&F["run_first_official.py"].includes("len(parent_inventory['files']) == 1900")&&F["run_first_official.py"].includes("EXACT_3293_SOURCE_BOUND_INPUTS_RESTORED"));
  const exportContract=J("stdout_export_contract.json");check("export-limits",exportContract.fixed_roles.length===25&&exportContract.maximum_file_bytes===4194304&&exportContract.maximum_total_bytes===16777216&&exportContract.chunk_bytes===3072&&exportContract.maximum_input_utf8_bytes===67108864&&exportContract.decoder_must_check_utf8_cap_before_split_or_json===true);
  check("original-peer-global-ordinal",bind.independent_acceptance.assertions.some(a=>a.path.join(".")==="original_compile.current_source_compiler_invocations"&&a.equals===1));
  return {schema:"p196-profile-original-pool-assignment-first-official-source-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",check_count:checks.length,checks,actual_json_selectors:selectors,exact_derivation_operations:operations,exact_derivation_substitutions:replacements,unchanged_blocks:unchanged,original_inputs:2853,compile_protections:2854,accepted_dependencies:89,target_closure:90,restoration_paths:3293,distinct_payloads:1845,full_protected_keys:3471,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_log_calls:0,original_archive_calls:0,decoder_calls:0};
}
