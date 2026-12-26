"use strict";
function validateEdgeRepairMetadata(bundle,H) {
  "use strict";
  const checks=[], selectors=[];
  const F=bundle.files,B=bundle.parent_files,C=bundle.config;
  const check=(label,pass,details)=>{checks.push({label,pass:pass===true,...(pass===true?{}:{details})});};
  const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(label,a,b)=>check(label,canon(a)===canon(b),{actual:a,expected:b});
  const has=(o,k)=>o!==null&&typeof o==="object"&&Object.prototype.hasOwnProperty.call(o,k);
  const J=p=>JSON.parse(F[p]), BJ=p=>JSON.parse(B[p]), id=t=>H.identity(t);
  const pin=(label,path,d)=>{check(label+"/body",typeof F[path]==="string");if(typeof F[path]!=="string")return;
    const x=id(F[path]);for(const k of ["sha256","bytes","git_blob"])if(has(d,k))eq(label+"/"+k,x[k],d[k]);};
  const deep=(label,a,b)=>{if(a&&b&&typeof a==="object"&&typeof b==="object"){eq(label+"/keys",Object.keys(a).sort(),Object.keys(b).sort());for(const k of Object.keys(b))deep(label+"/"+k,a[k],b[k]);}else eq(label,a,b);};
  const P=J("plan.json"), R=J("requirements.json"), I=J("compile_source/harness/execution_inputs.json"),
    V=J("compile_source/harness/import_inventory.json"), A=J("acceptance_contracts.json"),D=J("dependency_binding.json"),
    E=J("compile_source/harness/endpoint_plan.json"),K=J("compile_source/first_compile_contract.json"),
    CI=J("checkout_payload_index.json"),CT=J("checkout_transport_contract.json"),FC=J("original_failure_contract.json"),
    API=J("compile_source/independent_repair_source_API_review.json"), AR=J("accepted_imports.json");
  const oldR=BJ("requirements.json"),oldI=BJ("compile_source/harness/execution_inputs.json"),
    oldV=BJ("compile_source/harness/import_inventory.json"),oldP=BJ("plan.json");
  for(const [field,path] of Object.entries(bundle.named_plan_paths))pin("named-plan/"+field,path,{sha256:P[field]});
  for(const [field,path] of Object.entries({
    source_api_review_sha256:"compile_source/independent_repair_source_API_review.json",
    source_preparation_review_sha256:"compile_source/independent_repair_source_API_review.json",
    workflow_sha256:"workflow.yml.draft",accepted_import_receipt_sha256:"accepted_imports.json",
    artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py",
    runtime_restorer_sha256:"helpers/restore_runtime_portable.py",
    root_source_api_adoption_sha256:"reference/root_source_api_adoption.json",
    accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",
    accepted_native_cnf_summary_sha256:"reference/native_cnf_canonical_summary.json",
    accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
    prefix_full_gate_sha256:"prefix_full_gate.json"
  }))pin("additional-plan/"+field,path,{sha256:P[field]});
  pin("actual-repaired-source","compile_source/EdgeAcceptanceContinuation.lean.txt",C.source);
  pin("actual-root-source-api","compile_source/independent_repair_source_API_review.json",C.source_api_review);
  eq("source-api-required-field-count",Object.keys(A.source_api.required_fields).length,44);
  for(const [k,v] of Object.entries(A.source_api.required_fields))deep("actual-source-api/"+k,API[k],v);
  eq("plan/source-subject",P.compile_preparation_commit,C.source.commit);
  eq("plan/source-scope",[P.source_sha256,P.source_bytes,P.accepted_dependencies,P.required_dependencies,P.pending_full_dependencies,P.target_closure,P.module_count,P.endpoint_count],[C.source.sha256,14846,31,31,0,32,1,4]);
  eq("plan/endpoints",P.endpoints,C.endpoints);
  eq("plan/strict-limits",[P.first_timeout_seconds,P.address_space_limit_bytes,P.lean_threads,P.stack_kib],[60,8589934592,1,262144]);
  eq("plan/changed-boundary",[P.source_repair_index,P.original_protected_paths_retained,P.original_compile_protection_entries,P.global_target_compile_ordinal,P.new_source_compile_ordinal,P.same_source_retry_authorized,P.execution_authorized],[1,75,76,2,1,false,false]);
  for(const key of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])eq("future-null/"+key,P[key],null);
  for(const key of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries","new_original_intake_calls"])eq("zero-current/"+key,P[key],0);
  for(const key of ["invariant_existence_asserted","whole_native_cnf_equivalence_claimed","full_kernel_acceptance"])eq("unclaimed/"+key,P[key],false);
  eq("one-changed-source-compile",P.hosted_target_compile_limit,1);
  for(const [field,path] of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))pin("compile-contract/"+field,path,{sha256:K[field]});
  eq("compile-contract/new-source",[K.source_boundary_commit,K.source_sha256,K.source_bytes,K.source_review_sha256,K.source_review_status],[C.source.commit,C.source.sha256,14846,C.source_api_review.sha256,API.status]);
  eq("compile-contract/boundary",[K.protected_paths,K.prospective_compile_protection_entries,K.original_protected_paths,K.source_repair_index,K.changed_source_compile_limit],[81,82,75,1,1]);
  const simple=rows=>Object.fromEntries(rows.map(r=>[r.path,{path:r.path,sha256:r.sha256,bytes:r.bytes}]));
  const rmap=Object.fromEntries(R.destinations.map(r=>[r.path,r])), cmap=R.contents;
  eq("requirements/schema-status",[R.schema,R.status],["p196-native-edge-acceptance-continuation-requirements-v1","BOUND_EXACT_ACCEPTED_IMPORTS"]);
  eq("requirements/counts",[R.required_paths,R.distinct_payloads,R.destinations.length,new Set(R.destinations.map(x=>x.path)).size,Object.keys(cmap).length],[81,81,81,81,81]);
  eq("requirements/size-sums",[R.required_bytes,R.unique_bytes],[R.destinations.reduce((n,r)=>n+r.bytes,0),Object.values(cmap).reduce((n,r)=>n+r.bytes,0)]);
  for(const row of oldR.destinations)deep("old-destination/"+row.path,rmap[row.path],row);
  for(const [sha,row] of Object.entries(oldR.contents))deep("old-content/"+sha,cmap[sha],row);
  for(const row of oldI.protected_files)deep("old-protection/"+row.path,simple(I.protected_files)[row.path],row);
  deep("current-protected-equals-restoration",simple(I.protected_files),simple(R.destinations));
  eq("current-input-counts",[I.protected_files.length,new Set(I.protected_files.map(r=>r.path)).size,P.protected_paths,P.prospective_compile_protection_entries],[81,81,81,82]);
  pin("input-inventory-pin","compile_source/harness/import_inventory.json",{sha256:I.import_inventory_sha256});
  pin("input-requirements-pin","requirements.json",{sha256:I.requirements_sha256});
  eq("source-input-scope",[I.source_sha256,I.dependency_count,I.complete_closure_count,I.source_api_review_pending,I.new_target_compile_executed],[C.source.sha256,31,32,false,false]);
  const ROOT="/workspace/scratch/41adaf5a294f",RT=ROOT+"/native_edge_acceptance_continuation/first_compile/";
  const pairFiles={};
  for(const row of V.modules){
    const old=oldV.modules.find(x=>x.module===row.module);deep("exact-import/"+row.module,row,old);
    for(const role of ["source","object"]){const p=ROOT+"/"+row[role];check("unique-import/"+p,!has(pairFiles,p));pairFiles[p]={path:p,sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]};deep("import-protection/"+p,simple(I.protected_files)[p],pairFiles[p]);}
  }
  eq("module-count",V.modules.length,31);deep("source-path-aliases",V.source_path_aliases,oldV.source_path_aliases);
  deep("repaired-inventory-rows",J("reference/repaired_source_inventory.json").modules,V.modules);
  deep("repaired-inventory-aliases",J("reference/repaired_source_inventory.json").source_path_aliases,V.source_path_aliases);
  const names=new Set(V.modules.map(r=>r.module)),byName=Object.fromEntries(V.modules.map(r=>[r.module,r]));
  const reached=new Set(),todo=[...V.direct_p196_imports];let loops=0;
  while(todo.length){check("graph-step-bound/"+loops,++loops<=128);if(loops>128)break;const name=todo.pop();if(reached.has(name))continue;check("graph-member/"+name,has(byName,name));if(!has(byName,name))break;reached.add(name);todo.push(...byName[name].direct_p196_imports);}
  eq("graph-exact",[...reached].sort(),[...names].sort());check("target-not-imported",!names.has(C.module));
  eq("inventory-scope",[V.accepted_dependency_modules,V.required_dependency_modules,V.pending_full_dependency_modules,V.prospective_total_module_closure],[31,31,0,32]);
  const pins=Object.fromEntries(V.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  deep("bound-module-pins",D.accepted_module_pins,pins);
  deep("accepted-import-receipt",simple(AR.protected_files),pairFiles);
  eq("accepted-pair-count",AR.protected_files.length,62);
  const evidencePairs=JSON.parse(F["require_actual_dependencies.py"].split("    evidence_paths = ")[1].split("\n    for destination, source")[0]);
  eq("evidence-path-count",evidencePairs.length,17);
  const expected={...pairFiles};
  expected[ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean"]={path:ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",sha256:P.runtime.compiler_sha256,bytes:8880};
  expected[ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"]={path:ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker",sha256:P.runtime.checker_sha256,bytes:154840392};
  for(const [rel,p] of evidencePairs){check("evidence-path/body/"+p,typeof F[p]==="string");const d=id(F[p]);expected[RT+rel]={path:RT+rel,sha256:d.sha256,bytes:d.bytes};}
  deep("exact-all-81-guard-inputs",simple(I.protected_files),expected);
  eq("six-added-evidence",Object.keys(expected).filter(p=>!has(simple(oldI.protected_files),p)).length,6);
  check("fresh-target-not-in-inputs",!has(expected,ROOT+"/anchored_successor_normalization/native/lean/"+C.module.replace(/\./g,"/")+".olean"));
  for(const row of R.destinations){const x=cmap[row.content_key];check("content-exists/"+row.path,!!x);if(x){eq("content-key/"+row.path,[x.sha256,x.bytes],[row.content_key,row.bytes]);eq("content-destination-hash/"+row.path,row.sha256,row.content_key);check("supported-content/"+row.path,["git_blob","artifact_member","runtime_manifest_field"].includes(x.kind));}}
  deep("artifacts-unchanged",R.artifacts,oldR.artifacts);deep("runtime-unchanged",R.runtime,oldR.runtime);deep("runtime-plan",P.runtime,R.runtime);
  eq("only-original-runtime-and-common-artifacts",R.artifacts.map(r=>r.artifact_id),[17786433755,17789011542]);
  const gitRows=Object.fromEntries(Object.values(cmap).filter(r=>r.kind==="git_blob").map(r=>[r.sha256,{sha256:r.sha256,git_blob:r.blob,bytes:r.bytes}]));
  deep("checkout-exact",Object.fromEntries(CI.entries.map(r=>[r.sha256,r])),gitRows);
  eq("checkout-counts",[Object.keys(gitRows).length,CI.entries.length,CI.entry_count,CT.checkout.unique_payloads,P.checkout_payload_count],[51,51,51,51,51]);
  eq("checkout-size",[CI.total_payload_bytes,CI.maximum_payload_bytes],[CI.entries.reduce((n,r)=>n+r.bytes,0),Math.max(...CI.entries.map(r=>r.bytes))]);
  eq("checkout-tree",[CI.git_tree,P.checkout_payload_tree,CT.checkout.git_tree],[bundle.checkout_tree,bundle.checkout_tree,bundle.checkout_tree]);
  pin("checkout-origin","requirements.json",CI.origin_requirements);
  pin("transport-index","checkout_payload_index.json",CT.checkout.index);
  pin("transport-current-requirements","requirements.json",CT.current_requirements);
  eq("checkout-original-retention",CI.entries.filter(r=>BJ("checkout_payload_index.json").entries.some(o=>canon(o)===canon(r))).length,45);
  const checkoutByName=Object.fromEntries(bundle.checkout_tree_entries.map(r=>[r.path,r]));
  for(const row of CI.entries){const t=checkoutByName[row.sha256];check("checkout-tree-member/"+row.sha256,!!t);if(t)eq("checkout-tree-id/"+row.sha256,[t.sha,t.mode,t.type],[row.git_blob,"100644","blob"]);}
  const noImportPrograms=["print_retained_diagnostics.py","workflow.yml.draft","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","accepted_imports.json","prefix_full_gate.json","stdout_export_contract.json"];
  for(const p of noImportPrograms)eq("unchanged-complete/"+p,F[p],B[p]);
  const PAR=J("history/parent_source_inventory.json");
  eq("source-packet-root",[PAR.commit,PAR.prefix,PAR.files.length],[C.source.commit,C.source.prefix,76]);
  const srcRows=Object.fromEntries(bundle.repaired_source_rows.map(r=>[r.path,r]));
  for(const row of PAR.files)deep("source-packet-row/"+row.path,row,srcRows[row.path]);
  eq("source-api-path-distinct",P.source_api_review_file,"compile_source/independent_repair_source_API_review.json");
  eq("original-review-byte-preserved",F["compile_source/independent_source_API_review.json"],B["compile_source/independent_source_API_review.json"]);
  eq("seven-installed-inputs",P.compile_source_files.length,7);
  for(const row of P.compile_source_files)pin("install-material/"+row.path,"compile_source/"+row.path,row);
  check("new-review-runtime-alias",F["install_new_source.py"].includes("(P/'independent_repair_source_API_review.json',D/'source_api_review_repair1.json')"));
  check("unchanged-warning-as-error",F["compile_source/harness/compile_new_module.py"].includes('-DwarningAsError=true'));
  eq("endpoint-source-scope",[E.source_sha256,E.source_bytes,E.dependency_count,E.complete_closure_count],[C.source.sha256,14846,31,32]);
  deep("endpoint-order",E.endpoints,C.endpoints);
  deep("endpoint-dependencies",E.dependencies,V.modules.map(r=>r.module));
  const failure=J(FC.files.failure.path),receipt=J(FC.files.receipt.path),priorI=J(FC.files.execution_inputs.path),priorR=J(FC.files.requirements.path),priorV=J(FC.files.import_inventory.path),priorP=J(FC.files.plan.path);
  for(const [role,row] of Object.entries(FC.files))pin("failure-original/"+role,row.path,row);
  eq("failure-contract-scope",[FC.original_source_commit,FC.original_custody_commit,FC.original_run,FC.original_job,FC.original_attempt],[C.commit_parent,C.failure_custody,51931481518,160561302402,1]);
  eq("failure-actual-scope",[failure.schema,failure.status,failure.compiler_invocations,failure.compiler_returncode,failure.accepted_target_endpoints,failure.official_replays,failure.actual_object,failure.compiled_only_report],["p196-root-edge-original-first-compile-failure-review-v1","FAILED_STRICT_COMPILATION_NO_ACCEPTED_OBJECT",1,1,0,0,null,null]);
  eq("failure-actual-source",[failure.source_commit,failure.operations_source,failure.source_sha256,failure.source_bytes],[C.commit_parent,C.operations_parent,FC.original_source_sha256,14835]);
  eq("closed-original",[failure.original_log_requests,failure.decoder_invocations,failure.original_intake_closed,failure.original_artifact_reads],[1,1,true,0]);
  eq("old-receipt-failure",[receipt.status,receipt.returncode,receipt.old_import_build,receipt.official_replay],["COMPILER_ERROR",1,false,false]);
  check("old-receipt-no-object",!has(receipt,"object_sha256")&&!has(receipt,"object_bytes"));
  eq("old-receipt-command",receipt.command,FC.original_command);
  eq("old-receipt-limits",[receipt.timeout_seconds,receipt.virtual_memory_limit_bytes],[60,8589934592]);
  const oldExpected=Object.fromEntries(priorI.protected_files.map(r=>[r.path,r.sha256]));
  oldExpected[ROOT+"/anchored_successor_normalization/native/lean/"+C.module.replace(/\./g,"/")+".lean"]=FC.original_source_sha256;
  deep("old-before-exact",receipt.protected_inputs_before,oldExpected);deep("old-after-exact",receipt.protected_inputs_after,oldExpected);
  eq("old-protection-count",[priorI.protected_files.length,Object.keys(oldExpected).length,failure.protected_inputs],[75,76,76]);
  eq("old-protection-unchanged",[receipt.protected_inputs_unchanged,failure.all_protected_inputs_unchanged],[true,true]);
  deep("old-frozen-input-copy",priorI,oldI);deep("old-frozen-requirements-copy",priorR,oldR);deep("old-frozen-inventory-copy",priorV,oldV);deep("old-frozen-plan-copy",priorP,oldP);
  eq("different-new-source",FC.changed_source_sha256===FC.original_source_sha256,false);
  eq("new-source-agrees",[FC.changed_source_commit,FC.changed_source_sha256,FC.changed_source_bytes],[C.source.commit,C.source.sha256,14846]);
  const gate=J("prefix_full_gate.json"),docs={};
  const select=(o,path)=>{for(const k of path){if(!has(o,k))return {found:false};o=o[k];}return{found:true,value:o};};
  for(const [role,d] of Object.entries(gate.actual)){pin("prefix-full/"+role,d.path,d);docs[role]=J(d.path);eq("prefix-schema/"+role,docs[role].schema,gate.actual_schemas[role]);const x=select(docs[role],gate.actual_statuses[role].selector);eq("prefix-status/"+role,x,{found:true,value:gate.actual_statuses[role].value});}
  const er={module:gate.known_strict.module,source_sha256:gate.known_strict.source_sha256,object_sha256:gate.known_strict.object_sha256,object_bytes:gate.known_strict.object_bytes,compile_receipt_sha256:gate.known_strict.compile_receipt_sha256,primary_sha256:gate.actual.primary.sha256,official_receipt_sha256:gate.actual.official_receipt.sha256,invocation_receipt_sha256:gate.actual.invocation_receipt.sha256,official_report_sha256:gate.actual.official_report.sha256,full_kernel_acceptance:true,official_replay_count:1,endpoints:gate.required_full_scope.endpoints};
  for(const [k,path] of Object.entries(gate.actual_root_fields))eq("prefix-root-selector/"+k,select(docs.root_full_acceptance,path),{found:true,value:er[k]});
  const ep=Object.fromEntries(["module","source_sha256","object_sha256","object_bytes","compile_receipt_sha256"].map(k=>[k,er[k]]));ep.all_checks_pass=true;
  for(const [k,path] of Object.entries(gate.actual_primary_fields))eq("prefix-primary-selector/"+k,select(docs.primary,path),{found:true,value:ep[k]});
  const sourceInventory=J(A.source_inventory.path),repairedInventory=J(A.repaired_source_inventory.path),rootSource=J(A.root_source_adoption.path),
    verification=J(A.accepted_native_cnf.verification.path),summary=J(A.accepted_native_cnf.canonical_summary.path),
    custodyInventory=J(A.custody_inventory.path),strictReport=J(A.prefix_strict_report.path);
  eq("historical-original-source-adoption",[rootSource.source_commit,rootSource.source_sha256,rootSource.source_bytes,rootSource.accepted_dependencies,rootSource.pending_dependencies],["fc8f99bc96a1a6dc33d28a928704ccaff48b881e",FC.original_source_sha256,14835,30,1]);
  eq("historical-original-inventory",[sourceInventory.source_sha256,sourceInventory.source_bytes,sourceInventory.accepted_dependency_modules,sourceInventory.pending_modules.length],[FC.original_source_sha256,14835,30,1]);
  deep("accepted-prefix-closure",strictReport.complete_closure,pins);
  const custodyByName=Object.fromEntries(custodyInventory.modules.map(r=>[r.module,r]));
  for(const row of sourceInventory.modules){deep("historical-base-row/"+row.module,custodyByName[row.module],row);eq("native-cnf-source-pin/"+row.module,verification.source_modules_sha256[row.module],row.source_sha256);}
  eq("original-native-verdicts",[verification.status,summary.status,verification.mode,summary.mode],["passed","passed","changed","changed"]);
  for(const phase of ["rules","build","kernel_replay","axioms"])eq("native-phase/"+phase,[verification.phases[phase].status,summary.phases[phase].status],["passed","passed"]);
  function scanScope(label,source,bindings) {
    const re=/\b([A-Za-z_]\w*)\s*((?:\[(?:'[^'\n]*'|"[^"\n]*"|\d+)\])+)/g;
    for(const m of source.matchAll(re)){if(!has(bindings,m[1]))continue;const path=[...m[2].matchAll(/\[('([^']*)'|"([^"]*)"|(\d+))\]/g)].map(a=>a[2]??a[3]??Number(a[4]));const got=select(bindings[m[1]],path);const tag=label+":"+m[1]+m[2];check("literal-selector/"+tag,got.found);selectors.push({scope:label,variable:m[1],path,present:got.found});const tail=source.slice(m.index+m[0].length);const lit=/^\s*(==|is)\s*(True\b|False\b|None\b|\d+(?![\w.]|'|")|'[^'\n]*'|"[^"\n]*")/.exec(tail);if(lit&&got.found){const s=lit[2];const v=s==="True"?true:s==="False"?false:s==="None"?null:/^\d/.test(s)?Number(s):s.slice(1,-1);eq("literal-predicate/"+tag,got.value,v);}}
  }
  scanScope("dependency-guard",F["require_actual_dependencies.py"],{plan:P,binding:D,contracts:A,inventory:V,inputs:I,requirements:R,import_receipt:AR,source_review:API,source_inventory:sourceInventory,repaired_inventory:repairedInventory,custody_inventory:custodyInventory,root_source:rootSource,original:A.accepted_native_cnf,verification,summary,kernel:verification.phases.kernel_replay,strict_report:strictReport,prefix_row:D.prefix_import_record,index:CI,transport:CT});
  scanScope("failure-gate",bundle.failure_function,{plan:P,contract:FC,files:FC.files,failure,receipt,prior_inputs:priorI,prior_requirements:priorR,prior_inventory:priorV,prior_plan:priorP});
  scanScope("coordinator-plan",F["run_first_compile.py"],{plan:P});
  scanScope("installer",F["install_new_source.py"],{contract:K,inputs:I});
  scanScope("harness",F["compile_source/harness/compile_new_module.py"],{data:AR,extra:I});
  scanScope("restorer",F["restore_inputs.py"],{requirements:R,index:CI});
  const constants=(s)=>Object.fromEntries([...s.matchAll(/^([A-Z][A-Z_0-9]*) = (?:'([^']*)'|(\d+))$/gm)].map(m=>[m[1],m[2]??Number(m[3])]));
  const rc=constants(F["restore_inputs.py"]),cc=constants(F["run_first_compile.py"]);
  for(const [k,v] of Object.entries({REQUIREMENTS_SHA:id(F["requirements.json"]).sha256,ORIGINAL_REQUIREMENTS_SHA:id(F["requirements.json"]).sha256,CHECKOUT_INDEX_SHA:id(F["checkout_payload_index.json"]).sha256,CHECKOUT_INDEX_BYTES:id(F["checkout_payload_index.json"]).bytes,CHECKOUT_TREE:CI.git_tree,DOWNLOADER_SHA:id(F["helpers/download_bootstrap_artifacts.py"]).sha256,RUNTIME_RESTORER_SHA:id(F["helpers/restore_runtime_portable.py"]).sha256}))eq("restorer-named-literal/"+k,rc[k],v);
  eq("coordinator-plan-literal",cc.PLAN_SHA,id(F["plan.json"]).sha256);
  for(const lit of ["len(git_rows) == 51","len(index['entries']) == 51","transport['checkout']['unique_payloads'] == 51"])check("guard-current-count/"+lit,F["require_actual_dependencies.py"].includes(lit));
  check("both-exact-source-byte-gates",(F["run_first_compile.py"].match(/plan\['source_sha256'\], 14846\)/g)||[]).length===2);
  check("failure-gate-before-provider-context",F["run_first_compile.py"].indexOf("original_failure = require_original_failure(package, plan)")<F["run_first_compile.py"].indexOf("workspace, parent_inventory, provenance = context(package, plan, evidence)"));
  for(const d of bundle.derivations.source_program_derivatives){
    let text=B[d.path];eq("inverse-input/"+d.path,id(text),d.input);
    for(let n=0;n<d.operations.length;n++){const o=d.operations[n];eq("forward-count/"+d.path+"/"+n,text.split(o.from).length-1,o.count);text=text.split(o.from).join(o.to);}
    eq("forward-bytes/"+d.path,text,F[d.path]);eq("forward-identity/"+d.path,id(text),d.output);
    for(let n=d.operations.length-1;n>=0;n--){const o=d.operations[n];eq("inverse-count/"+d.path+"/"+n,text.split(o.to).length-1,o.count);text=text.split(o.to).join(o.from);}
    eq("inverse-bytes/"+d.path,text,B[d.path]);
  }
  const fd=bundle.derivations.failure_gate_derivative;let ft=bundle.failure_parent_function;
  eq("failure-helper-input",id(ft),fd.input);for(const [n,o] of fd.operations.entries()){eq("failure-helper-forward/"+n,ft.split(o.from).length-1,o.count);ft=ft.split(o.from).join(o.to);}
  eq("failure-helper-output",ft,bundle.failure_function);
  for(let n=fd.operations.length-1;n>=0;n--){const o=fd.operations[n];eq("failure-helper-inverse/"+n,ft.split(o.to).length-1,o.count);ft=ft.split(o.to).join(o.from);}eq("failure-helper-inverse-exact",ft,bundle.failure_parent_function);
  check("failure-helper-insert-exact",F["run_first_compile.py"].includes(bundle.failure_function));
  for(const r of bundle.derivations.unchanged_function_spans){check("unchanged-span/"+r.path+"/"+r.name,bundle.unchanged_span_check[r.path+"#"+r.name]===true);}
  const bindingText=F["run_first_compile.py"].split("    bindings = {")[1].split("\n    for key, value in bindings.items()")[0];
  const digestFields=[...bindingText.matchAll(/'([a-z_]+_sha256)'\s*:/g)].map(m=>m[1]);
  eq("actual-dispatch-field-count",digestFields.length,21);
  eq("actual-dispatch-unique-count",new Set(digestFields).size,21);
  check("actual-failure-dispatch-field",digestFields.includes("original_failure_contract_sha256"));
  eq("producer-byte-identity",id(F["print_retained_diagnostics.py"]),{sha256:"6874ad44a71197325870e09355859d17b5ecc594ff66ee7b3f989a2cd9861b59",bytes:6628,git_blob:"bb2d974e05135e9caf89a54381e92d02212a05e1"});
  eq("producer-caps",[P.stdout_diagnostic.fixed_paths,P.stdout_diagnostic.maximum_file_bytes,P.stdout_diagnostic.maximum_total_bytes,P.stdout_diagnostic.chunk_bytes,P.stdout_diagnostic.maximum_original_utf8_bytes],[23,4194304,16777216,3072,67108864]);
  eq("decoder-reuse-gate",[P.owned_stdout_decoder.source_commit,P.owned_stdout_decoder.root_source_adoption_commit,P.owned_stdout_decoder.source_protocol_reuse_only,P.owned_stdout_decoder.decoder_calls],["de3148725f42601df872794c5b4c337068f5423d","f1adc0188ded84639debd4a945cfb86d68b70c48",true,0]);
  const bad=checks.filter(r=>!r.pass);
  return {schema:"p196-native-edge-elaboration-repair1-author-metadata-result-v1",status:bad.length?"FAIL_METADATA_ONLY":"PASS_METADATA_ONLY_NO_SUBJECT_EXECUTION",check_count:checks.length,failed_checks:bad.length,all_checks_pass:bad.length===0,literal_json_selectors:selectors.length,selectors,checks,actual_dispatch_digest_fields:digestFields,source_program_derivatives:bundle.derivations.source_program_derivatives.length,source_operations:bundle.derivations.operation_count,source_substitutions:bundle.derivations.substitution_count,unchanged_function_spans:bundle.derivations.unchanged_function_spans.length,subject_calls:0,compiler_calls:0,checker_calls:0,decoder_calls:0,original_log_reads:0,original_artifact_reads:0,ref_mutations:0,workflow_activations:0};
}
return validateEdgeRepairMetadata;
