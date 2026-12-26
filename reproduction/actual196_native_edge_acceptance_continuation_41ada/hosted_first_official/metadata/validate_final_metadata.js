function validateEdgeFinalMetadata(F,A,C,D,H) {
 const checks=[],selectors=[],eq=(a,b)=>canon(a)===canon(b),memo=new Map();
 function canon(v){if(v&&typeof v==="object")return Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
 function check(id,ok,detail){const row={id,pass:!!ok};if(!ok&&detail!==undefined)row.detail=detail;checks.push(row);}
 const J=p=>JSON.parse(F[p]),pin=p=>{if(!memo.has(p))memo.set(p,H(F[p]));return memo.get(p);};
 const O="original_hosted_compile_source/",p=J("plan.json"),seed=J("plan_seed.json"),strict=J("expected/plan.json"),frozen=J("frozen_inputs.json"),req=J("requirements.json"),index=J("checkout_payload_index.json"),bind=J("actual_compile_acceptance.json");
 const inputs=J(O+"compile_source/harness/execution_inputs.json"),inventory=J(O+"compile_source/harness/import_inventory.json"),endpoint=J(O+"compile_source/harness/endpoint_plan.json");
 const receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),peer=J("original_compile_evidence/independent_strict_review.json"),root=J("original_compile_evidence/root_strict_adoption.json");
 const oldreq=J(O+"requirements.json"),oldIndex=J(O+"checkout_payload_index.json"),row=seed.modules[0];
 const rel=x=>x.slice(C.root.length+1);
 check("same-module",p.module===C.module&&inventory.module===C.module&&endpoint.module===C.module&&receipt.module===C.module&&report.module===C.module);
 check("one-target-four-endpoints",p.module_count===1&&p.endpoint_count===4&&eq(p.endpoints,C.endpoints)&&eq(endpoint.endpoints,C.endpoints));
 check("same-original-source-and-object",p.source_sha256===C.source_sha256&&p.source_bytes===14846&&p.object_sha256===C.object_sha256&&p.object_bytes===545280);
 check("exact-current-acceptance-status",peer.status==="PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_RECOVERABLE_STRICT_PUBLICATION"&&root.status==="PASS_ROOT_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_STRICT_COMPILE_ADOPTION"&&root.strict_compilation_adopted===true);
 check("historical-support-loss-explicit",peer.support_package_complete===false&&peer.unavailable_unpublished_support_bodies===18&&root.independent_detailed_support_complete===false&&bind.historical_unpublished_support_bodies_unavailable===18);
 check("no-historical-review-reexecution",peer.historical_checks_reexecuted===0&&root.historical_checks_reexecuted===0);
 for(const [label,gate,data]of [["independent",bind.independent_acceptance,peer],["root",bind.root_adoption,root]]){
  const local=gate.descriptor.path.slice(C.d.length+1);check(label+"-descriptor",eq({sha256:pin(local).sha256,bytes:pin(local).bytes},{sha256:gate.descriptor.sha256,bytes:gate.descriptor.bytes}));
  check(label+"-protected",eq(strict.files[gate.descriptor.path],{sha256:gate.descriptor.sha256,bytes:gate.descriptor.bytes}));
  for(const assertion of gate.assertions){let v=data,exists=true;for(const key of assertion.path){if(v===null||typeof v!=="object"||!Object.hasOwn(v,key)){exists=false;break;}v=v[key];}
   check(label+"-selector-"+assertion.path.join("."),exists&&eq(v,assertion.equals));selectors.push({gate:label,path:assertion.path,expected:assertion.equals});
  }
 }
 check("91-current-selectors",selectors.length===91);
 const old={};for(const x of inputs.protected_files){check("original-input-"+x.path,x.path.startsWith(C.root+"/")&&eq(strict.files[rel(x.path)],{sha256:x.sha256,bytes:x.bytes}));old[x.path]=x.sha256;}
 check("81-original-inputs",inputs.protected_files.length===81&&Object.keys(old).length===81);
 old[C.root+"/"+row.source]=C.source_sha256;
 check("82-original-compile-protections",Object.keys(old).length===82&&eq(old,receipt.protected_inputs_before)&&eq(old,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true);
 check("actual-compile-success",receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.official_replay===false&&receipt.old_import_build===false&&receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592);
 check("compile-receipt-pin",pin("original_compile_evidence/compiler_stage_receipt.json").sha256===C.receipt_sha256&&receipt.source_sha256===C.source_sha256&&receipt.object_sha256===C.object_sha256&&receipt.object_bytes===C.object_bytes);
 const pairs={};for(const x of inventory.modules){check("unique-import-"+x.module,!Object.hasOwn(pairs,x.module));pairs[x.module]={source:x.source_sha256,object:x.object_sha256};for(const k of ["source","object"])check("import-pair-"+x.module+"-"+k,old[C.root+"/"+x[k]]===x[k+"_sha256"]&&eq(strict.files[x[k]],{sha256:x[k+"_sha256"],bytes:x[k+"_bytes"]}));}
 const closure={...pairs,[C.module]:{source:C.source_sha256,object:C.object_sha256}};
 check("31-imports-32-closure",inventory.modules.length===31&&Object.keys(pairs).length===31&&inventory.accepted_dependency_modules===31&&inventory.prospective_total_module_closure===32&&Object.keys(closure).length===32);
 check("same-complete-closure",eq(seed.accepted_module_pins,pairs)&&eq(seed.closures,{[C.group]:closure})&&eq(report.complete_closure,closure));
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.split("--")[0].slice(7).trim().split(/\s+/).filter(x=>x.startsWith("P196.")));
 check("actual-source-snapshot",pin("original_compile_evidence/compiler_stage_source_snapshot.lean").sha256===C.source_sha256&&pin("original_compile_evidence/compiler_stage_source_snapshot.lean").bytes===14846);
 check("sole-direct-import",eq(imports(F["original_compile_evidence/compiler_stage_source_snapshot.lean"]),inventory.direct_p196_imports)&&eq(inventory.direct_p196_imports,["P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation"]));
 const graph=Object.fromEntries(inventory.modules.map(x=>[x.module,x.direct_p196_imports])),seen=new Set(),todo=[...inventory.direct_p196_imports];while(todo.length){const n=todo.pop();if(seen.has(n))continue;check("graph-node-"+n,Array.isArray(graph[n]));if(!Array.isArray(graph[n]))continue;seen.add(n);todo.push(...graph[n]);}
 check("exact-transitive-import-union",seen.size===31&&Object.keys(graph).every(n=>seen.has(n))&&!seen.has(C.module));
 check("original-report-status",report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.source_commit===C.original_source&&report.run_id===C.original_run&&report.run_attempt===1&&report.original_protected_paths===81&&report.actual_compile_protection_entries===82&&report.official_replays===0&&report.fresh_imported_axiom_audits===0);
 const parentInventory=J("history/parent_source_inventory.json");check("746-original-prepared-paths",parentInventory.commit===C.source_parent&&parentInventory.files.length===746);
 for(const x of parentInventory.files){const a=A[O+x.path];check("original-prepared-"+x.path,a&&a.git_blob===x.git_blob&&a.sha256===x.sha256&&a.bytes===x.bytes);}
 const fileMap={};for(const x of frozen.files){check("frozen-path-"+x.path,!Object.hasOwn(fileMap,x.path)&&!x.path.startsWith("/")&&!x.path.split("/").some(y=>!y||y===".."||y===".")&&!x.path.includes("\\")&&/^[a-f0-9]{64}$/.test(x.sha256)&&Number.isSafeInteger(x.bytes));fileMap[x.path]={sha256:x.sha256,bytes:x.bytes};}
 for(const name of ["frozen_inputs.json","freeze_actual_plan.py"])fileMap[C.d+"/official_gate/"+name]={sha256:pin(name).sha256,bytes:pin(name).bytes};
 check("exact-expected-plan-map",eq(fileMap,strict.files)&&Object.keys(strict.files).length===836&&frozen.files.length===834);
 check("exact-seed-projection",eq({...seed,files:strict.files},strict));
 check("expected-python-json-compatible",!/[\u0080-\uffff]/.test(F["expected/plan.json"])&&F["expected/plan.json"]===JSON.stringify(strict,null,2)+"\n");
 check("one-plan-slot",F["run_first_replay.py.template"].split("__ACTUAL_PLAN_SHA__").length===2);
 check("exact-expected-wrapper",F["expected/run_first_replay.py"]===F["run_first_replay.py.template"].replace("__ACTUAL_PLAN_SHA__",pin("expected/plan.json").sha256));
 check("scope-occurs-once",F["run_first_replay.py.template"].split(F["source_scope.py.inc"]).length===2);
 const suffix=F["run_first_replay.py.template"].match(/helper\.TARGETS = \{args\.name: \('([^']+)'/);
 const helperNs=F["run_first_replay.py.template"].match(/helper\.NS = '([^']+)'/);
 check("exact-helper-module",helperNs&&helperNs[1]+C.group===C.module);
 check("exact-four-helper-qualified-names",suffix&&eq(row.endpoints.map(n=>"Agent104.DFASafety."+suffix[1]+"."+n),C.endpoints));
 check("unchanged-helper",pin("replay_owned_module.py").sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c");
 const full=Object.fromEntries(Object.entries(strict.files).map(([k,v])=>[k,v.sha256]));for(const x of inventory.modules){full[C.root+"/"+x.source]=x.source_sha256;full[C.root+"/"+x.object]=x.object_sha256;}
 for(const [path,digest]of [[row.source,row.source_sha256],[row.object,row.object_sha256],[row.compile_receipt,row.compile_receipt_sha256],[row.compile_log,row.compile_log_sha256],[row.source_snapshot,row.source_sha256],["anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",seed.compiler_sha256],["anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker",seed.checker_sha256]])full[path]=digest;
 check("898-complete-protection-keys",Object.keys(full).length===898&&p.actual_official_expected_protection_entries===898);
 const destinations=Object.fromEntries(req.destinations.map(x=>[x.path,x]));check("836-restoration-paths",req.destinations.length===836&&Object.keys(destinations).length===836&&req.required_paths===836&&p.protected_paths===836);
 check("486-payloads",Object.keys(req.contents).length===486&&req.distinct_payloads===486&&p.distinct_payloads===486);
 for(const x of req.destinations){const match=strict.files[rel(x.path)];check("restoration-pin-"+x.path,x.path.startsWith(C.root+"/")&&match&&match.sha256===x.sha256&&match.bytes===x.bytes&&x.content_key===x.sha256&&req.contents[x.content_key]?.bytes===x.bytes);}
 for(const x of oldreq.destinations)check("retained-original-destination-"+x.path,eq(destinations[x.path],x));
 for(const [sha,x]of Object.entries(oldreq.contents))check("retained-original-payload-"+sha,eq(req.contents[sha],x));
 const needed={};for(const x of Object.values(req.contents)){const r=x.kind==="git_blob"?x:["gzip_decode","zip_member","base64_zip_member"].includes(x.kind)?x.carrier:null;if(r){check("checkout-locator-"+r.sha256,r.repository===C.repository&&/^[a-f0-9]{40}$/.test(r.blob));needed[r.sha256]={sha256:r.sha256,git_blob:r.blob,bytes:r.bytes};}}
 const actual={};for(const x of index.entries){actual[x.sha256]=x;const a=A["checkout_payloads/"+x.sha256];check("checkout-row-"+x.sha256,a&&a.git_blob===x.git_blob&&a.bytes===x.bytes&&a.sha256===x.sha256);}
 check("456-exact-checkout-entries",index.entries.length===456&&Object.keys(actual).length===456&&eq(needed,actual)&&p.checkout_payload_count===456);
 check("checkout-bounds",index.total_payload_bytes===index.entries.reduce((n,x)=>n+x.bytes,0)&&index.maximum_payload_bytes===Math.max(...index.entries.map(x=>x.bytes))&&index.maximum_payload_bytes===3154488);
 for(const x of oldIndex.entries)check("old-checkout-"+x.sha256,eq(actual[x.sha256],x));
 check("fresh-runtime-disjoint",req.destinations.every(x=>!x.path.startsWith(C.root+"/"+C.d+"/hosted_official_runtime/")));
 check("original-ready-retained",eq(strict.files[C.d+"/hosted_runtime/NATIVE_RUNTIME_READY.json"],{sha256:C.ready_sha256,bytes:4053}));
 check("top-level-helpers",A["helpers/download_bootstrap_artifacts.py"]?.sha256==="849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a"&&A["helpers/restore_runtime_portable.py"]?.sha256==="2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b");
 const namedPins={
 official_plan_sha256:"expected/plan.json",wrapper_sha256:"expected/run_first_replay.py",template_sha256:"run_first_replay.py.template",source_scope_sha256:"source_scope.py.inc",freezer_sha256:"freeze_actual_plan.py",helper_sha256:"replay_owned_module.py",plan_seed_sha256:"plan_seed.json",frozen_input_inventory_sha256:"frozen_inputs.json",actual_compile_binding_sha256:"actual_compile_acceptance.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",checkout_payload_index_sha256:"checkout_payload_index.json",workflow_sha256:"workflow_draft.yml",diagnostic_printer_sha256:"print_retained_diagnostics.py",diagnostic_decoder_source_sha256:"decoder/decode_owned_official_stdout.js",diagnostic_decoder_peer_sha256:"decoder/independent_source_review.json",harness_sha256:O+"compile_source/harness/compile_new_module.py",execution_inputs_sha256:O+"compile_source/harness/execution_inputs.json",inventory_sha256:O+"compile_source/harness/import_inventory.json",endpoint_plan_sha256:O+"compile_source/harness/endpoint_plan.json",parent_source_inventory_sha256:"history/parent_source_inventory.json",root_actual_strict_adoption_sha256:"original_compile_evidence/root_strict_adoption.json",independent_actual_strict_review_sha256:"original_compile_evidence/independent_strict_review.json"};
 for(const [key,path]of Object.entries(namedPins))check("plan-named-pin-"+key,p[key]===pin(path).sha256);
 function header(path,key){const m=F[path].match(new RegExp("^"+key+" = (?:'([^']*)'|(\\d+))$","m"));check("source-header-"+path+"-"+key,!!m);return m?(m[1]??Number(m[2])):null;}
 check("coordinator-plan-header",header("run_first_official.py","PLAN_SHA")===pin("plan.json").sha256);
 check("restorer-requirements-header",header("restore_inputs.py","REQUIREMENTS_SHA")===pin("requirements.json").sha256);
 check("restorer-original-requirements-header",header("restore_inputs.py","ORIGINAL_REQUIREMENTS_SHA")===pin(O+"requirements.json").sha256);
 check("restorer-checkout-header",header("restore_inputs.py","CHECKOUT_INDEX_SHA")===pin("checkout_payload_index.json").sha256&&header("restore_inputs.py","CHECKOUT_INDEX_BYTES")===pin("checkout_payload_index.json").bytes&&header("restore_inputs.py","CHECKOUT_TREE")===index.git_tree&&p.checkout_payload_tree===index.git_tree);
 const freezerPins={SOURCE:"original_compile_evidence/compiler_stage_source_snapshot.lean",RECEIPT:"original_compile_evidence/compiler_stage_receipt.json",COMPILED_REPORT:"original_compile_evidence/compiled_only_report.json",INPUTS:O+"compile_source/harness/execution_inputs.json",IMPORTS:O+"compile_source/harness/import_inventory.json",ENDPOINTS:O+"compile_source/harness/endpoint_plan.json",HARNESS:O+"compile_source/harness/compile_new_module.py",HELPER:"replay_owned_module.py",TEMPLATE:"run_first_replay.py.template",SCOPE:"source_scope.py.inc",INPUT_INVENTORY:"frozen_inputs.json",PLAN_SEED:"plan_seed.json",ACCEPTANCE_BINDING:"actual_compile_acceptance.json",ORIGINAL_READY:"original_compile_evidence/native_runtime_ready.json"};
 for(const [key,path]of Object.entries(freezerPins))check("freezer-file-header-"+key,header("freeze_actual_plan.py",key)===pin(path).sha256);
 check("freezer-object-header",header("freeze_actual_plan.py","OBJECT")===C.object_sha256&&header("freeze_actual_plan.py","OBJECT_BYTES")===C.object_bytes&&header("freeze_actual_plan.py","INPUT_COUNT")===834);
 check("root-gate-actually-consumed",F["freeze_actual_plan.py"].includes("root_accepted = binding['root_adoption']")&&F["freeze_actual_plan.py"].includes("for assertion in root_accepted['assertions']:")&&F["freeze_actual_plan.py"].includes("seed['root_compiled_only_adoption_sha256']"));
 for(const path of ["source_scope.py.inc","freeze_actual_plan.py","restore_inputs.py","run_first_official.py","expected/run_first_replay.py"]){const tokens=[...F[path].matchAll(/__[A-Z][A-Z0-9_]+__/g)].map(x=>x[0]);check("all-actual-slots-bound-"+path,path==="freeze_actual_plan.py"?tokens.length===2&&tokens.every(x=>x==="__ACTUAL_PLAN_SHA__"):tokens.length===0);}
 const derivativeResults=[];
 for(const [path,d]of Object.entries(D)){const parentName=path==="freeze_actual_plan.py"||path==="restore_inputs.py"||path==="run_first_official.py"?path+".template":path;const prior=F["history/prospective/"+parentName];
  check("derivation-parent-"+path,prior!==undefined&&eq(H(prior),d.parent));let forward=prior;
  for(let i=0;i<d.edits.length;i++){const x=d.edits[i],n=forward.split(x.from).length-1;check("forward-count-"+path+"-"+i,n===x.count);forward=forward.split(x.from).join(x.to);}
  check("forward-exact-"+path,forward===F[path]&&eq(pin(path),d.derived));let backward=forward;
  for(let i=d.edits.length-1;i>=0;i--){const x=d.edits[i],n=backward.split(x.to).length-1;check("inverse-count-"+path+"-"+i,n===x.count);backward=backward.split(x.to).join(x.from);}
  check("inverse-exact-"+path,backward===prior);derivativeResults.push({path,operations:d.operations,substitutions:d.substitutions,exact_forward:forward===F[path],exact_inverse:backward===prior});
 }
 check("five-final-source-derivatives",derivativeResults.length===5&&derivativeResults.reduce((n,x)=>n+x.operations,0)===43&&derivativeResults.reduce((n,x)=>n+x.substitutions,0)===44);
 const producerPin=pin("print_retained_diagnostics.py"),contract=J("stdout_export_contract.json"),decoderContract=J("decoder/decoder_contract.json");
 check("unchanged25-producer",producerPin.sha256==="3a1dfa17378d9aeeb173187187a78a1ef12249867a8fb25c81460438e0d46469"&&contract.producer_sha256===producerPin.sha256&&decoderContract.producer_sha256===producerPin.sha256);
 check("unchanged-bounded-decoder",pin("decoder/decode_owned_official_stdout.js").sha256==="785c6b87d683ca0ab41538c4e988d281d7c078c48a193b5ebdd3ec9f483d5893"&&decoderContract.maximum_original_log_utf8_bytes===67108864&&decoderContract.complete_input_bound_before_split_and_json===true&&decoderContract.unpaired_utf16_surrogates_refused===true);
 check("25-diagnostic-role-contract",contract.fixed_roles.length===25&&decoderContract.fixed_roles.length===25&&eq(contract.fixed_roles,decoderContract.fixed_roles)&&contract.maximum_file_bytes===4194304&&contract.maximum_total_bytes===16777216&&contract.chunk_bytes===3072);
 const declaredRoles=[...F["print_retained_diagnostics.py"].matchAll(/^\s+\('([^']+)',[^\n]+(?:workspace|ROOT)\),$/gm)].map(x=>x[1]);
 check("25-producer-roles",declaredRoles.length===25&&eq(declaredRoles,contract.fixed_roles.map(x=>typeof x==="string"?x:x.role)));
 for(const key of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt","actual_activation_source","actual_official_attempt","actual_official_decoder_binding","actual_official_source"])check("future-official-unbound-"+key,p[key]===null);
 check("source-only-scope",p.execution_authorized===false&&p.source_recompiles===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.official_wrapper_invocation_limit===1&&p.per_stage_timeout_seconds===1200&&p.official_wrapper_outer_timeout_seconds===2460&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1);
 check("original-intake-closed",p.original_compile_log_intakes===1&&p.original_compile_decodes===1&&p.original_compile_intake_closed===true&&p.original_compile_archive_downloaded===false);
 check("serialized-new-official-only",F["workflow_draft.yml"].includes("branches: [research/41ada-native-edge-acceptance-continuation-first-official]")&&F["workflow_draft.yml"].includes("cancel-in-progress: false")&&!F["workflow_draft.yml"].includes("workflow_dispatch"));
 const dispatchBindings={hosted_plan_sha256:pin("plan.json").sha256,coordinator_sha256:pin("run_first_official.py").sha256,source_manifest_sha256:"BOUND_TO_FINAL_SOURCE_MANIFEST_BYTES",restorer_sha256:p.restorer_sha256,requirements_sha256:p.requirements_sha256,harness_sha256:p.harness_sha256,execution_inputs_sha256:p.execution_inputs_sha256,workflow_sha256:p.workflow_sha256,freezer_sha256:p.freezer_sha256,plan_sha256:p.official_plan_sha256,wrapper_sha256:p.wrapper_sha256,helper_sha256:p.helper_sha256,object_sha256:p.object_sha256,compile_receipt_sha256:p.compile_receipt_sha256};
 check("14-dispatch-digests",Object.keys(dispatchBindings).length===14);
 for(const key of Object.keys(dispatchBindings))check("dispatch-key-consumed-"+key,F["run_first_official.py"].includes("'"+key+"':"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-edge-final-official-metadata-validation-v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,failed_count:failed.length,checks,selectors,derivativeResults,dispatchBindings,full_protection_keys:Object.keys(full).length,source_only:true,subject_calls:0,freezer_calls:0,compiler_calls:0,decoder_calls:0,proof_calls:0,original_intake_calls:0};

}
