function validateCompletion30Narrow(I,H){
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), check=(name,x)=>{checks.push({name,passed:!!x});if(!x)throw Error(name);};
 const F=I.current,O=I.predecessor,C=JSON.parse(F["control_manifest.json"]),S=JSON.parse(F["source_tree_binding.json"]),A=JSON.parse(F["intake_publication_binding.json"]),R=JSON.parse(F["source_interface_review.json"]),M=JSON.parse(I.manifest),G=JSON.parse(I.registry).Completion30,K=JSON.parse(I.core).pairs;
 check("exact_current_commit",I.commit.sha==="c8b9592144f780b995c81e1e61b0ab654cc830a5"&&I.commit.tree.sha==="87ded8707d69451d4b6b68d121d0ead752fad913"&&eq(I.commit.parents.map(x=>x.sha),["c9c066629a2d83d379556dd480ec66ad8c98372a"]));
 check("19_current_content_readbacks",Object.keys(F).length===19&&I.readbacks.length===19&&I.readbacks.every(x=>H.sha256(F[x.relative_path])===x.sha256&&H.utf8(F[x.relative_path]).length===x.bytes));
 check("824_unique_inputs",C.files.length===824&&new Set(C.files.map(x=>x.path)).size===824);
 for(const [name,tree,rows,prefix,bk,hk] of [["source",I.source_tree,S.actual_tree_file_readbacks,S.source_prefix,"utf8_bytes","source_sha256"],["intake",I.intake_tree,A.files,A.prefix,"bytes","sha256"]]){
  const blobs=tree.tree.filter(x=>x.type==="blob"),by=new Map(rows.map(x=>[x.relative_path,x])),pins=C.files.filter(x=>x.path.startsWith(prefix+"/")),pm=new Map(pins.map(x=>[x.path,x]));
  check(name+"_tree_count",!tree.truncated&&blobs.length===rows.length&&pins.length===rows.length);
  check(name+"_actual_blob_size",blobs.every(x=>{const r=by.get(x.path);return r&&x.mode==="100644"&&x.sha===r.git_blob_sha&&x.size===r[bk];}));
  check(name+"_all_manifest_pins",rows.every(x=>{const p=pm.get(x.path);return p&&p.sha256===x[hk]&&p.bytes===x[bk];}));
 }
 check("117_source_revision2",S.source_frozen_revision===2&&S.actual_tree_file_readbacks.length===117&&S.actual_tree_file_readbacks.reduce((n,x)=>n+x.utf8_bytes,0)===1309626);
 check("698_intake",A.files.length===698&&A.files.reduce((n,x)=>n+x.bytes,0)===36667759);
 check("current_source_tree",I.checkpoint.tree.find(x=>x.path==="completion30-source-20261224").sha===S.source_subtree);
 check("current_intake_tree",I.checkpoint.tree.find(x=>x.path==="accepted439-intake-controls-20261224").sha===A.subtree);
 check("manifest_registry_pins",H.sha256(I.manifest)===S.manifest_sha256&&H.sha256(I.registry)===S.registry_sha256);
 check("439_exact_core",H.sha256(I.core)===S.accepted439_core_sha256&&K.length===439&&new Set(K.map(x=>x.module)).size===439);
 check("36_targets_68_audits",M.targets.length===36&&M.targets.flatMap(x=>x.endpoints).length===68);
 check("registry_modules",eq(G.modules,M.targets.map(x=>x.module)));
 check("registry_endpoints",eq(G.endpoints,M.targets.flatMap(x=>x.endpoints))&&new Set(G.endpoints).size===68);
 check("registry_endpoint_modules",eq(G.endpoint_modules,Object.fromEntries(M.targets.flatMap(x=>x.endpoints.map(e=>[e,x.module])))));
 const by=new Map(K.map(x=>[x.module,x])),names=new Set(by.keys());let ordered=true;for(const r of M.targets){ordered=ordered&&!names.has(r.module)&&r.imports.every(d=>!d.startsWith("P196.")||names.has(d));names.add(r.module);}
 check("accepted_excluded_and_topological",ordered&&M.targets.every(x=>!by.has(x.module)));
 const direct=M.accepted_direct_dependencies;
 check("24_exact_accepted_tuples",direct.length===24&&direct.every(x=>{const y=by.get(x.module);return y&&["module","source_sha256","object_sha256","imports"].every(k=>eq(x[k],y[k]));}));
 check("direct_array_equality",eq(S.accepted_direct_dependencies,direct)&&eq(R.accepted_direct_dependencies,direct));
 const selected=new Set(M.targets.map(x=>x.module)),used=new Set(M.targets.flatMap(x=>x.imports.filter(d=>selected.has(d)))),roots=M.targets.filter(x=>!used.has(x.module)).map(x=>x.module);
 check("three_exact_roots",roots.length===3&&eq(roots,S.new_registry_roots)&&eq(roots,R.source_packet.roots));
 const extra=C.files.filter(x=>!x.path.startsWith(S.source_prefix+"/")&&!x.path.startsWith(A.prefix+"/")),ctrl=extra.filter(x=>x.path.includes("/completion30-hosted-20261224/"));
 check("eight_controls_one_downloader",extra.length===9&&ctrl.length===8&&extra.filter(x=>x.path.endsWith("/inventory.py")).length===1);
 check("current_control_pins",ctrl.every(x=>{const t=F[x.path.split("/").pop()];return typeof t==="string"&&H.sha256(t)===x.sha256&&H.utf8(t).length===x.bytes;}));
 const change=JSON.parse(F["controller_interface_correction.json"]);
 check("exact_two_runner_changes",O["completion30_runner.py"].replace('path = INTAKE_DIR/"intake_reuse426.py"','path = INTAKE_DIR/"intake_reuse439.py"').replace(change.changes.old,change.changes.replacement)===F["completion30_runner.py"]);
 const expected=JSON.parse(O["control_manifest.json"]),row=expected.files.find(x=>x.path.endsWith("/completion30_runner.py"));row.sha256=H.sha256(F["completion30_runner.py"]);row.bytes=H.utf8(F["completion30_runner.py"]).length;
 check("manifest_one_pin_change",eq(expected,C));
 check("workflow_one_pin_change",O["workflow.yml"].replace(H.sha256(O["control_manifest.json"]),H.sha256(F["control_manifest.json"]))===F["workflow.yml"]);
 check("corrected_adapter_file_exists",A.files.some(x=>x.relative_path==="intake_reuse439.py"&&x.sha256==="5cefefe9c6d68643f849b60886929f4a8abb7f44fe94da6ec74a5985dfeac504"));
 const extract=(t,n)=>{const p=t.indexOf("def "+n+"(");if(p<0)throw Error(n);const a=t.slice(p),j=a.slice(1).search(/^def \w+\(/m);return j<0?a:a.slice(0,j+1);};
 check("pinned_baseline",H.sha256(F["baseline_completion13_runner.py"])==="f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45");
 for(const n of ["gate_targets","read_plan","main"])check("baseline_"+n,extract(F["completion30_runner.py"],n)===extract(F["baseline_completion13_runner.py"],n));
 check("unchanged_validator",H.sha256(F["validate_static.py"])==="c4e9f74481d4d5f9cd7d9d67a3dc3270f6ca0d61e1138f7c840f7b33f6794348");
 const r=F["completion30_runner.py"],w=F["workflow.yml"],v=F["validate_static.py"];
 const constants={};for(const n of ["REVIEWED_TARGET_ROWS","ACCEPTED_CONTEXT","TARGET_SCOPE"]){const prefix=n+" = json.loads(",line=r.split("\n").find(x=>x.startsWith(prefix));constants[n]=JSON.parse(JSON.parse(line.slice(prefix.length,-1)));}
 check("runner_exact_full_targets",eq(constants.REVIEWED_TARGET_ROWS,M.targets));
 check("aggregate_scope_and_context",eq(constants.ACCEPTED_CONTEXT,R.accepted_context)&&eq(constants.TARGET_SCOPE,R.scope));
 check("aggregate_exact_projection",eq(R.source_bindings,M.targets.map(x=>({module:x.module,source_sha256:x.source_sha256,source_utf8_bytes:x.source_utf8_bytes,imports:x.imports,endpoints:x.endpoints,scope:x.provenance.scope}))));
 const steps=[...w.matchAll(/^      - (?:name: (.+)|uses: (.+))$/gm)].map(x=>x[1]??x[2]);
 check("ten_steps_static_before_download",steps.length===10&&steps[1].startsWith("Validate ")&&steps[2].startsWith("Validate ")&&steps[3].startsWith("Download "));
 check("finite_push_branch",w.includes("'on':\n  push:\n    branches:\n      - research/ffba-completion30-20261224\n")&&!w.includes("workflow_dispatch:")&&!w.includes("schedule:"));
 check("read_only_permissions",w.includes("permissions:\n  contents: read\n  actions: read\n"));
 check("no_cancel_persist_or_continue_on_error",w.includes("cancel-in-progress: false")&&w.includes("persist-credentials: false")&&!w.includes("continue-on-error"));
 check("workflow_current_manifest_pin",w.includes(H.sha256(F["control_manifest.json"])));
 check("blocking_static_pipefail",w.slice(w.indexOf("Validate the exact source"),w.indexOf("Download the original")).includes("set -euo pipefail"));
 check("static_output_path",w.includes('python3 "$P196_PACKET/validate_static.py" --checkout "$GITHUB_WORKSPACE" --output "$RUNNER_TEMP/p196_completion30_static_validation.json"'));
 const blocks=[];for(const x of w.matchAll(/^([ ]+)python3 - <<'PY'\n/gm)){const start=x.index+x[0].length,end=w.indexOf("\n"+x[1]+"PY",start);if(end<0)throw Error("heredoc");blocks.push(w.slice(start,end));}
 check("five_inline_Python_text_blocks",blocks.length===5);
 check("sole_original_artifact_tuple",blocks[1].includes('"id":17834065800')&&blocks[1].includes('"size_in_bytes":339026645')&&blocks[1].includes("9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d"));
 check("prepare_paths_and_strict_return",blocks[2].includes('"p196_completion30_inputs/17834065800.zip"')&&blocks[2].includes('"p196_exact439_completion30"')&&blocks[2].includes("check=True"));
 check("targets_plan_hash_and_strict_return",blocks[3].includes('hashlib.sha256((work/"plan.json").read_bytes()).hexdigest()')&&blocks[3].includes('"--plan-sha256",plan_sha')&&blocks[3].includes("check=True"));
 check("two_always_steps",(w.match(/^        if: always\(\)$/gm)||[]).length===2&&w.includes("      - name: Preserve every original and new individual outcome\n        if: always()\n")&&w.includes("      - name: Save original closure and all proof and failure records\n        if: always()\n"));
 check("published_inputs_preserved",["published_controls","published_sources","published_intake","published_controls/workflow.yml.txt"].every(x=>blocks[4].includes('"'+x+'"')));
 check("static_failure_json_and_log_preserved",["p196_completion30_static_validation.json","p196_completion30_static_validation.log","static_review_validation.json","static_review_validation.log"].every(x=>blocks[4].includes('"'+x+'"')));
 check("all_receipt_classes_preserved",["reuse_prepare_status.json","prepare_status.json","intake.json","new_target_gate/receipt.json"].every(x=>blocks[4].includes('"'+x+'"'))&&blocks[4].includes('glob("*/*/receipt.json")'));
 check("complete_hash_framed_receipts",["RECEIPT_SHA256 ","BEGIN_FULL_RECEIPT ","END_FULL_RECEIPT "].every(x=>blocks[4].includes('"'+x+'"'))&&blocks[4].includes("print(raw.decode()"));
 check("explicit_failed_blocked_nonacceptance",blocks[4].includes("INDIVIDUAL_PASSES_ONLY;FAILED_AND_BLOCKED_NOT_ACCEPTED;P196_UNDECIDED"));
 check("artifact_run_attempt_same_workdir",w.includes("name: p196-exact439-completion30-${{ github.run_id }}-${{ github.run_attempt }}")&&w.includes("path: ${{ runner.temp }}/p196_exact439_completion30"));
 check("artifact_empty_error_and_retention",w.includes("if-no-files-found: error")&&w.includes("compression-level: 0")&&w.includes("retention-days: 90"));
 check("validator_subprocess_guard_before_import",v.indexOf("setattr(subprocess,key,prohibited)")<v.indexOf("spec.loader.exec_module(module)"));
 check("validator_runtime_entrypoints_blocked",["module.intake_adapter.prepare=prohibited","module.intake_adapter.read_intake=prohibited","module.prepare=module.read_plan=module.gate_targets=prohibited"].every(x=>v.includes(x)));
 check("validator_failure_written_then_raised",v.includes('except BaseException as exc:')&&v.includes('"status":"FAILED_NOT_ACCEPTED"')&&v.includes("\n raise\n"));
 check("validator_no_proof_or_general_YAML_claim",v.includes('"proof_execution":False')&&v.includes('"general_yaml_parser_executed":False'));
 check("failed_targets_quarantined",r.includes('quarantine_target(target,directory,name,record)')&&r.includes('require(name not in objects,"Failed object entered the accepted dependency set")'));
 check("missing_imports_blocked",r.includes('"BLOCKED_MISSING_ACCEPTED_IMPORTS"'));
 check("acceptance_after_imported_audit",r.indexOf('require(audit_step["exit_code"]')<r.indexOf('objects[name] = object_sha')&&r.indexOf('objects[name] = object_sha')<r.indexOf('record["status"] = "PASSED"'));
 check("partial_and_aborted_records_retained",r.includes('"FAILED_INDIVIDUAL_RESULTS_PRESERVED"')&&r.includes('"ABORTED_NOT_WHOLE_GATE_ACCEPTED"')&&r.includes('if receipt["status"] != "PASSED":\n        raise SystemExit(1)'));
 const context=JSON.parse(F["static_validation.json"]);check("no_claimed_runtime_validation",context.native_python_validation_executed===false&&context.hosted_python_validation_executed===false&&JSON.parse(F["preflight_context.json"]).first_hosted_static_validation_pending===true);
 return {schema:"p196-completion30-cap-narrow-v8-validation/v1",status:"PASS_CLOUD_V8_SOURCE_DATA_ONLY",check_count:checks.length,checks,execution_context:"FUNCTIONS_V8_JSON_AND_TEXT_ONLY",python_executions:0,general_yaml_parser_executions:0,native_calls:0,prepare_calls:0,read_intake_calls:0,proof_calls:0,numeric_queries:0,artifact_downloads:0,ref_updates:0,p196_decided:false};
}

