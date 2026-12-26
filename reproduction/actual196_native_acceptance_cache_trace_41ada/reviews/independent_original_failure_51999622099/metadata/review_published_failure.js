function reviewPublishedCacheTraceFailure(R,H){
 const records=[];const C=(id,pass,detail)=>records.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const T=id=>R[id].response.structuredContent.content,J=id=>JSON.parse(T(id)),pin=id=>H.pinText(T(id));
 const inventory=J("decoded_inventory"),binding=J("actual_binding"),guard=J("root_failure_closed_guard"),decoded=J("decoded_result"),receipt=J("raw/compiler_stage_receipt.json"),started=J("raw/compiler_stage_started.json"),invocation=J("raw/compile_invocation.json"),restored=J("raw/restored_inputs.json"),installation=J("raw/installation_receipt.json"),mirror=J("raw/compiler_stage_mirrors.json"),failure=J("raw/coordinator_failure.json"),plan=J("accepted_hosted_plan"),imports=J("source_import_inventory"),root=J("root_failure_verification"),predecode=J("actual_predecode_review");
 const actual={source_commit:"1bb6ea831ce05ef851d9ebc5e0ea54cb33118ece",run_id:51999622099,job_id:160776532621,attempt:1};
 const module="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace";
 const sourcePin={bytes:19414,sha256:"35e9399274ab95483a8a33df8c74724a486367ebbd6e3a6cd7a471785c1b471a",git_blob:"40581eb120b5122aeb6613899f76a87a9a2bca00"};
 const sourcePath=receipt.LEAN_PATH+"/"+module.replaceAll(".","/")+".lean";
 const rawTree=J("raw_tree"),dir=J("custody_directory"),commit=J("custody_commit"),rootCommit=J("root_failure_commit");
 C("custody commit tree parent",commit.sha==="8c9013d8d76e001ddcfdd4eee64b881c256cb00d"&&commit.tree.sha==="8634b49174f7ba0abdda2c02a3c17170cd2f684d"&&commit.parents.length===1&&commit.parents[0].sha==="64306d8291bc96633b21991a1d7989a6180f259b");
 C("Root failure child retains exact custody",rootCommit.sha==="a1e5be97aabe4e17fd35dd4e52ede9404f551801"&&rootCommit.tree.sha==="6319701ce16ebb043d1a59dcbaa46789ba5ff22e"&&rootCommit.parents.length===1&&rootCommit.parents[0].sha===commit.sha);
 C("commit-bound raw tree",dir.find(x=>x.name==="raw")?.sha===rawTree.sha&&rawTree.sha==="142c65eca50f2a2c5d7fe3ffdcc0384c631cb4c0"&&rawTree.truncated===false);
 C("25 custody files",dir.filter(x=>x.type==="file").length+rawTree.tree.filter(x=>x.type==="blob").length===25);
 const topFiles={"decoded_inventory":"decoded_inventory.json","decoded_result":"decoded_result.json","actual_binding":"actual_binding.json","closed_intake_guard":"closed_intake_guard.json"};
 for(const[id,name]of Object.entries(topFiles)){const d=dir.find(x=>x.name===name),p=pin(id);C("top raw identity "+name,d?.sha===p.git_blob&&d?.size===p.bytes);}
 for(const[k,v]of Object.entries(actual)){C("inventory actual "+k,inventory[k]===v);C("binding actual "+k,binding.actual[k]===v);C("closed guard actual "+k,guard[k]===v);}
 C("actual operations parent",binding.actual.operations_parent==="541787689f498659ccad891c61a189a95e0f5f2e");
 C("accepted predecode peer bound",binding.predecode_review.commit==="fe335252be36ba948fd878aaf61014bb203dedd8"&&binding.predecode_review.blob===pin("actual_predecode_review").git_blob&&binding.predecode_review.sha===pin("actual_predecode_review").sha256&&binding.predecode_review.bytes===pin("actual_predecode_review").bytes);
 C("accepted predecode only identity gate",predecode.status==="PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_FIRST_COMPILE_ACTUAL_ORIGINAL_BINDING");
 C("closed once-intake tuple",binding.closed===true&&binding.original_requests===1&&binding.decoder_invocations===1&&binding.artifact_reads===0);
 C("authoritative terminal guard",guard.closed===true&&guard.original_log_requests===1&&guard.decoder_invocations===1&&guard.original_artifact_reads===0&&guard.maximum_log_requests===1&&guard.maximum_decoder_invocations===1&&guard.archive_fallback_authorized===false);
 C("no success primary or accepted target",guard.success_primary_verifier_invocations===0&&guard.target_compiled===false&&root.success_primary_verifier_invocations===0&&root.new_theorems_accepted===0);
 C("raw original pin retained only",JSON.stringify(binding.original_log)===JSON.stringify(inventory.original_log)&&binding.original_log.bytes===352452&&binding.original_log.git_blob==="3b9c0751c4d649df358ec241e401fdfe9e5da59a"&&binding.original_log.sha256==="fee4df5f68e30037ee05035e0072ee0a48b7f373ca6da0aaf1a789764d8a8ea9");
 const dp=pin("decoded_result");
 C("published decoded result identity",dp.bytes===binding.decoded_result.bytes&&dp.sha256===binding.decoded_result.sha256&&dp.git_blob===binding.decoded_result.git_blob);
 C("decoded result is byte custody only",decoded.status==="PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY"&&decoded.proof_acceptance===false&&decoded.original_proof_stage_status==="NOT_INFERRED");
 C("130 frames 23 records 19 exports",decoded.frames===130&&decoded.records.length===23&&Object.keys(decoded.files).length===19&&inventory.frames===130&&inventory.record_count===23&&inventory.files.length===19);
 C("exact export byte total",inventory.raw_bytes===226798&&inventory.files.reduce((n,f)=>n+f.bytes,0)===226798&&decoded.diagnostic_end.raw_bytes_exported===226798);
 C("all original raw paths retained",rawTree.tree.filter(x=>x.type==="blob").length===inventory.files.length);
 C("unique role records",new Set(decoded.records.map(r=>r.role)).size===23&&new Set(decoded.records.map(r=>r.path)).size===23);
 for(const f of inventory.files){
  const raw=T(f.path),p=pin(f.path),tree=rawTree.tree.find(x=>"raw/"+x.path===f.path),d=decoded.files[f.role],r=decoded.records.find(x=>x.role===f.role);
  C("original raw identity "+f.role,p.bytes===f.bytes&&p.sha256===f.sha256&&p.git_blob===f.git_blob&&f.bytes===f.original_bytes&&f.sha256===f.original_sha256);
  C("published raw tree "+f.role,tree?.sha===f.git_blob&&tree?.size===f.bytes&&tree?.mode==="100644");
  C("published decoder body "+f.role,d?.utf8===raw&&d?.bytes===f.bytes&&d?.sha256===f.sha256&&d?.path===f.original_path);
  C("original role record "+f.role,r?.status==="EXACT_RAW_BYTES"&&r?.path===f.original_path&&r?.bytes===f.bytes&&r?.sha256===f.sha256);
 }
 const abs=["restoration_failure","native_runtime_failed","compiler_stage_object","compiled_only_report"];
 C("four exact absent roles",JSON.stringify(inventory.absent.map(x=>x.role).sort())===JSON.stringify([...abs].sort()));
 for(const role of abs){const a=inventory.absent.find(x=>x.role===role),r=decoded.records.find(x=>x.role===role);C("absent "+role,a?.status==="ABSENT_FROM_THIS_EXECUTION"&&r?.status===a.status&&r?.path===a.path&&!Object.hasOwn(decoded.files,role));}
 C("end records equal published records",JSON.stringify(decoded.diagnostic_end.file_records)===JSON.stringify(decoded.records));
 C("diagnostic counters describe exporter only",decoded.diagnostic_begin.compiler_calls===0&&decoded.diagnostic_end.compiler_calls===0&&decoded.compiler_calls===0&&invocation.compile_helper_invocations===1);
 C("exact original source snapshot",JSON.stringify(pin("original_source"))===JSON.stringify(sourcePin)&&T("raw/compiler_stage_source_snapshot.raw")===T("original_source"));
 C("same module and source throughout",receipt.module===module&&started.module===module&&receipt.source_sha256===sourcePin.sha256&&started.source_sha256===sourcePin.sha256&&invocation.source_sha256===sourcePin.sha256&&installation.source_sha256===sourcePin.sha256&&plan.source_sha256===sourcePin.sha256&&plan.source_bytes===sourcePin.bytes);
 C("genuine compiler failure",receipt.status==="COMPILER_ERROR"&&receipt.returncode===1);
 C("started snapshot is prior stage",started.status==="RUNNING"&&started.started_utc_unix===receipt.started_utc_unix&&JSON.stringify(started.command)===JSON.stringify(receipt.command));
 C("wall and resident memory recorded",receipt.wall_seconds===0.8178223599999797&&receipt.max_rss_kib===516396);
 C("60 seconds and 8 GiB retained",receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592);
 C("strict command exact",JSON.stringify(receipt.command)===JSON.stringify([receipt.LEAN_SYSROOT+"/bin/lean","-j1","-s262144","-DwarningAsError=true","-o",receipt.stage_path+"/module.olean",sourcePath]));
 C("compiler binary pin retained",receipt.compiler_sha256===plan.runtime.compiler_sha256&&receipt.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 C("exact harness and input links",receipt.harness_sha256===plan.harness_sha256&&invocation.harness_sha256===plan.harness_sha256&&installation.harness_sha256===plan.harness_sha256&&installation.inputs_sha256===plan.execution_inputs_sha256&&installation.compile_contract_sha256===plan.compile_contract_sha256);
 C("actual invocation source",invocation.source_commit===actual.source_commit&&invocation.installation_receipt_sha256===pin("raw/installation_receipt.json").sha256);
 C("one target call no inherited recompile or replay",invocation.compile_helper_invocations===1&&invocation.old_import_compiles===0&&invocation.old_proof_replays===0&&invocation.official_replays===0&&receipt.official_replay===false&&receipt.old_import_build===false);
 C("restoration completed",restored.status==="EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED"&&restored.original_bytes_reconstructed_or_recompiled===false&&restored.p196_compilations===0&&restored.p196_replays===0);
 C("same reviewed checkout requirements",restored.requirements_sha256===plan.requirements_sha256&&restored.checkout_payload_index_sha256===plan.checkout_payload_index_sha256&&restored.checkout_payload_tree===plan.checkout_payload_tree&&restored.git_blob_network_reads===0&&restored.git_blob_transport_http_retries===0);
 const before=receipt.protected_inputs_before,after=receipt.protected_inputs_after,prior=invocation.prior_protected_files;
 C("90 prior 91 compile protection entries",Object.keys(prior).length===90&&Object.keys(restored.restored_files).length===90&&Object.keys(before).length===91&&Object.keys(after).length===91);
 C("same exact map key sets",JSON.stringify(Object.keys(before).sort())===JSON.stringify(Object.keys(after).sort()));
 for(const[path,sha]of Object.entries(before))C("unchanged compile protection "+path,typeof sha==="string"&&/^[0-9a-f]{64}$/.test(sha)&&after[path]===sha);
 for(const[path,sha]of Object.entries(prior))C("original prior protection "+path,before[path]===sha&&after[path]===sha&&restored.restored_files[path]===sha);
 C("only target source added",JSON.stringify(Object.keys(before).filter(p=>!Object.hasOwn(prior,p)))===JSON.stringify([sourcePath])&&before[sourcePath]===sourcePin.sha256);
 C("started map exact",JSON.stringify(started.protected_inputs_before)===JSON.stringify(before)&&receipt.protected_inputs_unchanged===true);
 C("accepted 34 imports and 35 closure",imports.modules.length===34&&imports.pending_modules.length===0&&imports.accepted_import_module_count===34&&imports.target_closure_module_count===35&&restored.source_object_import_pairs===34&&plan.accepted_dependencies===34&&plan.target_closure===35);
 for(const m of imports.modules){for(const kind of ["source","object"]){const path=receipt.LEAN_PATH+"/"+m.module.replaceAll(".","/")+(kind==="source"?".lean":".olean");C("accepted import protection "+m.module+" "+kind,prior[path]===m[kind+"_sha256"]&&before[path]===m[kind+"_sha256"]&&after[path]===m[kind+"_sha256"]);}}
 C("receipt and log mirrors exact",T("raw/compiler_workspace_receipt.json")===T("raw/compiler_stage_receipt.json")&&T("raw/compiler_workspace_log.log")===T("raw/compiler_stage_log.log"));
 C("original mirror attestation bound",mirror.receipt_sha256===pin("raw/compiler_stage_receipt.json").sha256&&Object.values(mirror.mirrors).every(x=>x.status==="MATCH"));
 const log=T("raw/compiler_stage_log.log"),errorSites=[...log.matchAll(/NativeAcceptanceCacheTrace\.lean:(\d+):(\d+): error:([^\n]*)/g)].map(m=>({line:Number(m[1]),column:Number(m[2]),message:m[3].trim()}));
 C("original compiler log hash",receipt.compiler_log_sha256===pin("raw/compiler_stage_log.log").sha256);
 C("two exact elaboration error locations",JSON.stringify(errorSites.map(x=>[x.line,x.column]))===JSON.stringify([[145,4],[310,6]])&&(log.match(/: error:/g)||[]).length===2);
 C("cached-return conditional is the observed residual",log.includes("if (letters w.reversedLetters, nativeCenter w.slot) ∈ List.map Prod.fst cache.words then")&&log.includes("else receiptId receipt"));
 C("marked projection is the observed residual",log.includes("callDelta N pool (forgetValues (markedCache cache event.edge)) event.edge.source")&&log.includes("callDelta N pool (markEdge (forgetValues cache) event.edge) event.edge.source"));
 C("no timeout or allocation diagnostic",!/std::bad_alloc|out of memory|maximum heartbeats|maximum recursion|stack overflow|segmentation fault|panicked|timed out/i.test(log));
 const axioms=[...log.matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g)].map(m=>({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim())}));
 C("four ordered printed endpoints",JSON.stringify(axioms.map(x=>x.endpoint))===JSON.stringify(plan.endpoints)&&axioms.length===4);
 for(const a of axioms)C("error-generated sorryAx rejected "+a.endpoint,a.axioms.includes("sorryAx")&&a.axioms.every(x=>["propext","sorryAx","Classical.choice","Quot.sound"].includes(x)));
 C("coordinator stopped after genuine receipt",failure.phase==="GENUINE_RECEIPT_READBACK"&&failure.compile_helper_invocations===1&&failure.no_automatic_retry===true&&failure.actual_compile_status_must_be_read_from_retained_original_stage===true&&failure.http_status===null&&failure.provider_http_failure===null);
 C("no official or old proof in coordinator",failure.official_replays===0&&failure.old_import_compiles===0&&failure.old_proof_replays===0);
 C("Root published failure summary retained without replay",root.status==="VERIFIED_GENUINE_COMPILER_ERROR_NO_ACCEPTED_PROOF"&&root.pass===26&&root.failed===0&&root.compiler_status===receipt.status&&root.returncode===receipt.returncode&&root.full_kernel_acceptance===false);
 return {schema:"p196-independent-cache-trace-original-failure-new-data-comparisons-v1",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,all_checks_pass:records.every(x=>x.pass),records,actual,module,source:sourcePin,receipt:pin("raw/compiler_stage_receipt.json"),compiler_log:pin("raw/compiler_stage_log.log"),status:receipt.status,returncode:receipt.returncode,wall_seconds:receipt.wall_seconds,max_rss_kib:receipt.max_rss_kib,observed_error_sites:errorSites,rejected_axiom_prints:axioms,accepted_import_count:34,closure_count:35,prior_protections:90,compile_protections:91,Root26_validator_replayed:0,prior_133_or_103_replayed:0,original_calls:0,decoder_calls:0,proof_calls:0,compiler_calls:0,full_kernel_acceptance:false,P196:"UNRESOLVED"};
}
