function validateNormalizationElaborationRepair(oldSource, newSource, originalInventory, inventory, endpoint, statements, derivation, receipt, failure, log, api, describe) {
 const checks=[]; const need=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const canon=v=>JSON.stringify(v), same=(a,b)=>canon(a)===canon(b);
 need("exact-parent-source",describe(oldSource).sha256===derivation.parent.sha256);
 need("exact-current-source",same(describe(newSource),derivation.repaired));
 let forward=oldSource;
 for(const [i,op] of derivation.operations.entries()){need("edit-count-"+i,forward.split(op.before).length-1===op.count);need("edit-before-"+i,same(describe(forward),op.input));forward=forward.split(op.before).join(op.after);need("edit-after-"+i,same(describe(forward),op.output));}
 need("exact-forward",forward===newSource);
 let reverse=newSource;for(const [i,op]of derivation.operations.slice().reverse().entries()){need("inverse-count-"+i,reverse.split(op.after).length-1===op.count);reverse=reverse.split(op.after).join(op.before);}
 need("exact-inverse",reverse===oldSource);
 const declarations=s=>[...s.matchAll(/^(?:private )?(theorem|def|structure) ([A-Za-z_][A-Za-z0-9_.]*)/gm)].map(m=>({kind:m[1],name:m[2],at:m.index}));
 const a=declarations(oldSource),b=declarations(newSource);
 need("same-declaration-names",same(a.map(x=>[x.kind,x.name]),b.map(x=>[x.kind,x.name])));
 const declarationResults=[];
 for(let i=0;i<a.length;i++){const x=oldSource.slice(a[i].at,a[i+1]?.at??oldSource.length),y=newSource.slice(b[i].at,b[i+1]?.at??newSource.length);if(a[i].kind==="theorem"){const p=x.indexOf(":= by"),q=y.indexOf(":= by");need("statement-"+a[i].name,p>=0&&q>=0&&x.slice(0,p)===y.slice(0,q));declarationResults.push({name:a[i].name,kind:"theorem_statement",...describe(x.slice(0,p))});}else{need("definition-"+a[i].name,x===y);declarationResults.push({name:a[i].name,kind:a[i].kind,...describe(x)});}}
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import "));
 need("exact-imports",same(imports(oldSource),imports(newSource))&&same(imports(newSource),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
 need("three-public-endpoints",endpoint.endpoint_count===3&&endpoint.endpoints.length===3&&same(endpoint.source,describe(newSource)));
 for(const [name,pin]of Object.entries(statements.statements)){need("public-statement-"+name,newSource.includes(pin.text.trimEnd()+" := by")||newSource.includes(pin.text.trimEnd()+" :=\n"));need("statement-pin-"+name,same(describe(pin.text),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));}
 need("inventory-source",inventory.source_sha256===describe(newSource).sha256&&inventory.source_bytes===describe(newSource).bytes);
 need("13-14-closure",inventory.accepted_import_module_count===13&&inventory.target_closure_module_count===14&&inventory.pending_import_module_count===0&&inventory.modules.length===13);
 for(let i=0;i<inventory.modules.length;i++){need("unchanged-import-row-"+i,same(originalInventory.modules[i],inventory.modules[i]));for(const key of ["module","source","source_sha256","source_bytes","object","object_sha256","object_bytes","direct_p196_imports"])need("import-field-"+i+"-"+key,same(originalInventory.modules[i][key],inventory.modules[i][key]));}
 need("genuine-failed-source",receipt.source_sha256===describe(oldSource).sha256&&failure.source_sha256===describe(oldSource).sha256&&failure.source_bytes===describe(oldSource).bytes);
 need("genuine-error",receipt.status==="COMPILER_ERROR"&&receipt.returncode===1&&failure.returncode===1&&failure.no_object===true&&same(failure.all_endpoints_rejected,endpoint.endpoints));
 need("failure-log-pin",receipt.compiler_log_sha256===describe(log).sha256&&failure.compiler_log_sha256===describe(log).sha256);
 need("three-observed-errors",(log.match(/: error:/g)||[]).length===3&&log.includes("some c = some c")&&log.includes("case pos")&&log.includes("case neg"));
 need("rejected-compiler-recovery",log.includes("sorryAx")&&failure.printed_sorryAx_is_failure_evidence===true);
 need("34-original-protections",Object.keys(receipt.protected_inputs_before).length===34&&same(receipt.protected_inputs_before,receipt.protected_inputs_after)&&receipt.protected_inputs_unchanged===true);
 need("closed-original",failure.original_log_requests===1&&failure.decoder_invocations===1&&failure.original_artifact_reads===0&&failure.original_intake_closed===true);
 need("same-resources",receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&oldSource.includes("set_option maxHeartbeats 4000000")&&newSource.includes("set_option maxHeartbeats 4000000"));
 need("no-new-admission",!newSource.match(/\b(sorry|admit|axiom)\b/));
 need("exact-dependent-branch",newSource.includes("refine ⟨c, rfl, ?_⟩\n            simp only [hc] at h"));
 need("pointwise-no-carry",newSource.includes("apply foldPrefix_congr\n    intro i _hi\n    simp only [nextColumns, hc, ite_true]"));
 need("pointwise-carry",newSource.includes("apply foldPrefix_congr\n    intro i _hi\n    simp only [nextColumns, hc, ite_false]"));
 for(const entry of api.entries)need("exact-api-"+entry.term,entry.excerpt.startsWith(entry.term)&&entry.pin.sha256.length===64);
 return {schema:"p196-native-successor-normalization-elaboration-repair-source-checks-v1",status:"PASS_METADATA_SOURCE_CHECKS_ONLY",check_count:checks.length,checks,declaration_results:declarationResults,source:describe(newSource),endpoint_count:3,accepted_imports:13,target_closure:14,exact_operations:3,exact_substitutions:3,subject_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0};
}
