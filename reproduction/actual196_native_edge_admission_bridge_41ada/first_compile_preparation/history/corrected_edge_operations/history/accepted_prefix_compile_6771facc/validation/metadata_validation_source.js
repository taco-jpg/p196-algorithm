function validatePrefixBooleanRepair(O,N,X,H){
 const records=[],check=(ok,label)=>{records.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const eq=(a,b,label)=>check(canonical(a)===canonical(b),label),pin=p=>O.rawNew[p]!==undefined?H.describe(O.rawNew[p]):O.aliases[p];
 eq(H.describe(O.source),O.sourcePin,"Exact repaired Lean identity");
 check(O.sourcePin.bytes===17533&&O.source===N.source.replace("  rw [Std.Sat.CNF.eval_append, hold, hnew]\n","  rw [Std.Sat.CNF.eval_append, hold, hnew]\n  rfl\n"),"Exactly one final six-byte rfl addition");
 check(O.parent==="ba8f182a08fd0aa69b93858c48cc157249fbb03c"&&O.source_commit===X.publication.commit,"Changed-source operations follow actual original activation");
 for(const[k,v]of Object.entries(O.sourceApiRequired))eq(O.sourcePeer.value[k],v,"Genuine repair source/API selector "+k);
 check(O.sourcePeer.value.status==="PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_BOOLEAN_REDUCTION_REPAIR_SOURCE_API"&&Object.keys(O.sourceApiRequired).length===39,"Repair-specific complete source/API verdict");
 eq(O.inventory.modules,N.inventory.modules,"All thirty accepted runtime import rows unchanged");
 eq(JSON.parse(O.rawNew["reference/accepted_source_inventory.json"]).modules,JSON.parse(N.rawNew["reference/accepted_source_inventory.json"]).modules,"All thirty accepted source import rows unchanged");
 eq(O.inventory.source_path_aliases,N.inventory.source_path_aliases,"Both canonical aliases unchanged");
 eq(O.importReceipt.protected_files,N.importReceipt.protected_files,"All sixty accepted source/object protection rows unchanged");
 const byName=Object.fromEntries(O.inventory.modules.map(x=>[x.module,x])),reach=new Set(),todo=[...O.inventory.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(reach.has(n))continue;check(!!byName[n],"Accepted closure node "+n);reach.add(n);todo.push(...byName[n].direct_p196_imports);}
 check(reach.size===30&&!reach.has(O.module)&&!Array.from(reach).some(x=>x.endsWith(".Seed196Constructor")),"Exactly thirty imports, no Constructor dependency");
 check(O.inventory.prospective_total_module_closure===31&&O.endpointPlan.complete_closure_count===31,"Target closure remains thirty-one");
 const ds=O.requirements.destinations,cs=O.requirements.contents,old=N.requirements;
 check(ds.length===71&&new Set(ds.map(x=>x.path)).size===71&&Object.keys(cs).length===71,"Exactly seventy-one paths and payloads");
 const replacements=new Set(O.evidencePaths.slice(0,2).concat([O.evidencePaths[4]]).map(([p])=>O.requirements.workspace_root+"/"+O.runtime+"/"+p));
 let unchanged=0;for(const row of old.destinations)if(!replacements.has(row.path)){const current=ds.find(x=>x.path===row.path);eq(current,row,"Unchanged original destination "+row.path);eq(cs[current.content_key],old.contents[row.content_key],"Unchanged original content "+row.path);unchanged++;}
 check(unchanged===64,"Exactly sixty-four unchanged original records");
 for(const row of ds){const item=cs[row.content_key];check(!!item,"Complete destination locator "+row.path);check(row.sha256===row.content_key&&row.sha256===item.sha256&&row.bytes===item.bytes,"Exact destination content identity "+row.path);}
 for(const[d,p]of O.evidencePaths){const path=O.requirements.workspace_root+"/"+O.runtime+"/"+d,r=ds.find(x=>x.path===path),q=pin(p);check(!!r&&r.sha256===q.sha256&&r.bytes===q.bytes&&cs[r.content_key].blob===q.git_blob,"Exact protected evidence "+p);}
 eq(O.requirements.artifacts,N.requirements.artifacts,"Only unchanged original runtime and common artifacts");
 eq(O.requirements.runtime,N.requirements.runtime,"Unchanged runtime compiler/checker manifest");
 eq(O.plan.runtime,N.plan.runtime,"Unchanged hosted runtime identity");
 check(O.requirements.required_paths===71&&O.requirements.distinct_payloads===71&&O.requirements.required_bytes===ds.reduce((a,r)=>a+r.bytes,0)&&O.requirements.unique_bytes===Object.values(cs).reduce((a,r)=>a+r.bytes,0),"All requirement counts and byte totals exact");
 eq(O.inputs.protected_files,ds.map(({path,sha256,bytes})=>({path,sha256,bytes})),"Execution inputs exactly cover restoration");
 check(!ds.some(x=>x.path.endsWith("/PrefixAcceptanceContinuation.lean")||x.path.endsWith("/PrefixAcceptanceContinuation.olean")),"Current target source/object excluded from old-input restoration");
 const gitRows=Object.values(cs).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq(gitRows,O.checkoutEntries,"Exact checkout entries cover all Git locators");
 check(gitRows.length===41&&H.treeId(gitRows)===O.checkoutTree&&O.checkoutIndex.git_tree===O.checkoutTree,"Forty-one-payload immutable tree");
 check(O.checkoutIndex.total_payload_bytes===gitRows.reduce((a,r)=>a+r.bytes,0)&&O.checkoutIndex.maximum_payload_bytes===Math.max(...gitRows.map(r=>r.bytes)),"Exact checkout byte budget");
 const rawByBlob=Object.fromEntries(Object.entries(O.rawNew).map(([p,s])=>[H.describe(s).git_blob,[p,s]]));
 for(const r of gitRows){const q=rawByBlob[r.git_blob];if(q)eq(H.describe(q[1]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},"New retained checkout payload "+q[0]);else check(N.checkoutEntries.some(x=>canonical(x)===canonical(r)),"Inherited immutable payload "+r.sha256);}
 eq(O.checkoutIndex.origin_requirements,{sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes},"Index names exact current requirements");
 eq(O.checkoutContract.checkout.index,{path:"checkout_payload_index.json",...pin("checkout_payload_index.json")},"Checkout contract exact index descriptor");
 check(O.checkoutContract.checkout.git_tree===O.checkoutTree&&O.checkoutContract.current_records.destinations===71&&O.checkoutContract.current_records.target_evidence_rows===9,"Current checkout contract matches complete input boundary");
 for(const[k,p]of Object.entries(O.namedPlanFiles))eq(O.plan[k],pin(p).sha256,"Plan named-file digest "+k+" -> "+p);
 check(O.plan.stdout_diagnostic.sha256===pin("print_retained_diagnostics.py").sha256,"Plan binds unchanged diagnostic producer");
 for(const row of O.plan.compile_source_files)eq({sha256:row.sha256,bytes:row.bytes},{sha256:pin("compile_source/"+row.path).sha256,bytes:pin("compile_source/"+row.path).bytes},"Copied compile file "+row.path);
 check(O.plan.compile_source_files.length===7,"Exactly seven new compile source files");
 const cp={source_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json",original_failure_contract_sha256:"original_failure_contract.json"};
 for(const[k,p]of Object.entries(cp))eq(O.contract[k],pin(p).sha256,"Compile contract named file "+k);
 eq(O.acceptanceContracts.source_api.required_fields,O.sourceApiRequired,"Dependency contract checks all genuine peer selectors");
 eq(O.acceptanceContracts.source_api.actual_review,O.binding.source_api_review,"Identical dependency/acceptance review descriptors");
 check(O.inputs.import_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&O.inputs.requirements_sha256===pin("requirements.json").sha256,"Input document named pins");
 check(O.binding.runtime_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&O.binding.accepted_import_receipt_sha256===pin("accepted_imports.json").sha256&&O.binding.original_source_inventory_sha256===pin("reference/accepted_source_inventory.json").sha256,"Binding current inventory and accepted receipt pins");
 const ro=O.rawNew["restore_inputs.py"],co=O.rawNew["run_first_compile.py"],ins=O.rawNew["install_new_source.py"],ha=O.rawNew["compile_source/harness/compile_new_module.py"],gu=O.rawNew["require_actual_dependencies.py"];
 const constant=(s,k)=>{const m=s.match(new RegExp("^"+k+"\\s*=\\s*(?:'([^']*)'|([0-9]+))","m"));return m?m[1]??Number(m[2]):undefined;};
 for(const[k,p]of Object.entries({REQUIREMENTS_SHA:"requirements.json",ORIGINAL_REQUIREMENTS_SHA:"requirements.json",CHECKOUT_INDEX_SHA:"checkout_payload_index.json",DOWNLOADER_SHA:"helpers/download_bootstrap_artifacts.py",RUNTIME_RESTORER_SHA:"helpers/restore_runtime_portable.py"}))eq(constant(ro,k),pin(p).sha256,"Restorer named constant "+k);
 eq(constant(ro,"CHECKOUT_INDEX_BYTES"),pin("checkout_payload_index.json").bytes,"Restorer exact index byte length");
 eq(constant(ro,"CHECKOUT_TREE"),O.checkoutTree,"Restorer exact payload tree");
 check(ro.includes("== "+O.checkoutIndex.total_payload_bytes+" and")&&ro.includes("len(index['entries']) == 41")&&ro.includes("index['entry_count'] == 41"),"Restorer exact payload count/total guards");
 eq(constant(co,"PLAN_SHA"),pin("plan.json").sha256,"Coordinator exact plan constant");
 check(co.split("plan['source_sha256'], 17533").length-1===2,"Both postcompile source checks use 17533 bytes");
 check(gu.split("== 17533").length-1===2,"Both dependency source checks use 17533 bytes");
 check(co.includes("PROTECTED_COUNT = int('71')")&&co.includes("len(parent_inventory['files']) == 59"),"Coordinator current input and source counts");
 check(ins.includes(O.source_commit)&&ins.includes(O.sourcePin.sha256)&&ins.includes(pin("compile_source/first_compile_contract.json").sha256)&&ins.includes(O.sourcePeer.value.status),"Installer exact changed source and repair review");
 check(ha.includes(pin("accepted_imports.json").sha256)&&ha.includes(pin("compile_source/harness/execution_inputs.json").sha256)&&ha.includes("len(rows)!=71"),"Harness exact accepted inputs and expanded protection map");
 check(O.parentPreparationInventory.commit===O.source_commit&&O.parentPreparationInventory.prefix===O.source_prefix&&O.parentPreparationInventory.files.length===59,"Entire repaired mathematical source packet retained");
 for(const r of O.parentPreparationInventory.files){const match=X.expectedFiles[r.path]===undefined?undefined:{path:r.path,...X.expectedFiles[r.path]};eq(r,match,"Exact repaired source packet row "+r.path);}
 const ep=co.match(/plan\['endpoints'\] == (\[[^\n]+\])/);check(!!ep,"Literal endpoint selector exists");eq(JSON.parse(ep[1].replace(/'/g,'"')),O.endpoints,"All four current literal endpoint names");
 for(const[p,e]of [["plan",O.plan],["contract",O.contract],["endpoint",O.endpointPlan]]){eq(e.endpoints,N.endpoints,"Unchanged ordered public endpoints "+p);check(e.endpoint_count===4,"Exact four endpoint count "+p);}
 check(O.plan.accepted_dependencies===30&&O.plan.target_closure===31&&O.plan.protected_paths===71&&O.plan.prospective_compile_protection_entries===72,"Exact compile closure and before-after boundary");
 for(const[k,w]of Object.entries({first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,hosted_target_compile_limit:1}))eq(O.plan[k],w,"Unchanged strict compiler bound "+k);
 eq(O.plan.compiler_command,N.plan.compiler_command,"Exact unchanged compiler-helper command");
 const fc=O.original_failure_contract,f=X.failure.value.verification,r=X.failure.value.receipt;
 check(fc.original_source_commit===O.parent&&fc.changed_source_commit===O.source_commit&&fc.changed_source_sha256===O.sourcePin.sha256&&fc.original_source_sha256===N.sourcePin.sha256&&fc.changed_source_sha256!==fc.original_source_sha256,"Exact distinct original/changed source lineage");
 for(const[role,row]of Object.entries(fc.files)){const p=pin(row.path);check(p.sha256===row.sha256&&p.bytes===row.bytes,"Pinned original failure role "+role);}
 eq(JSON.parse(O.rawNew[fc.files.failure.path]),f,"Original failure verification exact");
 eq(JSON.parse(O.rawNew[fc.files.receipt.path]),r,"Original strict failure receipt exact");
 check(f.status==="GENUINE_COMPILER_ERROR_NO_ACCEPTED_TARGET_OBJECT"&&f.compiler_exit_code===1&&f.error_count===1&&f.successful_object===false&&f.accepted_endpoints===0&&f.partial_printed_sorryAx_rejected===true,"Original failed endpoint prints rejected");
 check(f.original_log_requests===1&&f.decoder_invocations===1&&f.original_intake_closed===true&&f.original_artifact_reads===0,"Original acquisition/decode closed once; archive unread");
 check(r.status==="COMPILER_ERROR"&&r.returncode===1&&!Object.hasOwn(r,"object_sha256")&&r.official_replay===false&&r.old_import_build===false,"Actual original receipt has no accepted object or replay");
 const priorInputs=JSON.parse(O.rawNew[fc.files.execution_inputs.path]),priorReq=JSON.parse(O.rawNew[fc.files.requirements.path]),priorInv=JSON.parse(O.rawNew[fc.files.import_inventory.path]),priorPlan=JSON.parse(O.rawNew[fc.files.plan.path]);
 eq(priorInputs,N.inputs,"Original execution inputs preserved");
 eq(priorReq,N.requirements,"Original requirements preserved");
 eq(priorInv,N.inventory,"Original thirty-row inventory preserved");
 eq(priorPlan,N.plan,"Original plan preserved");
 const before=Object.fromEntries(priorInputs.protected_files.map(x=>[x.path,x.sha256]));before["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+O.module.replace(/\./g,"/")+".lean"]=N.sourcePin.sha256;
 eq(r.protected_inputs_before,before,"All original 68 before pins match");eq(r.protected_inputs_after,before,"All original 68 after pins match");
 check(Object.keys(before).length===68&&f.protected_inputs===68&&r.protected_inputs_unchanged===true,"Original complete protection count and result");
 eq(r.command,fc.original_command,"Original compiler command retained");
 check(r.compiler_log_sha256===fc.files.compiler_log.sha256&&r.harness_sha256===fc.original_harness_sha256&&r.timeout_seconds===60&&r.virtual_memory_limit_bytes===8589934592,"Actual original log/harness/resources matched");
 const fx=O.failureGuard.source;
 check(co.includes(fx)&&co.indexOf("    original_failure = require_original_failure")<co.indexOf("    workspace, parent_inventory, provenance = context")&&co.indexOf("    original_failure = require_original_failure")<co.indexOf("    state['phase'] = 'EXACT_INPUT_RESTORATION'"),"Retained original-failure gate precedes provider context and restoration");
 const originalDocs={contract:fc,files:fc.files,failure:f,receipt:r,prior_inputs:priorInputs,prior_requirements:priorReq,prior_inventory:priorInv,prior_plan:priorPlan,plan:O.plan};
 const consumerRows=[];
 for(const m of fx.matchAll(/(?<![A-Za-z0-9_])(contract|files|failure|receipt|prior_inputs|prior_requirements|prior_inventory|prior_plan|plan)\['([A-Za-z0-9_]+)'\]/g)){check(Object.hasOwn(originalDocs[m[1]],m[2]),"Actual failure-schema selector "+m[1]+"."+m[2]);consumerRows.push({source:"run_first_compile.py/require_original_failure",document:m[1],selector:m[2]});}
 const docMap={plan:O.plan,contract:O.contract,inputs:O.inputs,inventory:O.inventory,requirements:O.requirements,binding:O.binding,contracts:O.acceptanceContracts,source_review:O.sourcePeer.value,source_inventory:JSON.parse(O.rawNew["reference/accepted_source_inventory.json"]),import_receipt:O.importReceipt};
 for(const p of Object.keys(O.derivations)){const s=p==="run_first_compile.py"?co.replace(fx,""):O.rawNew[p],seen=new Set();for(const m of s.matchAll(/(?<![A-Za-z0-9_])(plan|contract|inputs|inventory|requirements|binding|contracts|source_review|source_inventory|import_receipt)\['([A-Za-z0-9_]+)'\]/g)){const k=m[1]+"."+m[2];if(seen.has(k))continue;seen.add(k);check(Object.hasOwn(docMap[m[1]],m[2]),"Current named JSON selector "+p+" "+k);consumerRows.push({source:p,document:m[1],selector:m[2]});}}
 const block=co.match(/    bindings = \{([\s\S]*?)\}\n    for key, value in bindings.items\(\):/);check(!!block,"Source-derived dispatch dictionary exists");
 const hashes=[...block[1].matchAll(/'([a-z0-9_]+)'\s*:/g)].map(m=>m[1]),direct=[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])dispatch\['([^']+)'\]/g)].map(m=>m[1]))];
 check(hashes.length===20&&new Set(hashes).size===20&&hashes.includes("original_failure_contract_sha256"),"All twenty actual named dispatch hash consumers including failure contract");
 eq(direct,["independent_review_sha256","schema","mode","expected_parent"],"Exact directly indexed dispatch selectors");
 function blocks(s){const out={};const re=/^(?:def|class) ([A-Za-z0-9_]+)[^\n]*\n/gm;let m;while((m=re.exec(s))){let end=s.length;const next=/^\S[^\n]*$/gm;next.lastIndex=re.lastIndex;let n;while((n=next.exec(s))){if(!n[0].startsWith("#")){end=n.index;break;}}out[m[1]]=s.slice(m.index,end);}return out;}
 const unchangedBlocks=[],changedBlocks=[];
 function inverse(parent,current,d,path){
  let s=parent;const edits=[];
  for(const op of d.operations){check(s.split(op.before).length-1===op.count,"Forward replacement count "+path+" "+op.reason);const offsets=[];let at=0;while((at=s.indexOf(op.before,at))>=0){offsets.push(at);at+=op.before.length;}edits.push({...op,afterOffsets:offsets.map((v,i)=>v+i*(op.after.length-op.before.length))});s=s.split(op.before).join(op.after);}
  eq(s,current,"Exact forward source "+path);
  for(const op of [...edits].reverse())for(const at of [...op.afterOffsets].reverse()){check(s.slice(at,at+op.after.length)===op.after,"Inverse exact span "+path+" "+op.reason);s=s.slice(0,at)+op.before+s.slice(at+op.after.length);}
  eq(s,parent,"Exact inverse source "+path);
 }
 for(const[p,d]of Object.entries(O.derivations)){inverse(N.rawNew[p],O.rawNew[p],d,p);eq(d.parent,H.describe(N.rawNew[p]),"Derivative parent identity "+p);eq(d.current,H.describe(O.rawNew[p]),"Derivative current identity "+p);const bs=blocks(N.rawNew[p]),as=blocks(O.rawNew[p]);for(const[name,s]of Object.entries(bs)){const row={path:p,name,parent:H.describe(s),current:as[name]===undefined?null:H.describe(as[name])};(as[name]===s?unchangedBlocks:changedBlocks).push(row);}}
 inverse(O.failureGuard.parent,O.failureGuard.source,O.failureGuard,"adopted-original-failure-helper");
 check(Object.keys(O.derivations).length===5,"Exactly five operational program derivatives");
 for(const p of ["workflow.yml.draft","print_retained_diagnostics.py","stdout_export_contract.json"])eq(O.rawNew[p],N.rawNew[p],"Unchanged original workflow/producer/protocol "+p);
 const cb=blocks(co),pb=blocks(N.rawNew["run_first_compile.py"]);for(const n of ["api","provider_error_metadata","sanitized_environment","installed_closure"])if(n in pb)eq(cb[n],pb[n],"Unchanged security/provider boundary "+n);
 check(co.includes("not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists()")&&co.includes("env.get('GITHUB_RUN_ATTEMPT') == '1'"),"Fresh job roots and original first attempt still required");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256","owned_stdout_decoder"])check(O.plan[k]===null,"Actual future slot remains null "+k);
 check(O.activationHold.actual_root_acceptance.value===true&&O.activationHold.mathematical_import_dependency===false&&O.parentOperationsReview.value.constructor_compile_acceptance.constructor_external_compile_acceptance_gate_satisfied===true,"Actual prior Constructor condition already accepted without adding import");
 check(O.plan.execution_authorized===false&&O.plan.old_original_intake_closed===true&&O.plan.same_failed_source_retry_authorized===false,"No execution and no same-source/original-intake repeat authorized here");
 for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])check(O.plan[k]===0,"No old proof or query calls "+k);
 check(O.requirements.status === 'BOUND_EXACT_ACCEPTED_IMPORTS_AND_ORIGINAL_FAILURE' && O.rawNew['restore_inputs.py'].includes("requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS_AND_ORIGINAL_FAILURE'"), 'Consumed restoration status exactly matches unchanged requirements');
 return {schema:"p196-prefix-boolean-repair-compile-source-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:records.length,all_checks_pass:true,check_records:records,dispatch_hash_selectors:hashes,direct_dispatch_selectors:direct,literal_review_selectors:[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])review\['([^']+)'\]/g)].map(m=>m[1]))],named_json_consumers:consumerRows,unchanged_blocks:unchangedBlocks,changed_blocks:changedBlocks,subject_calls:0,compiler_calls:0,restoration_calls:0,proof_calls:0,original_log_reads:0,archive_reads:0,not_lean_verification:true};
}