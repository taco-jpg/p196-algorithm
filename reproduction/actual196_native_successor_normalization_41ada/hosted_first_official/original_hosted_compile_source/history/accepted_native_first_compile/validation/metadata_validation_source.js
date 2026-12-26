function validateNativeSuccessorPreparation(Z,H){
 const checks=[],check=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);},canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b,l)=>check(canon(a)===canon(b),l),pin=p=>Z.rawNew[p]!==undefined?H.describe(Z.rawNew[p]):Z.aliases[p];
 eq(H.describe(Z.sourceText),Z.sourcePin,"Exact unchanged reviewed target source");
 check(Z.sourcePin.bytes===13859&&Z.module==="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization","Exact current target identity");
 for(const[k,v]of Object.entries(Z.sourceApiRequired))eq(Z.source_peer.value[k],v,"Exact genuine source/API selector "+k);
 check(Object.keys(Z.sourceApiRequired).length===35&&Z.source_peer.value.status==="PASS_NATIVE_SUCCESSOR_NORMALIZATION_SOURCE_API","All thirty-five genuine source/API fields");
 check(Z.root_adoption.value.all_checks_pass===true&&Z.root_adoption.value.source_commit===Z.source_commit&&Z.root_adoption.value.peer_sha256===Z.source_peer.pin.sha256,"Actual Root source/API adoption");
 const inv=Z.inventory,baseInv=Z.parentBase["compile_source/harness/import_inventory.json"],byName=Object.fromEntries(inv.modules.map(x=>[x.module,x])),pending=[...inv.direct_p196_imports],reached=new Set();
 eq(inv.modules,Z.sourceInventory.modules,"Exact unchanged source-inventory module rows");
 for(const r of inv.modules)eq(r,baseInv.modules.find(x=>x.module===r.module),"Exact accepted parent row "+r.module);
 eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"],"Only accepted Core direct import");
 while(pending.length){const n=pending.pop();if(reached.has(n))continue;check(!!byName[n],"Complete accepted closure node "+n);reached.add(n);pending.push(...byName[n].direct_p196_imports);}
 check(inv.modules.length===13&&new Set(inv.modules.map(x=>x.module)).size===13&&reached.size===13&&inv.accepted_dependency_modules===13&&inv.prospective_total_module_closure===14,"Exact thirteen accepted imports and fourteen-module closure");
 check(![...reached].some(n=>/PrefixAcceptance|Edge|Seed196Constructor|NativeSuccessorNormalization/.test(n)),"No pending continuation or Constructor imports");
 eq(inv.source_path_aliases,[],"No path aliases required for the Core closure");
 const pairs=inv.modules.flatMap(r=>["source","object"].map(role=>({path:"/workspace/scratch/41adaf5a294f/"+r[role],sha256:r[role+"_sha256"],bytes:r[role+"_bytes"]})));
 eq(Z.importReceipt.protected_files,pairs,"Exactly twenty-six unchanged source/object protections");
 const req=Z.requirements,ds=req.destinations,cs=req.contents,old=Z.parentBase["requirements.json"];
 check(ds.length===33&&new Set(ds.map(x=>x.path)).size===33&&Object.keys(cs).length===33,"Exactly thirty-three destination records and payloads");
 for(const r of ds.slice(0,28)){const o=old.destinations.find(x=>x.path===r.path);eq(r,o,"Unchanged selected original destination "+r.path);eq(cs[r.content_key],old.contents[r.content_key],"Unchanged selected original locator "+r.path);}
 for(const[d,p]of Z.evidencePaths){const r=ds.find(x=>x.path===req.workspace_root+"/"+Z.runtime+"/"+d),v=pin(p);check(!!r&&r.sha256===v.sha256&&r.bytes===v.bytes&&cs[r.content_key].blob===v.git_blob,"Exact target evidence "+p);}
 for(const r of ds){const c=cs[r.content_key];check(!!c&&r.sha256===r.content_key&&c.sha256===r.sha256&&c.bytes===r.bytes,"Consistent exact content descriptor "+r.path);}
 eq(Z.inputs.protected_files,ds.map(({path,sha256,bytes})=>({path,sha256,bytes})),"All declared restoration rows protected by compiler");
 check(req.required_paths===33&&req.distinct_payloads===33&&req.required_bytes===ds.reduce((a,r)=>a+r.bytes,0)&&req.unique_bytes===Object.values(cs).reduce((a,r)=>a+r.bytes,0),"Exact input count and byte totals");
 check(!ds.some(x=>x.path.endsWith("/NativeSuccessorNormalization.lean")||x.path.endsWith("/NativeSuccessorNormalization.olean")),"Current target absent before fresh installation");
 eq(req.artifacts,old.artifacts,"Only original runtime and common accepted-object artifacts");
 eq(req.runtime,old.runtime,"Unchanged exact compiler/checker runtime");
 eq(Z.plan.runtime,Z.parentBase["plan.json"].runtime,"Unchanged hosted runtime pins");
 const rows=Object.values(cs).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq(rows,Z.checkoutEntries,"Every selected Git payload is in checkout");check(rows.length===18&&H.treeId(rows)===Z.checkoutTree&&Z.checkoutIndex.git_tree===Z.checkoutTree,"Exact eighteen-entry immutable tree");
 check(Z.checkoutIndex.total_payload_bytes===rows.reduce((a,r)=>a+r.bytes,0)&&Z.checkoutIndex.maximum_payload_bytes===Math.max(...rows.map(x=>x.bytes)),"Exact selected checkout total and maximum");
 eq(Z.checkoutIndex.origin_requirements,{sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes},"Checkout index binds current requirements");
 eq(Z.checkoutContract.checkout.index,{path:"checkout_payload_index.json",...pin("checkout_payload_index.json")},"Checkout transport exact current index descriptor");
 check(Z.checkoutContract.checkout.unique_payloads===18&&Z.checkoutContract.checkout.git_tree===Z.checkoutTree&&Z.checkoutContract.current_records.destinations===33,"Transport boundary matches selected input set");
 for(const[k,p]of Object.entries(Z.namedPlanFiles))eq(Z.plan[k],pin(p).sha256,"Hosted plan named pin "+k+" -> "+p);
 eq(Z.plan.stdout_diagnostic.sha256,pin("print_retained_diagnostics.py").sha256,"Exact producer pin");
 for(const r of Z.plan.compile_source_files){const v=pin("compile_source/"+r.path);check(v.sha256===r.sha256&&v.bytes===r.bytes,"Exact copied compile-source file "+r.path);}
 check(Z.plan.compile_source_files.length===7,"Exactly seven compile preparation records");
 for(const[k,p]of Object.entries({source_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))eq(Z.contract[k],pin(p).sha256,"Compile contract named pin "+k);
 eq(Z.acceptanceContracts.source_api.required_fields,Z.sourceApiRequired,"All actual independent peer fields enforced");
 eq(Z.acceptanceContracts.source_api.actual_review,Z.binding.source_api_review,"Identical review descriptors in both guards");
 check(Z.inputs.import_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&Z.inputs.requirements_sha256===pin("requirements.json").sha256,"Exact harness metadata dependencies");
 check(Z.binding.runtime_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&Z.binding.accepted_import_receipt_sha256===pin("accepted_imports.json").sha256,"Exact accepted-dependency metadata pins");
 const co=Z.rawNew["run_first_compile.py"],ro=Z.rawNew["restore_inputs.py"],gu=Z.rawNew["require_actual_dependencies.py"],ins=Z.rawNew["install_new_source.py"],ha=Z.rawNew["compile_source/harness/compile_new_module.py"],wf=Z.rawNew["workflow.yml.draft"];
 const constant=(s,k)=>{const m=s.match(new RegExp("^"+k+"\\s*=\\s*(?:'([^']*)'|([0-9]+))","m"));return m?m[1]??Number(m[2]):undefined;};
 for(const[k,p]of Object.entries({REQUIREMENTS_SHA:"requirements.json",ORIGINAL_REQUIREMENTS_SHA:"requirements.json",CHECKOUT_INDEX_SHA:"checkout_payload_index.json",DOWNLOADER_SHA:"helpers/download_bootstrap_artifacts.py",RUNTIME_RESTORER_SHA:"helpers/restore_runtime_portable.py"}))eq(constant(ro,k),pin(p).sha256,"Restorer named-file constant "+k);
 eq(constant(ro,"CHECKOUT_INDEX_BYTES"),pin("checkout_payload_index.json").bytes,"Restorer exact index byte size");eq(constant(ro,"CHECKOUT_TREE"),Z.checkoutTree,"Restorer exact tree");
 check(ro.split(String(Z.checkoutIndex.maximum_payload_bytes)).length-1===4&&ro.includes("== "+Z.checkoutIndex.total_payload_bytes+" and"),"All four checkout read bounds and total use actual selected payload sizes");
 eq(constant(co,"PLAN_SHA"),pin("plan.json").sha256,"Coordinator current plan");
 check(co.split("plan['source_sha256'], 13859").length-1===2&&gu.split("== 13859").length-1===2,"Both postcompile and dependency byte guards use 13859");
 check(co.includes("PROTECTED_COUNT = int('33')")&&co.includes("len(parent_inventory['files']) == 30"),"Exact coordinator protections and source packet size");
 check(ins.includes(Z.source_commit)&&ins.includes(Z.sourcePin.sha256)&&ins.includes(pin("compile_source/first_compile_contract.json").sha256)&&ins.includes(Z.source_peer.value.status),"Installer exact current source/API/contract");
 check(ha.includes(pin("accepted_imports.json").sha256)&&ha.includes(pin("compile_source/harness/execution_inputs.json").sha256),"Compiler harness exact input pins");
 check(gu.includes("'"+Z.sourceInventory.schema+"'")&&gu.includes("source_inventory['pending_import_module_count'] == 0")&&gu.includes("len(aliases) == 0"),"Current source schema, no pending module and no aliases");
 const ep=co.match(/plan\['endpoints'\] == (\[[^\n]+\])/);check(!!ep,"Actual endpoint literal selector present");eq(JSON.parse(ep[1].replace(/'/g,'"')),Z.endpoints,"Exactly the three qualified current endpoints");
 for(const[p,v]of [["plan",Z.plan],["contract",Z.contract],["endpoints",Z.endpointPlan]]){eq(v.endpoints,Z.endpoints,"Exact endpoint order "+p);check(v.endpoint_count===3,"Three endpoint count "+p);}
 check(co.split("['endpoint_count'] == 3").length-1===2,"Both coordinator endpoint-count gates use three");
 check(Z.plan.accepted_dependencies===13&&Z.plan.target_closure===14&&Z.plan.protected_paths===33&&Z.plan.prospective_compile_protection_entries===34,"Exact current target scope and additive source protection");
 check(Z.parentInventory.commit===Z.source_commit&&Z.parentInventory.prefix===Z.source_prefix&&Z.parentInventory.files.length===30,"Exact thirty-file original source packet");
 for(const r of Z.parentInventory.files)eq(r,{path:r.path,...Z.sourceExpectedFiles[r.path]},"Original mathematical source file "+r.path);
 for(const[k,v]of Object.entries({first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,hosted_target_compile_limit:1}))eq(Z.plan[k],v,"Unchanged strict resource bound "+k);
 check(Z.plan.compiler_command[2]===Z.runtime+"/harness/compile_new_module.py"&&Z.plan.compiler_command[3]===Z.module,"Exact new target helper command");
 eq(Z.contract.compiler_timeout_seconds,60,"Same compile timeout");eq(Z.contract.address_space_limit_bytes,8589934592,"Same virtual-memory bound");
 function blocks(s){const o={};const re=/^(?:def|class) ([A-Za-z0-9_]+)[^\n]*\n/gm;let m;while((m=re.exec(s))){let end=s.length;const next=/^\S[^\n]*$/gm;next.lastIndex=re.lastIndex;let n;while((n=next.exec(s))){if(!n[0].startsWith("#")){end=n.index;break;}}o[m[1]]=s.slice(m.index,end);}return o;}
 const unchanged=[],changed=[];
 for(const[p,d]of Object.entries(Z.derivations)){
  let s=Z.parentRaw[p];for(const op of d.operations){check(s.split(op.before).length-1===op.count,"Forward edit count "+p+" "+op.reason);s=s.split(op.before).join(op.after);}eq(s,Z.rawNew[p],"Exact forward "+p);
  for(const op of [...d.operations].reverse())for(const at of [...op.offsets_after].reverse()){check(s.slice(at,at+op.after.length)===op.after,"Inverse exact span "+p+" "+op.reason);s=s.slice(0,at)+op.before+s.slice(at+op.after.length);}eq(s,Z.parentRaw[p],"Exact inverse "+p);
  eq(d.parent,H.describe(Z.parentRaw[p]),"Exact derivative parent pin "+p);eq(d.current,pin(p),"Exact derivative current pin "+p);
  const a=blocks(Z.parentRaw[p]),b=blocks(Z.rawNew[p]);for(const[n,s]of Object.entries(a)){const row={path:p,name:n,parent:H.describe(s),current:b[n]===undefined?null:H.describe(b[n])};(s===b[n]?unchanged:changed).push(row);}
 }
 check(Object.keys(Z.derivations).length===7,"Exactly seven bounded operational derivatives");
 const docs={plan:Z.plan,contract:Z.contract,inputs:Z.inputs,inventory:Z.inventory,requirements:Z.requirements,binding:Z.binding,contracts:Z.acceptanceContracts,source_review:Z.source_peer.value,source_inventory:Z.sourceInventory,import_receipt:Z.importReceipt},selectors=[];
 for(const p of Object.keys(Z.derivations)){const seen=new Set();for(const m of Z.rawNew[p].matchAll(/(?<![A-Za-z0-9_])(plan|contract|inputs|inventory|requirements|binding|contracts|source_review|source_inventory|import_receipt)\['([A-Za-z0-9_]+)'\]/g)){const k=m[1]+"."+m[2];if(seen.has(k))continue;seen.add(k);check(Object.hasOwn(docs[m[1]],m[2]),"Actual named JSON selector "+p+" "+k);selectors.push({source:p,document:m[1],selector:m[2]});}}
 const dictionary=co.match(/    bindings = \{([\s\S]*?)\}\n    for key, value in bindings.items\(\):/);check(!!dictionary,"Dispatch hash dictionary found");
 const hashes=[...dictionary[1].matchAll(/'([a-z0-9_]+)'\s*:/g)].map(m=>m[1]),direct=[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])dispatch\['([^']+)'\]/g)].map(m=>m[1]))];
 check(hashes.length===19&&new Set(hashes).size===19&&hashes.every(k=>k.endsWith("_sha256")),"All nineteen actual dispatch hash selectors");
 eq(direct,["independent_review_sha256","schema","mode","expected_parent"],"All four direct dispatch consumers");
 for(const p of Object.keys(Z.derivations))for(const word of ["Seed196Constructor","native_seed196_constructor","native-seed196-constructor","NATIVE_SEED196_CONSTRUCTOR","constructor196_","PrefixAcceptanceContinuation"])check(!Z.rawNew[p].includes(word),"No inherited target symbol "+p+" "+word);
 check(wf.includes(Z.branch)&&wf.includes(Z.prefix)&&wf.includes(Z.runtime)&&wf.includes("contents: read\n  actions: read")&&!wf.includes("contents: write"),"Exact new workflow paths and unchanged permissions");
 const stdout=JSON.parse(Z.rawNew["stdout_export_contract.json"]),producer=Z.rawNew["print_retained_diagnostics.py"];
 eq(stdout.producer,{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")},"Stdout contract exact current producer descriptor");
 const selections=[...producer.matchAll(/^        \('([^']+)', ([^,\n]+), ([^)]+)\),$/gm)].map(m=>({role:m[1],path_expression:m[2],owned_root_expression:m[3]}));
 eq(stdout.ordered_roles,selections,"All exact ordered producer role/path/root expressions");
 check(selections.length===23&&stdout.role_count===23&&Z.plan.stdout_diagnostic.fixed_paths===23,"Twenty-three exact owned stdout roles");
 check(stdout.maximum_file_bytes===4194304&&stdout.maximum_total_bytes===16777216&&stdout.chunk_bytes===3072&&producer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024")&&producer.includes("MAX_TOTAL_BYTES = 16 * 1024 * 1024")&&producer.includes("CHUNK_BYTES = 3072"),"Unchanged producer raw byte and frame bounds");
 check(stdout.input_schema===Z.plan.stdout_diagnostic.schema&&producer.includes("'"+stdout.input_schema+"'"),"Exact new producer protocol schema");
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_original_log","decoder_source"])check(stdout[k]===null,"Unbound stdout/decoder role "+k);
 const a=blocks(Z.parentRaw["run_first_compile.py"]),b=blocks(co);for(const n of ["api","sanitized_environment","child"])eq(b[n],a[n],"Unchanged HTTP/error and resource helper "+n);
 check(co.includes("not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists()")&&co.includes("env.get('GITHUB_RUN_ATTEMPT') == '1'"),"Fresh roots and first original attempt required");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256","owned_stdout_decoder"])check(Z.plan[k]===null,"Future actual field remains null "+k);
 for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])check(Z.plan[k]===0,"No old proof/query invocations "+k);
 check(Z.plan.execution_authorized===false&&Z.source_peer.value.target_compiled===false,"No execution or target verification claimed");
 check(co.includes("'accepted_dependencies': 13")&&!co.includes("'accepted_dependencies': 30"),"Emitted compiled-only report uses thirteen accepted imports");
 check(Z.requirements.status==="BOUND_EXACT_ACCEPTED_CORE_INPUTS"&&Z.rawNew["restore_inputs.py"].includes("requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"),"Actual consumed restoration status matches the exact current requirements");
 check(co.includes("P196.FoldedDFAMonitor.FinitePrefixCertificate.Core")&&!co.includes("P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"), 'Every installed-closure direct-import gate matches the actual Core import');
 return {schema:"p196-native-successor-first-compile-source-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:checks.length,all_checks_pass:true,check_records:checks,dispatch_hash_selectors:hashes,direct_dispatch_selectors:direct,literal_review_selectors:[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])review\['([^']+)'\]/g)].map(m=>m[1]))],named_json_consumers:selectors,unchanged_blocks:unchanged,changed_blocks:changed,source_only:true,subject_calls:0,compiler_calls:0,proof_calls:0,restoration_calls:0,original_log_reads:0,archive_reads:0};
}