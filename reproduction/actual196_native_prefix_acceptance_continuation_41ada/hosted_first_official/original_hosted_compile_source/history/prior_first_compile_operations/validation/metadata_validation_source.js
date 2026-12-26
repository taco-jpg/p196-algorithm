function validatePrefixPreparation(N,H){
 const checks=[],check=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const equal=(a,b,label)=>check(canonical(a)===canonical(b),label);
 const pin=p=>N.rawNew[p]!==undefined?H.describe(N.rawNew[p]):N.aliases[p];
 const programs=Object.keys(N.derivations);
 check(programs.length===7,"Exactly seven executable source derivatives");
 check(H.describe(N.source).sha256===N.sourcePin.sha256&&H.describe(N.source).bytes===17527,"Exact unchanged reviewed Lean bytes");
 for(const[k,v]of Object.entries(N.sourceApiRequired))equal(N.source_peer[k],v,"Genuine source/API selector "+k);
 check(Object.keys(N.sourceApiRequired).length===28,"All twenty-eight source/API fields");
 equal(N.inventory.modules,N.base["compile_source/harness/import_inventory.json"].modules,"All thirty original projected import rows unchanged");
 const originalSourceRows=JSON.parse(N.sourceRaw["import_inventory.json"]).modules;
 const unprojected=N.inventory.modules.map(row=>{const r={...row},a=N.inventory.source_path_aliases.find(x=>x.module===row.module);if(a){r.source=a.source_from;r.object=a.object_from;delete r.original_accepted_source_path;delete r.original_accepted_object_path;}return r;});
 equal(originalSourceRows,unprojected,"Exact original mathematical source rows after the two declared path aliases");
 equal(N.inventory.source_path_aliases,N.base["compile_source/harness/import_inventory.json"].source_path_aliases,"Both original canonical path aliases unchanged");
 check(N.inventory.modules.length===30&&new Set(N.inventory.modules.map(x=>x.module)).size===30,"Thirty unique accepted dependency modules");
 check(N.inventory.prospective_total_module_closure===31&&N.inventory.module===N.module,"One new target gives closure thirty-one");
 const byName=Object.fromEntries(N.inventory.modules.map(x=>[x.module,x])), reached=new Set(), todo=[...N.inventory.direct_p196_imports];
 while(todo.length){const name=todo.pop();if(reached.has(name))continue;check(!!byName[name],"Closed import node "+name);reached.add(name);todo.push(...byName[name].direct_p196_imports);}
 check(reached.size===30&&!reached.has(N.module)&&![...reached].some(n=>n.endsWith(".Seed196Constructor")),"Exact thirty-module closure; Constructor is not imported");
 const expectedPairs={};for(const row of N.inventory.modules){for(const role of ["source","object"]){const path="/workspace/scratch/41adaf5a294f/"+row[role];expectedPairs[path]={path,sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]};}}
 equal(Object.fromEntries(N.importReceipt.protected_files.map(x=>[x.path,x])),expectedPairs,"Exact sixty accepted pair protection rows");
 const currentD=N.requirements.destinations, currentC=N.requirements.contents, oldD=N.base["requirements.json"].destinations, oldC=N.base["requirements.json"].contents;
 check(currentD.length===67&&new Set(currentD.map(x=>x.path)).size===67&&Object.keys(currentC).length===67,"Exact sixty-seven requirements and distinct payloads");
 equal(currentD.slice(0,62),oldD.slice(0,62),"All sixty pair and two runtime-tool destinations unchanged");
 for(const row of currentD.slice(0,62))equal(currentC[row.content_key],oldC[row.content_key],"Original content descriptor "+row.content_key);
 equal(N.requirements.artifacts,N.base["requirements.json"].artifacts,"Only unchanged two original artifact descriptors");
 equal(N.requirements.runtime,N.plan.runtime,"Exact compiler and checker runtime pins");
 equal(N.plan.runtime,N.base["plan.json"].runtime,"Original runtime declaration unchanged");
 for(const row of currentD){const item=currentC[row.content_key];check(!!item,"Declared content "+row.content_key);check(item.sha256===row.sha256&&item.sha256===row.content_key&&item.bytes===row.bytes,"Exact content pin "+row.path);}
 equal(N.inputs.protected_files,currentD.map(({path,sha256,bytes})=>({path,sha256,bytes})),"Harness protections equal complete restoration map");
 check(!currentD.some(x=>x.path.endsWith("/PrefixAcceptanceContinuation.lean")||x.path.endsWith("/PrefixAcceptanceContinuation.olean")),"Fresh target source and object absent from restoration inputs");
 check(N.requirements.required_paths===67&&N.requirements.distinct_payloads===67&&N.requirements.accepted_dependencies===30&&N.requirements.target_closure===31,"Exact current requirements counts");
 check(N.requirements.required_bytes===currentD.reduce((n,x)=>n+x.bytes,0)&&N.requirements.unique_bytes===Object.values(currentC).reduce((n,x)=>n+x.bytes,0),"Exact total declared input bytes");
 const expectedEvidence=[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"]];
 for(const[d,p]of expectedEvidence){const row=currentD.find(x=>x.path==="/workspace/scratch/41adaf5a294f/"+N.runtime+"/"+d),v=pin(p);check(!!row&&row.sha256===v.sha256&&row.bytes===v.bytes,"Current protected evidence "+p);}
 const gitRows=Object.values(currentC).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 equal([...N.checkoutEntries].sort((a,b)=>a.sha256.localeCompare(b.sha256)),gitRows,"Every Git payload is in exact checkout index");
 check(gitRows.length===37&&N.checkoutIndex.entry_count===37&&N.checkoutTree===H.treeId(gitRows),"Exact thirty-seven-payload Git tree");
 check(N.checkoutIndex.total_payload_bytes===gitRows.reduce((n,x)=>n+x.bytes,0)&&N.checkoutIndex.maximum_payload_bytes===Math.max(...gitRows.map(x=>x.bytes)),"Exact checkout byte totals");
 check(N.checkoutIndex.origin_requirements.sha256===pin("requirements.json").sha256,"Checkout names exact current requirements");
 check(N.checkoutContract.checkout.index.sha256===pin("checkout_payload_index.json").sha256&&N.checkoutContract.checkout.index.bytes===pin("checkout_payload_index.json").bytes&&N.checkoutContract.checkout.git_tree===N.checkoutTree,"Exact checkout contract named pins");
 const paths={requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft",parent_source_inventory_sha256:"history/parent_source_inventory.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py"};
 for(const[k,p]of Object.entries(paths))check(N.plan[k]===pin(p).sha256,"Plan named-file digest "+k+" -> "+p);
 check(N.plan.stdout_diagnostic.sha256===pin("print_retained_diagnostics.py").sha256,"Plan names exact producer");
 for(const row of N.plan.compile_source_files){const p=pin("compile_source/"+row.path);check(!!p&&p.sha256===row.sha256&&p.bytes===row.bytes,"Copied compile source "+row.path);}
 check(N.plan.compile_source_files.length===7,"Exactly seven copied compile source records");
 const ro=N.rawNew["restore_inputs.py"],co=N.rawNew["run_first_compile.py"],guard=N.rawNew["require_actual_dependencies.py"],installer=N.rawNew["install_new_source.py"],harness=N.rawNew["compile_source/harness/compile_new_module.py"];
 const constant=(s,k)=>{const m=s.match(new RegExp("^"+k+"\\s*=\\s*(?:'([^']*)'|([0-9]+))","m"));return m?m[1]??Number(m[2]):undefined;};
 equal(constant(ro,"REQUIREMENTS_SHA"),pin("requirements.json").sha256,"Restorer REQUIREMENTS_SHA");
 equal(constant(ro,"ORIGINAL_REQUIREMENTS_SHA"),pin("requirements.json").sha256,"Restorer ORIGINAL_REQUIREMENTS_SHA");
 equal(constant(ro,"CHECKOUT_INDEX_SHA"),pin("checkout_payload_index.json").sha256,"Restorer CHECKOUT_INDEX_SHA");
 equal(constant(ro,"CHECKOUT_INDEX_BYTES"),pin("checkout_payload_index.json").bytes,"Restorer CHECKOUT_INDEX_BYTES");
 equal(constant(ro,"CHECKOUT_TREE"),N.checkoutTree,"Restorer CHECKOUT_TREE");
 equal(constant(ro,"DOWNLOADER_SHA"),pin("helpers/download_bootstrap_artifacts.py").sha256,"Restorer downloader source pin");
 equal(constant(ro,"RUNTIME_RESTORER_SHA"),pin("helpers/restore_runtime_portable.py").sha256,"Restorer runtime source pin");
 check(ro.includes("== "+N.checkoutIndex.total_payload_bytes+" and"),"Restorer exact checkout total guard");
 equal(constant(co,"PLAN_SHA"),pin("plan.json").sha256,"Coordinator exact hosted plan");
 check(co.split("plan['source_sha256'], 17527").length-1===2&&!co.includes("14359"),"Both postcompile 17527-byte checks");
 check(guard.split("== 17527").length-1===2&&!guard.includes("14359"),"Both dependency source-byte guards");
 check(co.includes("len(parent_inventory['files']) == 41")&&N.parentInventory.files.length===41,"All forty-one source preparation files");
 check(N.parentInventory.commit===N.source_commit&&N.parentInventory.prefix===N.source_prefix,"Exact mathematical source inventory origin");
 check(guard.includes("'"+JSON.parse(N.sourceRaw["import_inventory.json"]).schema+"'"),"Dependency guard uses actual source inventory schema");
 check(installer.includes(N.source_commit)&&installer.includes(N.sourcePin.sha256)&&installer.includes(pin("compile_source/first_compile_contract.json").sha256),"Installer exact source and contract literals");
 check(harness.includes(pin("accepted_imports.json").sha256)&&harness.includes(pin("compile_source/harness/execution_inputs.json").sha256),"Harness exact accepted receipt and inputs");
 const literalEndpoints=co.match(/plan\['endpoints'\] == (\[[^\n]+\])/);
 check(!!literalEndpoints,"Coordinator literal endpoint guard found");equal(JSON.parse(literalEndpoints[1].replace(/'/g,'"')),N.endpoints,"All four literal endpoints match current target");
 equal(N.endpointPlan.endpoints,N.endpoints,"Operational endpoint plan");equal(N.plan.endpoints,N.endpoints,"Hosted endpoint plan");equal(N.contract.endpoints,N.endpoints,"Compile contract endpoints");
 check(N.plan.endpoint_count===4&&N.plan.module_count===1&&N.plan.accepted_dependencies===30&&N.plan.target_closure===31&&N.plan.protected_paths===67&&N.plan.prospective_compile_protection_entries===68,"Exact one/four and thirty/thirty-one compile scope");
 check(N.plan.first_timeout_seconds===60&&N.plan.address_space_limit_bytes===8589934592&&N.plan.lean_threads===1&&N.plan.stack_kib===262144,"Unchanged strict compiler resource bounds");

 for(const[k,p]of Object.entries({source_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))check(N.contract[k]===pin(p).sha256,"Compile contract named pin "+k);
 check(N.inputs.import_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&N.inputs.requirements_sha256===pin("requirements.json").sha256,"Harness metadata named input hashes");
 check(N.binding.runtime_inventory_sha256===pin("compile_source/harness/import_inventory.json").sha256&&N.binding.accepted_import_receipt_sha256===pin("accepted_imports.json").sha256,"Dependency binding named current hashes");
 const documentMap={plan:N.plan,contract:N.contract,inputs:N.inputs,inventory:N.inventory,requirements:N.requirements,binding:N.binding,contracts:N.acceptanceContracts,source_review:N.source_peer,source_inventory:JSON.parse(N.sourceRaw["import_inventory.json"]),import_receipt:N.importReceipt};
 const consumerRows=[];
 for(const p of programs){const seen=new Set();for(const m of N.rawNew[p].matchAll(/(?<![A-Za-z0-9_])(plan|contract|inputs|inventory|requirements|binding|contracts|source_review|source_inventory|import_receipt)\['([A-Za-z0-9_]+)'\]/g)){const key=m[1]+"."+m[2];if(seen.has(key))continue;seen.add(key);check(Object.prototype.hasOwnProperty.call(documentMap[m[1]],m[2]),"Current named JSON selector "+p+" :: "+key);consumerRows.push({source:p,document:m[1],selector:m[2]});}}
 const selectors=[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])review\['([^']+)'\]/g)].map(m=>m[1]))];
 const bindingBlock=co.match(/    bindings = \{([\s\S]*?)\}\n    for key, value in bindings.items\(\):/);
 check(!!bindingBlock,"Actual dispatch binding dictionary found");
 const hashes=[...bindingBlock[1].matchAll(/'([a-z0-9_]+)'\s*:/g)].map(m=>m[1]);
 check(hashes.length===new Set(hashes).size&&hashes.every(x=>x.endsWith("_sha256")),"Unique source-derived dispatch hashes");
 const direct=[...new Set([...co.matchAll(/(?<![A-Za-z0-9_])dispatch\['([^']+)'\]/g)].map(m=>m[1]))];
 equal(direct,["independent_review_sha256","schema","mode","expected_parent"],"Exact directly indexed dispatch fields");
 check(hashes.length===19,"Actual current source has nineteen hash consumers");
 const unchanged=[],changed=[];
 function blocks(s){const out={};const re=/^(?:def|class) ([A-Za-z0-9_]+)[^\n]*\n/gm;let m;while((m=re.exec(s))){let end=s.length;const next=/^\S[^\n]*$/gm;next.lastIndex=re.lastIndex;let n;while((n=next.exec(s))){if(!n[0].startsWith("#")){end=n.index;break;}}out[m[1]]=s.slice(m.index,end);}return out;}
 for(const p of programs){const d=N.derivations[p];let f=N.parentRaw[p];for(const op of d.operations){check(f.split(op.before).length-1===op.count,"Forward count "+p+" :: "+op.reason);f=f.split(op.before).join(op.after);}check(f===N.rawNew[p],"Exact forward "+p);let b=f;for(const op of [...d.operations].reverse()){check(b.split(op.after).length-1===op.count,"Inverse count "+p+" :: "+op.reason);b=b.split(op.after).join(op.before);}check(b===N.parentRaw[p],"Exact inverse "+p);const before=blocks(N.parentRaw[p]),after=blocks(N.rawNew[p]);for(const[name,body]of Object.entries(before)){const row={path:p,name,parent:H.describe(body),current:after[name]===undefined?null:H.describe(after[name])};(after[name]===body?unchanged:changed).push(row);}}
 for(const p of programs)for(const forbidden of ["Seed196Constructor","native_seed196_constructor","native-seed196-constructor","NATIVE_SEED196_CONSTRUCTOR","constructor196_"])check(!N.rawNew[p].includes(forbidden),"No inherited executable target identifier "+p+" :: "+forbidden);
 check(N.rawNew["workflow.yml.draft"].includes(N.branch)&&N.rawNew["workflow.yml.draft"].includes(N.prefix)&&N.rawNew["workflow.yml.draft"].includes(N.runtime),"Exact workflow target paths");
 check(N.rawNew["workflow.yml.draft"].includes("contents: read\n  actions: read")&&!N.rawNew["workflow.yml.draft"].includes("contents: write"),"Read-only workflow permissions preserved");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256","owned_stdout_decoder"])check(N.plan[k]===null,"Unbound actual output "+k);
 check(N.activationHold.actual_successful_compile_receipt===null&&N.activationHold.actual_root_acceptance===null&&N.activationHold.mathematical_import_dependency===false&&N.plan.execution_authorized===false,"Explicit pending external Constructor activation gate");
 for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])check(N.plan[k]===0,"Zero prior proof/query field "+k);
 return{schema:"p196-prefix-first-compile-source-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:checks.length,all_checks_pass:true,check_records:checks,dispatch_hash_selectors:hashes,direct_dispatch_selectors:direct,literal_review_selectors:selectors,named_json_consumers:consumerRows,unchanged_blocks:unchanged,changed_blocks:changed,subject_calls:0,compiler_calls:0,restoration_calls:0,proof_calls:0,original_log_reads:0,archive_reads:0,not_lean_verification:true};
}
