function validateBridgeCompilePacket(S,H,derive) {
 const checks=[];const ck=(label,ok)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const canon=v=>JSON.stringify(v,(_k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.entries(x).sort(([a],[b])=>a<b?-1:a>b?1:0)):x);
 const eq=(a,b)=>canon(a)===canon(b);
 const A=S.A,F=S.F,P=S.plan,R=S.requirements,I=S.compileInventory,B=S.binding,C=S.contracts,E=S.ep;
 ck("Exact original mathematical source hash",A["compile_source/ProfileExistingPoolKeyBridge.lean.txt"].sha256==="6030d913f41120c21c4618c71d3e9d528da962dac06bcdb6235bfa8c603bbcbc");
 ck("Exact original mathematical source size",A["compile_source/ProfileExistingPoolKeyBridge.lean.txt"].bytes===11932&&F["compile_source/ProfileExistingPoolKeyBridge.lean.txt"]===S.sourceText);
 ck("Three source-reviewed endpoints",E.length===3&&eq(E,S.source_review.qualified_endpoints)&&P.endpoint_count===3&&S.source_review.endpoint_count===3);
 ck("Exact source review status",S.source_review.status==="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_SOURCE_API"&&S.source_review.reviewed_commit===S.sourceCommit);
 ck("Exact 34 source preparation rows",S.parentSourceFiles.length===34&&new Set(S.parentSourceFiles.map(x=>x.path)).size===34);
 const ps=S.sourceText.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 ck("Only the three reviewed compile-print audits",eq(ps,S.sourceEndpoints.endpoints.map(x=>x.short_name)));
 for(const e of S.sourceEndpoints.endpoints)ck("Unchanged theorem statement "+e.short_name,S.sourceText.includes(e.declaration));
 const sourceImports=S.sourceText.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).split(/\s+/));
 ck("Exact sole direct Numeric import",eq(sourceImports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"])&&eq(sourceImports,I.direct_p196_imports));
 ck("No pending mathematical dependency",P.native_witness_dependency===false&&P.factored_dependency===false&&P.clause_semantics_dependency===false&&P.descriptor_successor_imported===false);
 const old=JSON.parse(S.parentRaw["reference/accepted_numeric_import_inventory.json"]),oldRows=new Map(old.modules.map(x=>[x.module,x])),rows=new Map(I.modules.map(x=>[x.module,x]));
 ck("86 unique accepted modules",I.modules.length===86&&rows.size===86&&I.accepted_dependency_modules===86&&I.prospective_total_module_closure===87);
 ck("Original Numeric parent imports count",oldRows.size===85&&old.accepted_dependency_modules===85&&old.prospective_total_module_closure===86);
 for(const[name,r]of oldRows){ck("Original accepted row "+name,rows.has(name));for(const[k,v]of Object.entries(r))ck("Original row field "+name+"."+k,eq(rows.get(name)[k],v));}
 ck("Only actual Numeric extends original 85",eq([...rows.keys()].filter(n=>!oldRows.has(n)),[C.groups.numeric.module]));
 const numeric=rows.get(C.groups.numeric.module),nc=C.groups.numeric;
 for(const[k,v]of Object.entries({source_sha256:nc.source_sha256,source_bytes:nc.source_bytes,object_sha256:nc.object_sha256,object_bytes:nc.object_bytes}))ck("Actual Numeric imported "+k,numeric[k]===v);
 ck("All source-inventory rows remain exact",eq(I.modules,S.sourceInventory.modules));
 const reached=new Set(),todo=[...I.direct_p196_imports];while(todo.length){const name=todo.pop();if(reached.has(name))continue;ck("Closed accepted import "+name,rows.has(name));reached.add(name);for(const x of rows.get(name).direct_p196_imports)todo.push(x);}
 ck("Exact transitive 86-module closure",reached.size===86&&[...rows.keys()].every(x=>reached.has(x))&&!rows.has(S.module));
 const destinations=new Map(R.destinations.map(r=>[r.path,r])),base=S.baseRequirements,baseDest=new Map(base.destinations.map(r=>[r.path,r]));
 ck("2350 distinct destination identities",R.required_paths===2350&&R.destinations.length===2350&&destinations.size===2350);
 ck("1379 distinct payload identities",R.distinct_payloads===1379&&Object.keys(R.contents).length===1379);
 ck("Original base scope",base.required_paths===2340&&baseDest.size===2340&&Object.keys(base.contents).length===1372);
 for(const[path,row]of baseDest)ck("Original restoration row "+path,eq(destinations.get(path),row));
 for(const[key,row]of Object.entries(base.contents))ck("Original payload locator "+key,eq(R.contents[key],row));
 ck("Original artifact locators unchanged",eq(R.artifacts,base.artifacts));ck("Original runtime descriptors unchanged",eq(R.runtime,base.runtime));
 ck("Exactly ten added evidence rows",S.additions.length===10&&destinations.size-baseDest.size===10);
 const wanted=new Map(S.additions.map(r=>[r.path,r]));
 for(const[path,row]of destinations){ck("Exact destination content key "+path,row.content_key===row.sha256);const content=R.contents[row.content_key];ck("Exact destination payload "+path,!!content&&content.sha256===row.sha256&&content.bytes===row.bytes);if(!baseDest.has(path)){const a=wanted.get(path);ck("Only declared evidence added "+path,!!a&&a.sha256===row.sha256&&a.bytes===row.bytes);}}
 for(const r of S.additions){const file=A[r.packet_path];ck("New evidence package identity "+r.packet_path,!!file&&file.sha256===r.sha256&&file.bytes===r.bytes);}
 ck("Required byte sum",R.required_bytes===R.destinations.reduce((n,r)=>n+r.bytes,0));ck("Unique byte sum",R.unique_bytes===Object.values(R.contents).reduce((n,r)=>n+r.bytes,0));
 ck("Compile protections exactly restoration",eq(S.inputs.protected_files,R.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
 const inputPins=new Map(S.inputs.protected_files.map(r=>[r.path,r]));
 for(const row of I.modules)for(const role of ["source","object"]){const path=S.ROOT+"/"+row[role],p=inputPins.get(path);ck("Actual imported "+role+" is protected "+row.module,!!p&&p.sha256===row[role+"_sha256"]&&p.bytes===row[role+"_bytes"]);}
 const target=S.ROOT+"/anchored_successor_normalization/native/lean/"+S.module.replaceAll(".","/")+".lean";
 ck("Target source and object absent from prior input map",!inputPins.has(target)&&!inputPins.has(target.slice(0,-5)+".olean")&&R.new_target_object_in_inputs===false);
 ck("Disjoint fresh runtime destination",R.new_runtime_destination===S.D+"/hosted_runtime"&&![...inputPins.keys()].some(p=>p===R.new_runtime_destination||p.startsWith(R.new_runtime_destination+"/")));
 ck("Original runtime READY retained exactly",eq(R.original_runtime_ready,base.original_runtime_ready));
 const filesToPins={harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py",workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"history/independent_source_api_review.json",parent_source_inventory_sha256:"history/parent_source_inventory.json"};
 for(const[k,path]of Object.entries(filesToPins))ck("Hosted plan actual file digest "+k,P[k]===A[path].sha256);
 for(const row of P.compile_source_files){const d=A["compile_source/"+row.path];ck("Exact seven compile payloads "+row.path,!!d&&row.sha256===d.sha256&&row.bytes===d.bytes);}
 ck("Exactly seven compile source roles",P.compile_source_files.length===7&&new Set(P.compile_source_files.map(r=>r.path)).size===7);
 const constants=(raw)=>Object.fromEntries([...raw.matchAll(/^([A-Z_]+) = '([0-9a-f]{64})'$/gm)].map(m=>[m[1],m[2]]));
 const g=F["require_actual_dependencies.py"],gc=constants(g),r=F["restore_inputs.py"],rc=constants(r),driver=F["run_first_compile.py"],dc=constants(driver);
 const guardPins={BOUNDARY_SHA:"reference/original_source_record.json",INVENTORY_SHA:"reference/accepted_numeric_import_inventory.json",BASE_REQUIREMENTS_SHA:"reference/accepted_numeric_first_official_requirements.json",IMPORT_PINS_SHA:"reference/accepted_dependency_inventory.json",SOURCE_REVIEW_SHA:"compile_source/independent_source_API_review.json"};
 for(const[k,p]of Object.entries(guardPins))ck("Dependency guard named-file digest "+k,gc[k]===A[p].sha256);
 ck("Restorer requirement digest",rc.REQUIREMENTS_SHA===A["requirements.json"].sha256);
 ck("Restorer downloader digest",rc.DOWNLOADER_SHA===A["helpers/download_bootstrap_artifacts.py"].sha256);
 ck("Restorer runtime helper digest",rc.RUNTIME_RESTORER_SHA===A["helpers/restore_runtime_portable.py"].sha256);
 ck("Coordinator plan digest",dc.PLAN_SHA===A["plan.json"].sha256);
 ck("Hardened original tool digests",gc.COMPILER===P.runtime.compiler_sha256&&gc.CHECKER===P.runtime.checker_sha256&&gc.HELPER==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c");
 const install=F["install_new_source.py"],harness=F["compile_source/harness/compile_new_module.py"];
 for(const pin of [A["compile_source/first_compile_contract.json"].sha256,S.sourceDescriptor.sha256,S.descriptors.source_review.sha256,S.sourceCommit])ck("Installer exact original pin "+pin,install.includes(pin));
 ck("Harness exact input pin",harness.includes('if sha(extra_path)!="'+A["compile_source/harness/execution_inputs.json"].sha256+'"'));
 ck("Harness 86/87",harness.includes('extra["dependency_count"]!=86 or extra["complete_closure_count"]!=87'));
 const contract=S.compileContract;for(const[k,path]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json"}))ck("Compile contract named file "+k,contract[k]===A[path].sha256);
 ck("All three endpoint consumers exact",eq(contract.endpoints,E)&&eq(S.compileEndpoints.endpoints,E)&&eq(P.endpoints,E));
 ck("Command exact same strict limits",eq(P.compiler_command,contract.command)&&eq(P.compiler_command,["python3","-B","profile_existing_pool_key_bridge/first_compile/harness/compile_new_module.py",S.module,"--group",S.short,"--seconds","60","--stack-kib","262144"]));
 for(const k of ["first_timeout_seconds","per_attempt_maximum_seconds","address_space_limit_bytes","lean_threads","stack_kib"])ck("Original resource limit unchanged "+k,P[k]===S.parentPlan[k]&&contract[k]===S.parentPlan[k]);
 ck("First compile cap 60s/8GiB/j1",P.first_timeout_seconds===60&&P.address_space_limit_bytes===8589934592&&P.lean_threads===1);
 ck("Current review source and endpoint gates",driver.includes("review['endpoint_count'] == 3")&&driver.includes("plan['endpoint_count'] == 3")&&driver.includes("len(parent_inventory['files']) == 34"));
 ck("Exact literal endpoint list",driver.includes("plan['endpoints'] == ['"+E.join("', '")+"']"));
 ck("Both 11932-byte postcompile guards",driver.split(", plan['source_sha256'], 11932)").length-1===2);
 ck("Same actual dependency status",g.includes("'status': 'PASS_ACTUAL_NUMERIC_BINDING'")&&driver.includes("dependency_readback['status'] == 'PASS_ACTUAL_NUMERIC_BINDING'"));
 ck("Source review input exists",!!A["history/independent_source_api_review.json"]&&driver.includes("checked(package / 'history/independent_source_api_review.json'"));
 for(const[name,text]of Object.entries(F).filter(([p])=>["run_first_compile.py","require_actual_dependencies.py","restore_inputs.py","install_new_source.py","print_retained_diagnostics.py","workflow.yml.draft","compile_source/harness/compile_new_module.py"].includes(p)))ck("No stale Factored scope in "+name,!/ProfileFactoredNumericCorrespondence|profile_factored_numeric_correspondence|profile-factored-numeric-correspondence|FactoredCorrespondence|ClauseSemantics|18475|2363/.test(text));
 ck("One strict compile dispatch",driver.split("child(plan['compiler_command'],").length-1===1&&harness.split("p=subprocess.run(cmd,").length-1===1);
 ck("No original helper/checker replay",P.old_import_compiles===0&&P.old_proof_replays===0&&P.official_replays===0&&P.fresh_imported_axiom_audits===0);
 ck("No native enablement or query",P.native_queries===0&&P.solver_calls===0&&P.native_enablement_bound===false&&P.native_adapter_executed===false&&P.native_pool_binding===null);
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])ck("Future actual field remains null "+k,P[k]===null);
 ck("One bounded printer schema",P.stdout_diagnostic.sha256===A["print_retained_diagnostics.py"].sha256&&P.stdout_diagnostic.schema===S.diagnosticContract.frame_schema);
 ck("Printer 23 roles and caps",S.diagnosticContract.roles.length===23&&new Set(S.diagnosticContract.roles.map(r=>r.role)).size===23&&S.diagnosticContract.maximum_file_bytes===2097152&&S.diagnosticContract.maximum_total_bytes===8388608&&S.diagnosticContract.chunk_bytes===3072);
 ck("Printer exact fresh stage paths",S.diagnosticContract.roots.D===S.D&&S.diagnosticContract.roots.package===S.P&&S.diagnosticContract.roots.STAGING==="/tmp/p196_profile_existing_pool_key_bridge_first_compile_staging/ProfileExistingPoolKeyBridge/attempt_0001");
 ck("Always retained full artifact",F["workflow.yml.draft"].includes("if: always()")&&F["workflow.yml.draft"].includes("uses: actions/upload-artifact@v4")&&F["workflow.yml.draft"].includes("include-hidden-files: true"));
 ck("Read-only workflow permissions",F["workflow.yml.draft"].includes("contents: read\n  actions: read")&&!F["workflow.yml.draft"].includes("contents: write"));
 ck("Exact checkout source prefix",F["workflow.yml.draft"].includes(S.sourcePrefix)&&F["workflow.yml.draft"].includes(S.P));
 ck("Complete original Numeric evidence descriptors",Object.keys(B.groups.numeric).length===9&&Object.keys(B.groups).length===1&&Object.keys(C.groups).length===1);
 for(const d of Object.values(B.groups.numeric)){ck("Original evidence immutable pin "+d.path,A[d.path].sha256===d.sha256&&A[d.path].bytes===d.bytes);const prior=S.parent_manifest.files.find(r=>r.path===d.path);ck("Original evidence exact Git "+d.path,A[d.path].git_blob===prior.git_blob);}
 const oldguard=S.parentRaw["require_actual_dependencies.py"],start="    for group in ('numeric',):",a=oldguard.indexOf(start),b=oldguard.indexOf("    clause_contract =",a),newa=g.indexOf(start),newb=g.indexOf("    original_rows =",newa);
 ck("Entire original Numeric evidence verifier preserved",oldguard.slice(a,b)===g.slice(newa,newb));
 for(const d of S.derivations){const result=derive(d.path,S.parentRaw[d.path],d.operations.map(o=>({label:o.label,before:o.before,after:o.after,count:o.replacements})),H);ck("Exact reversible source derivation "+d.path,result.output===F[d.path]&&result.derivation.exact_inverse&&result.derivation.derived.sha256===A[d.path].sha256);}
 ck("Seven changed executable sources",S.derivations.length===7);
 for(const[path,raw]of Object.entries(F)){const d=H.describe(raw);ck("Current raw payload SHA "+path,d.sha256===A[path].sha256);ck("Current raw payload Git/size "+path,d.git_blob===A[path].git_blob&&d.bytes===A[path].bytes);}
 ck("Root-owned execution remains separate",P.independent_hosted_review_sha256===null&&P.hosted_target_compile_limit===1&&P.full_kernel_acceptance===false);
 return {status:"PASS",checks,check_count:checks.length,accepted_imports:86,closure:87,endpoint_count:3,protected_paths:2350,distinct_payloads:1379,prospective_compile_protection_entries:2351,exact_derivatives:7,operation_count:88,replacement_count:133,unchanged_lexical_blocks:S.unchangedBlocks.length,original_base_paths_preserved:2340,original_payloads_preserved:1372,subject_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0,activation_calls:0};
}
