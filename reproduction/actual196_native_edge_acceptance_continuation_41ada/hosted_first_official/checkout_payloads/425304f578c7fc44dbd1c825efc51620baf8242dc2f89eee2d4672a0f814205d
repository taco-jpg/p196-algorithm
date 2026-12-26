function validateEdgeInertSource(F, A, P, describe, gitTreeFromRows, sha1Bytes, utf8Bytes, K) {
 const checks = [];
 const canonical = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
   Array.isArray(x) ? "[" + x.map(canonical).join(",") + "]" :
   "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
 const check = (name, ok, detail) => checks.push({name, pass:!!ok, ...(ok ? {} : {detail})});
 const eq = (name,a,b) => check(name,canonical(a) === canonical(b),{observed:a,expected:b});
 const json = p => JSON.parse(F[p]);
 const descriptor = p => F[p] !== undefined ? describe(F[p]) : A[p];
 const exact = (name, p, d) => { const q = descriptor(p); check(name+":present",!!q,p);
   if(q) for(const key of ["sha256","bytes","git_blob"]) if(d[key]!==undefined) eq(name+":"+key,q[key],d[key]); };
 const plan=json("plan.json"), inv=json("compile_source/harness/import_inventory.json");
 const inputs=json("compile_source/harness/execution_inputs.json"), req=json("requirements.json");
 const importReceipt=json("accepted_imports.json"), contracts=json("acceptance_contracts.json");
 const binding=json("dependency_binding.json"), gate=json("prefix_full_gate.json");
 const endpoints=json("compile_source/harness/endpoint_plan.json"), contract=json("compile_source/first_compile_contract.json");
 const sourceInventory=json("reference/accepted_source_inventory.json"), peer=json("compile_source/independent_source_API_review.json");
 const root=json("reference/root_source_api_adoption.json"), transport=json("checkout_transport_contract.json"), index=json("checkout_payload_index.json");
 const priorInv=JSON.parse(P["compile_source/harness/import_inventory.json"]), priorReq=JSON.parse(P["requirements.json"]);
 const source=F["compile_source/EdgeAcceptanceContinuation.lean.txt"];
 eq("source exact accepted bytes",describe(source),K.source);
 eq("source target module",plan.module,"P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation");
 eq("source direct import",source.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation"]);
 eq("public endpoint list",plan.endpoints,K.endpoints);
 eq("compile endpoint list",endpoints.endpoints,K.endpoints);
 eq("endpoint count",plan.endpoint_count,4);
 eq("source bytes",plan.source_bytes,14835);
 eq("accepted base count",plan.accepted_dependencies,30);
 eq("required imports",plan.required_dependencies,31);
 eq("pending imports",plan.pending_full_dependencies,1);
 eq("target closure",plan.target_closure,32);
 eq("source inventory accepted count",sourceInventory.accepted_dependency_modules,30);
 eq("source inventory pending count",sourceInventory.pending_dependency_modules,1);
 eq("source inventory complete count",sourceInventory.all_dependency_modules,31);
 eq("source inventory target closure",sourceInventory.prospective_total_module_closure,32);
 for(const [key,value] of Object.entries(contracts.source_api.required_fields)) eq("source peer:"+key,peer[key],value);
 eq("peer actual subject",peer.reviewed_commit,K.sourceCommit);
 eq("Root actual subject",root.source_commit,K.sourceCommit);
 eq("Root source SHA",root.source_sha256,plan.source_sha256);
 eq("Root adoption preserves pending FULL",root.prefix_full_acceptance,null);
 eq("Root source status",root.status,"ROOT_ACCEPTS_INDEPENDENT_SOURCE_API_REVIEW_PREFIX_FULL_PENDING");
 eq("Root source dependency count",root.accepted_dependencies,30);
 eq("Root source pending count",root.pending_dependencies,1);
 eq("Root source closure",root.target_closure,32);
 eq("all thirty inherited rows unchanged",inv.modules.slice(0,30),priorInv.modules);
 eq("runtime source alias list unchanged",inv.source_path_aliases,priorInv.source_path_aliases);
 eq("runtime pair count",inv.modules.length,31);
 eq("runtime inventory required count",inv.required_dependency_modules,31);
 eq("runtime inventory accepted-at-freeze count",inv.accepted_dependency_modules,30);
 eq("runtime inventory pending count",inv.pending_full_dependency_modules,1);
 eq("runtime inventory closure",inv.prospective_total_module_closure,32);
 const byName=Object.fromEntries(inv.modules.map(r=>[r.module,r]));
 eq("unique import names",Object.keys(byName).length,31);
 const visited=new Set(), todo=[...inv.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(visited.has(n))continue;check("graph contains:"+n,!!byName[n]);if(!byName[n])continue;visited.add(n);todo.push(...byName[n].direct_p196_imports);}
 eq("exact transitive graph",Array.from(visited).sort(),Object.keys(byName).sort());
 check("target absent from import graph",!visited.has(plan.module));
 const baseSources=Object.fromEntries(sourceInventory.modules.map(r=>[r.module,r]));
 const custody=json("reference/current_custody_inventory.json");
 const custodyRows=Object.fromEntries(custody.modules.map(r=>[r.module,r]));
 const acceptedVerification=json("reference/native_cnf_verification.json");
 const acceptedSummary=json("reference/native_cnf_canonical_summary.json");
 for(const row of inv.modules.slice(0,30)){
   eq("accepted custody row:"+row.module,baseSources[row.module],custodyRows[row.module]);
   eq("original accepted source hash:"+row.module,acceptedVerification.source_modules_sha256[row.module],row.source_sha256);
   for(const role of ["source","object"]){
     const path=K.root+"/"+row[role], old=priorReq.destinations.find(x=>x.path===path), cur=req.destinations.find(x=>x.path===path);
     eq("base destination:"+path,cur,old);
     if(cur&&old)eq("base locator:"+path,req.contents[cur.content_key],priorReq.contents[old.content_key]);
   }
 }
 for(const role of ["rules","build","kernel_replay","axioms"]){
   eq("original accepted phase:"+role,acceptedVerification.phases[role].status,"passed");
   eq("original canonical phase:"+role,acceptedSummary.phases[role].status,"passed");
 }
 eq("accepted original errors",acceptedVerification.errors,[]);
 eq("accepted original kernel keys",acceptedVerification.phases.kernel_replay.accepted_module_keys,contracts.accepted_native_cnf.accepted_module_keys);
 const prefix=inv.modules[30], prefixRoot=json("reference/prefix_strict/root_strict_adoption.json");
 const prefixReceipt=json("reference/prefix_strict/compile_receipt.json"), prefixReport=json("reference/prefix_strict/compiled_only_report.json");
 eq("prefix row same required module",prefix.module,inv.direct_p196_imports[0]);
 eq("prefix original source",prefix.source_sha256,K.prefixSource);
 eq("prefix original object",prefix.object_sha256,K.prefixObject);
 eq("prefix object bytes",prefix.object_bytes,920064);
 eq("prefix original receipt",prefix.strict_compile_receipt_sha256,K.prefixReceipt);
 for(const key of ["module","source_sha256","source_bytes","object_sha256","object_bytes"])eq("prefix strict same:"+key,prefixRoot[key],gate.known_strict[key]);
 eq("prefix strict accepted status",prefixRoot.status,"ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING");
 eq("prefix strict full remains false",prefixRoot.full_kernel_acceptance,false);
 eq("prefix strict official remains zero",prefixRoot.official_replays,0);
 eq("prefix strict intake closed",prefixRoot.original_intake_closed,true);
 eq("prefix original successful compiler",prefixReceipt.status,"COMPILER_SUCCESS");
 eq("prefix original successful compiler code",prefixReceipt.returncode,0);
 eq("prefix original before/after map",prefixReceipt.protected_inputs_before,prefixReceipt.protected_inputs_after);
 eq("prefix original protection count",Object.keys(prefixReceipt.protected_inputs_before).length,72);
 eq("same full31 strict closure",prefixReport.complete_closure,binding.accepted_module_pins);
 eq("binding required31",binding.required_dependencies,31);
 eq("binding current75",binding.protected_paths,75);
 eq("root future gate pending",gate.status,"PREFIX_FULL_PENDING");
 eq("all five future descriptors null",gate.actual,{root_full_acceptance:null,primary:null,official_receipt:null,invocation_receipt:null,official_report:null});
 for(const key of ["actual_schemas","actual_statuses","actual_root_fields","actual_primary_fields","actual_full_acceptance_commit","actual_official_source_commit","actual_official_run_id","actual_official_job_id","actual_official_run_attempt","root_binding_review"])eq("future null:"+key,gate[key],null);
 eq("gate future expected replay count",gate.required_full_scope.official_replay_count,1);
 eq("gate future expected endpoint count",gate.required_full_scope.endpoint_count,4);
 eq("known strict has no future replay field",Object.hasOwn(gate.known_strict,"official_replay_count"),false);
 eq("plan inert status",plan.status,"INERT_PREFIX_FULL_PENDING");
 eq("plan FULL pending",plan.prefix_full_acceptance_pending,true);
 eq("plan execution unapproved",plan.execution_authorized,false);
 for(const key of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256","actual_prefix_official_receipt","actual_prefix_full_acceptance"])eq("unbound actual:"+key,plan[key],null);
 for(const key of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])eq("zero operation:"+key,plan[key],0);
 eq("required path count",req.required_paths,75);
 eq("required unique payload count",req.distinct_payloads,75);
 eq("destinations count",req.destinations.length,75);
 eq("destinations unique",new Set(req.destinations.map(r=>r.path)).size,75);
 eq("content count",Object.keys(req.contents).length,75);
 eq("input exact projection",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 eq("input dependency count",inputs.dependency_count,31);
 eq("input closure",inputs.complete_closure_count,32);
 eq("input status",inputs.status,"FROZEN_REQUIRED_IMPORT_BYTES_PREFIX_FULL_GATE_REQUIRED");
 const allPairFiles=inv.modules.flatMap(r=>["source","object"].map(role=>({path:K.root+"/"+r[role],sha256:r[role+"_sha256"],bytes:r[role+"_bytes"]})));
 eq("all62 pair descriptors",importReceipt.protected_files,allPairFiles);
 eq("pair62 count",importReceipt.protected_files.length,62);
 for(const r of allPairFiles){const q=req.destinations.find(x=>x.path===r.path);eq("protected pair:"+r.path,q&&{path:q.path,sha256:q.sha256,bytes:q.bytes},r);}
 for(const r of req.destinations){const c=req.contents[r.content_key];check("content present:"+r.path,!!c);if(c){eq("content sha:"+r.path,c.sha256,r.sha256);eq("content bytes:"+r.path,c.bytes,r.bytes);eq("content key:"+r.path,r.content_key,r.sha256);}}
 eq("required byte total",req.required_bytes,req.destinations.reduce((a,r)=>a+r.bytes,0));
 eq("unique byte total",req.unique_bytes,Object.values(req.contents).reduce((a,r)=>a+r.bytes,0));
 eq("only two inherited artifacts",req.artifacts,priorReq.artifacts);
 eq("unchanged runtime",req.runtime,priorReq.runtime);
 for(const [destination,p] of K.evidencePaths){const d=descriptor(p),row=req.destinations.find(r=>r.path===K.root+"/"+K.d+"/"+destination);eq("evidence destination:"+destination,row&&{sha256:row.sha256,bytes:row.bytes},{sha256:d.sha256,bytes:d.bytes});if(row)eq("evidence blob:"+destination,req.contents[row.content_key].blob,d.git_blob);}
 const gitRows=Object.values(req.contents).filter(r=>r.kind==="git_blob").map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq("all45 checkout descriptors",index.entries,gitRows);
 eq("checkout count",index.entry_count,45);
 eq("checkout byte total",index.total_payload_bytes,gitRows.reduce((a,r)=>a+r.bytes,0));
 eq("checkout maximum",index.maximum_payload_bytes,3154488);
 eq("checkout tree",index.git_tree,gitTreeFromRows(gitRows.map(r=>({path:r.sha256,git_blob:r.git_blob})),sha1Bytes,utf8Bytes));
 for(const r of gitRows)exact("checkout alias:"+r.sha256,"checkout_payloads/"+r.sha256,r);
 exact("checkout source requirements","requirements.json",index.origin_requirements);
 exact("checkout transport index","checkout_payload_index.json",transport.checkout.index);
 eq("checkout transport tree",transport.checkout.git_tree,index.git_tree);
 const named={
  workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",root_source_api_adoption_sha256:"reference/root_source_api_adoption.json",
  harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",
  compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",
  requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",prefix_full_gate_sha256:"prefix_full_gate.json",parent_source_inventory_sha256:"history/parent_source_inventory.json"};
 for(const [key,path] of Object.entries(named))eq("plan named digest:"+key,plan[key],descriptor(path).sha256);
 for(const row of plan.compile_source_files)exact("compile source:"+row.path,"compile_source/"+row.path,row);
 eq("compile source count",plan.compile_source_files.length,7);
 eq("strict timeout",plan.first_timeout_seconds,60);eq("strict AS",plan.address_space_limit_bytes,8589934592);eq("strict threads",plan.lean_threads,1);eq("strict stack",plan.stack_kib,262144);
 eq("new compiler command",plan.compiler_command,["python3","-B",K.d+"/harness/compile_new_module.py",plan.module,"--group","EdgeAcceptanceContinuation","--seconds","60","--stack-kib","262144"]);
 for(const key of ["harness_sha256","execution_inputs_sha256","inventory_sha256","endpoint_plan_sha256","requirements_sha256","accepted_import_receipt_sha256","prefix_full_gate_sha256"])eq("strict contract digest:"+key,contract[key],plan[key]);
 eq("strict source contract",contract.source_sha256,plan.source_sha256);
 eq("strict source API status",contract.source_review_status,peer.status);
 const coordinator=F["run_first_compile.py"], guard=F["require_actual_dependencies.py"], restorer=F["restore_inputs.py"], harness=F["compile_source/harness/compile_new_module.py"], installer=F["install_new_source.py"];
 check("coordinator plan literal",coordinator.includes("PLAN_SHA = '"+describe(F["plan.json"]).sha256+"'"));
 check("coordinator no prior target failure routine",!coordinator.includes("def require_original_failure(")&&!coordinator.includes("original_failure_contract_sha256"));
 eq("coordinator new FULL routine count",(coordinator.match(/^def require_prefix_full\(/gm)||[]).length,1);
 const execute=coordinator.slice(coordinator.indexOf("def execute("),coordinator.indexOf("def main():"));
 check("FULL gate before provider context",execute.indexOf("prefix_full = require_prefix_full(package, plan)")>=0&&execute.indexOf("prefix_full = require_prefix_full(package, plan)")<execute.indexOf("context(package, plan, evidence)"));
 check("pending plan independently refused",execute.includes("plan['status'] == 'BOUND_PREFIX_FULL_FIRST_COMPILE_PENDING_ACTIVATION'")&&plan.status!=="BOUND_PREFIX_FULL_FIRST_COMPILE_PENDING_ACTIVATION");
 check("pending FULL independently refused",coordinator.includes("need(plan['prefix_full_acceptance_pending'] is False")&&plan.prefix_full_acceptance_pending===true);
 check("coordinator source size checks exact",(coordinator.match(/plan\['source_sha256'\], 14835/g)||[]).length===2);
 check("coordinator direct Prefix import",coordinator.includes("['P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation'], 'Exact new direct import'"));
 check("coordinator exact endpoint literal",execute.includes(JSON.stringify(K.endpoints).replaceAll('"',"'")));
 check("guard required source status",guard.includes("'PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_SOURCE_API'"));
 check("guard known strict closure consumed",guard.includes("strict_report['complete_closure'] == pins"));
 check("guard all62 imported pair files",guard.includes("len(import_receipt['protected_files']) == 62"));
 check("guard 75 expected rows",guard.includes("plan['protected_paths'] == 75"));
 check("harness 31 required imports",harness.includes('data["required_dependency_modules"]!=31'));
 check("harness62 pair files",harness.includes('len(rows)!=62 or len({row["path"] for row in rows})!=62'));
 check("harness75 declared protections",harness.includes('len(rows)!=75 or len({row["path"] for row in rows})!=75'));
 check("harness accepted receipt digest",harness.includes(plan.accepted_import_receipt_sha256));
 check("harness input digest",harness.includes(plan.execution_inputs_sha256));
 check("harness target and source protection",harness.includes('checked[str(target)]=sha(target)'));
 check("harness resource limit preserved",harness.includes("resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"));
 check("harness previous success repeat refusal",harness.includes('raise RuntimeError("reuse successful object")'));
 check("installer contract digest",installer.includes(plan.compile_contract_sha256));
 check("installer exact source digest",installer.includes(plan.source_sha256));
 check("installer reviewed source commit",installer.includes(K.sourceCommit));
 check("installer all75 old inputs",installer.includes("contract['protected_paths']==75"));
 check("restorer requirements status",restorer.includes("requirements['status'] == '"+req.status+"'"));
 check("restorer required31/32",restorer.includes("requirements['required_dependencies'] == 31 and requirements['target_closure'] == 32"));
 check("restorer requirements digest",restorer.includes("REQUIREMENTS_SHA = '"+plan.requirements_sha256+"'"));
 check("restorer index digest",restorer.includes("CHECKOUT_INDEX_SHA = '"+plan.checkout_payload_index_sha256+"'"));
 check("restorer index size",restorer.includes("CHECKOUT_INDEX_BYTES = "+descriptor("checkout_payload_index.json").bytes));
 check("restorer index tree",restorer.includes("CHECKOUT_TREE = '"+index.git_tree+"'"));
 check("restorer all45 entries",restorer.includes("len(index['entries']) == 45"));
 check("restorer exact total",restorer.includes("index['total_payload_bytes'] == "+index.total_payload_bytes));
 for(const [path,sha] of Object.entries({"helpers/download_bootstrap_artifacts.py":plan.artifact_downloader_sha256,"helpers/restore_runtime_portable.py":plan.runtime_restorer_sha256})){check("helper alias present:"+path,!!A[path]);eq("helper alias pin:"+path,A[path]?.sha256,sha);check("helper consumed exact path:"+path,restorer.includes("self.package / '"+path+"'"));}
 const d0=coordinator.indexOf("    bindings = {"),d1=coordinator.indexOf("\n    for key, value in bindings.items():",d0);
 const dispatch=[...coordinator.slice(d0,d1).matchAll(/'([a-z_0-9]+_sha256)'\s*:/g)].map(x=>x[1]);
 eq("all twenty actual named dispatch digests",dispatch,K.dispatchFields);
 eq("named dispatch count",dispatch.length,20);
 check("new Prefix FULL gate is a dispatch digest",dispatch.includes("prefix_full_gate_sha256"));
 const protocol=json("stdout_export_contract.json");
 eq("producer descriptor",protocol.producer,{path:"print_retained_diagnostics.py",...describe(F["print_retained_diagnostics.py"])});
 eq("producer count",protocol.role_count,23);
 eq("producer original UTF8 cap",protocol.maximum_original_utf8_bytes,67108864);
 eq("producer raw cap required before parse",protocol.original_input_bound_required_before_split_or_json_parse,true);
 eq("producer per-role cap",protocol.maximum_file_bytes,4194304);
 eq("producer aggregate cap",protocol.maximum_total_bytes,16777216);
 eq("producer chunk bound",protocol.chunk_bytes,3072);
 for(const row of protocol.ordered_roles)check("producer exact role:"+row.role,F["print_retained_diagnostics.py"].includes("'"+row.role+"'"));
 eq("only new root path",protocol.path_bindings.D,K.root+"/"+K.d);
 const history=json("history/parent_source_inventory.json");
 eq("source49 exact rows",history.files,K.sourceFiles);
 eq("source49 count",history.files.length,49);
 eq("source49 scoped tree",gitTreeFromRows(history.files,sha1Bytes,utf8Bytes),K.sourceTree);
 for(const r of history.files)exact("retained source alias:"+r.path,"source_preparation/"+r.path,r);
 for(const r of K.parentFiles)exact("retained parent alias:"+r.path,"history/accepted_prefix_compile_6771facc/"+r.path,r);
 let derivativeOperations=0, derivativeSubstitutions=0, unchangedBlocks=[];
 function blocks(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/);if(!m)continue;let j=i+1;while(j<lines.length&&!/^(?:def|class) /.test(lines[j]))j++;out[m[1]]=lines.slice(i,j).join("\n").trimEnd();}return out;}
 for(const path of K.derivativePaths){
   const d=json("derivations/"+path+".json");let x=P[path];
   for(const [i,op]of d.operations.entries()){eq("forward occurrences:"+path+":"+i,x.split(op.before).length-1,op.occurrences);x=x.split(op.before).join(op.after);}
   eq("forward exact:"+path,x,F[path]);
   for(const [i,op]of d.operations.slice().reverse().entries()){eq("inverse occurrences:"+path+":"+i,x.split(op.after).length-1,op.occurrences);x=x.split(op.after).join(op.before);}
   eq("inverse exact:"+path,x,P[path]);
   eq("derivative original descriptor:"+path,d.parent,describe(P[path]));
   eq("derivative output descriptor:"+path,d.output,describe(F[path]));
   derivativeOperations+=d.operation_count;derivativeSubstitutions+=d.substitutions;
   const a=blocks(P[path]),b=blocks(F[path]);
   for(const [name,body]of Object.entries(a))if(b[name]===body)unchangedBlocks.push({path,name,...describe(body)});
 }
 for(const name of ["api","sanitized_environment","child"])check("unchanged coordinator:"+name,unchangedBlocks.some(r=>r.path==="run_first_compile.py"&&r.name===name));
 check("all raw source English README pending",F["README.md"]===undefined||!/[\u4e00-\u9fff]/.test(F["README.md"]));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native-edge-inert-first-compile-source-metadata-checks-v1",status:failed.length?"FAILED_SOURCE_METADATA_CHECKS":"PASS_INERT_SOURCE_METADATA_CHECKS_PREFIX_FULL_PENDING",check_count:checks.length,failed_count:failed.length,failed,checks,exact_derivatives:K.derivativePaths.length,exact_operations:derivativeOperations,exact_substitutions:derivativeSubstitutions,unchanged_blocks:unchangedBlocks,source_only:true,subject_calls:0,AST_calls:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0,activation_calls:0,metadata_gate_unbound:true};
}
