function validateLookupOperations(O,L,H,gitTree){
 const checks=[],ok=(name,value)=>checks.push({name,passed:!!value});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(name,body,d)=>{const a=H.describe(body);for(const k of ["bytes","sha256","git_blob"])ok(name+" "+k,a[k]===d[k]);};
 const parse=p=>JSON.parse(O.files[p]),raw=p=>O.files[p]??O.raw[p];
 const req=parse("requirements.json"),inputs=parse("compile_source/harness/execution_inputs.json"),inv=parse("compile_source/harness/import_inventory.json"),plan=parse("plan.json"),contract=parse("compile_source/first_compile_contract.json"),imports=parse("accepted_imports.json");
 ok("Root source/API gate bound",O.sourceApiReviewPending===false&&O.sourceApiReview!==null);
 pin("Root source/API bytes",raw("compile_source/independent_source_API_review.json"),O.sourceApiReview);
 ok("two Root evidence aliases identical",raw("compile_source/independent_source_API_review.json")===raw("reference/root_source_api_adoption.json"));
 const sr=parse("compile_source/independent_source_API_review.json"),required={...L.requiredReviewFields,reviewed_commit:L.commit};
 for(const[k,v]of Object.entries(required))ok("actual Root source/API selector "+k,same(sr[k],v));
 pin("unchanged target Lean source",raw("compile_source/NativeLookupClauseCapture.lean.txt"),L.sourcePin);
 const sourceImports=[...L.source.matchAll(/^import (P196\.[^\s]+)/gm)].map(m=>m[1]);
 ok("exact direct import",same(sourceImports,inv.direct_p196_imports)&&same(sourceImports,L.inventory.direct_p196_imports));
 ok("three exact printed endpoint names",L.source.includes("namespace "+L.namespace)&&L.source.trimEnd().endsWith("end "+L.namespace)&&same([...L.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>L.namespace+"."+m[1]),L.endpoints));
 ok("source-preparation inventory exact",same(parse("history/parent_source_inventory.json").files,L.finalRows));
 ok("source-preparation subject exact",parse("history/parent_source_inventory.json").commit===L.commit);
 const parentInv=JSON.parse(O.raw["compile_source/harness/import_inventory.json"]),oldBy=new Map(parentInv.modules.map(r=>[r.module,r])),by=new Map(inv.modules.map(r=>[r.module,r]));
 ok("31 accepted imports and 32 closure",inv.modules.length===31&&by.size===31&&inv.accepted_dependency_modules===31&&inv.required_dependency_modules===31&&inv.pending_full_dependency_modules===0&&inv.prospective_total_module_closure===32);
 for(const row of inv.modules){const old=oldBy.get(row.module);for(const k of ["source","object","source_sha256","object_sha256","source_bytes","object_bytes","direct_p196_imports"])ok("accepted import "+row.module+" "+k,old&&same(row[k],old[k]));}
 const reached=new Set(),todo=[...sourceImports];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);const row=by.get(n);if(row)todo.push(...row.direct_p196_imports);}
 ok("exact traversed import closure",reached.size===31&&[...reached].every(n=>by.has(n))&&!reached.has(L.module));
 ok("two exact canonical path aliases retained",same(inv.source_path_aliases,parentInv.source_path_aliases));
 ok("same actual Prefix FULL gate bytes",raw("prefix_full_gate.json")===O.raw["prefix_full_gate.json"]);
 ok("same actual Prefix FULL root evidence",H.describe(raw("reference/prefix_full/root_full_acceptance.json")).sha256===L.inventory.prefix_full_acceptance.sha256);
 ok("same accepted runtime descriptor",same(plan.runtime,O.recipePlan.runtime)&&same(req.runtime,O.recipePlan.runtime));
 ok("same two declared artifact locators",same(req.artifacts,JSON.parse(O.raw["requirements.json"]).artifacts));
 ok("no unrelated proof inputs",req.new_target_object_in_inputs===false&&req.unrelated_prior_proof_artifacts_restored===false);
 const rows=req.destinations,contents=req.contents;
 ok("75 exact protection paths",rows.length===75&&new Set(rows.map(r=>r.path)).size===75&&inputs.protected_files.length===75&&plan.protected_paths===75);
 ok("74 distinct payloads",Object.keys(contents).length===74&&req.distinct_payloads===74&&plan.distinct_payloads===74);
 ok("75 input rows match requirements",same(inputs.protected_files,rows.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes}))));
 ok("exact input byte arithmetic",req.required_bytes===rows.reduce((n,r)=>n+r.bytes,0)&&req.unique_bytes===Object.values(contents).reduce((n,r)=>n+r.bytes,0));
 for(const row of rows){const c=contents[row.content_key];ok("payload locator "+row.path,!!c&&c.sha256===row.sha256&&c.bytes===row.bytes&&row.content_key===row.sha256);}
 const acceptedPairFiles=inv.modules.flatMap(row=>["source","object"].map(k=>({path:"/workspace/scratch/41adaf5a294f/"+row[k],sha256:row[k+"_sha256"],bytes:row[k+"_bytes"]})));
 ok("62 exact import receipt rows",same(imports.protected_files,acceptedPairFiles));
 for(const a of acceptedPairFiles)ok("protected accepted pair "+a.path,rows.some(r=>r.path===a.path&&r.sha256===a.sha256&&r.bytes===a.bytes));
 for(const[dest,src]of Object.entries(O.evidenceMap)){const p=H.describe(raw(src));ok("exact evidence "+dest,rows.some(r=>r.path===O.newRuntimeRoot+"/"+dest&&r.sha256===p.sha256&&r.bytes===p.bytes));}
 const index=parse("checkout_payload_index.json"),transport=parse("checkout_transport_contract.json");
 const expected=Object.values(contents).filter(r=>r.kind==="git_blob").map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 ok("44 exact immutable checkout descriptors",index.entries.length===44&&same(index.entries,expected));
 ok("checkout tree independently serialized",index.git_tree===gitTree(index.entries.map(r=>({path:r.sha256,git_blob:r.git_blob,bytes:r.bytes})),H.sha1Bytes,H.utf8Bytes));
 ok("all checkout tree consumers",index.git_tree===plan.checkout_payload_tree&&index.git_tree===transport.checkout.git_tree&&plan.checkout_payload_count===44&&transport.checkout.unique_payloads===44);
 ok("checkout byte limits",index.total_payload_bytes===expected.reduce((n,r)=>n+r.bytes,0)&&index.maximum_payload_bytes===3154488&&transport.checkout.total_bytes===index.total_payload_bytes);
 const filePins={workflow_sha256:"workflow.yml.draft",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",prefix_full_gate_sha256:"prefix_full_gate.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",root_source_api_adoption_sha256:"reference/root_source_api_adoption.json",parent_source_inventory_sha256:"history/parent_source_inventory.json"};
 for(const[k,p]of Object.entries(filePins))ok("plan named-file digest "+k,H.describe(raw(p)).sha256===plan[k]);
 const constants={PLAN_SHA:["run_first_compile.py",H.describe(raw("plan.json")).sha256],REQUIREMENTS_SHA:["restore_inputs.py",plan.requirements_sha256],ORIGINAL_REQUIREMENTS_SHA:["restore_inputs.py",plan.requirements_sha256],CHECKOUT_INDEX_SHA:["restore_inputs.py",plan.checkout_payload_index_sha256],CHECKOUT_TREE:["restore_inputs.py",index.git_tree],DOWNLOADER_SHA:["restore_inputs.py",plan.artifact_downloader_sha256],RUNTIME_RESTORER_SHA:["restore_inputs.py",plan.runtime_restorer_sha256]};
 for(const[name,[p,want]]of Object.entries(constants)){const m=raw(p).match(new RegExp("^"+name+" = '([^']+)'","m"));ok("actual named-file constant "+name,!!m&&m[1]===want);}
 ok("actual checkout index byte constant",raw("restore_inputs.py").includes("CHECKOUT_INDEX_BYTES = "+H.describe(raw("checkout_payload_index.json")).bytes));
 ok("exact helper aliases present",H.describe(raw("helpers/download_bootstrap_artifacts.py")).sha256===plan.artifact_downloader_sha256&&H.describe(raw("helpers/restore_runtime_portable.py")).sha256===plan.runtime_restorer_sha256);
 for(const row of plan.compile_source_files){const p=H.describe(raw("compile_source/"+row.path));ok("compile packet file "+row.path,p.sha256===row.sha256&&p.bytes===row.bytes);}
 ok("exact seven compile source roles",plan.compile_source_files.length===7&&new Set(plan.compile_source_files.map(r=>r.path)).size===7);
 for(const k of ["source_sha256","source_bytes","endpoint_count","endpoints","accepted_dependencies","required_dependencies","pending_full_dependencies","target_closure","protected_paths"])ok("compile contract "+k,same(contract[k],plan[k]));
 for(const k of ["harness_sha256","execution_inputs_sha256","inventory_sha256","endpoint_plan_sha256","requirements_sha256","accepted_import_receipt_sha256"])ok("compile contract digest "+k,contract[k]===plan[k]);
 ok("strict unchanged limits",plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&contract.compiler_timeout_seconds===60&&contract.address_space_limit_bytes===8589934592);
 ok("new target exactly once",plan.hosted_target_compile_limit===1&&plan.module_count===1&&plan.endpoint_count===3);
 ok("same-target fresh command",same(plan.compiler_command,["python3","-B","native_lookup_clause_capture/first_compile/harness/compile_new_module.py",L.module,"--group","NativeLookupClauseCapture","--seconds","60","--stack-kib","262144"]));
 ok("postcompile snapshot size guard",raw("run_first_compile.py").includes("checked(stage / 'source.lean.snapshot', plan['source_sha256'], 22032)"));
 ok("postcompile installed size guard",raw("run_first_compile.py").includes("checked(TARGET, plan['source_sha256'], 22032)"));
 ok("both endpoint-count consumers",raw("run_first_compile.py").includes("review['endpoint_count'] == 3")&&raw("run_first_compile.py").includes("plan['endpoint_count'] == 3"));
 ok("new exact endpoint list consumer",raw("run_first_compile.py").includes("plan['endpoints'] == ['"+L.endpoints.join("','")+"']"));
 ok("source review before provider context",raw("run_first_compile.py").indexOf("need(plan['source_api_review_pending'] is False")<raw("run_first_compile.py").indexOf("workspace, parent_inventory, provenance = context("));
 const fn=(s,name)=>{const start=s.indexOf("\ndef "+name+"(");if(start<0)return null;let end=s.indexOf("\ndef ",start+1);return s.slice(start,end<0?s.length:end);};
 ok("genuine Prefix FULL gate body unchanged",fn(raw("run_first_compile.py"),"require_prefix_full")===fn(O.raw["run_first_compile.py"],"require_prefix_full"));
 ok("provider HTTP method body unchanged",fn(raw("run_first_compile.py"),"api")===fn(O.raw["run_first_compile.py"],"api"));
 const provider=s=>s.slice(s.indexOf("    commit = api("),s.indexOf("\ndef sanitized_environment"));
 ok("provider identity and single-run gate unchanged",provider(raw("run_first_compile.py"))===provider(O.raw["run_first_compile.py"]));
 ok("no payload fallback or retry",transport.local_copy.no_network_fallback===true&&transport.local_copy.no_retry===true&&transport.checkout.grafted_existing_git_ids===true);
 for(const[path,d]of Object.entries(O.derivations)){let f=O.raw[path];for(const e of d.edits){ok("derivation multiplicity "+path+" "+d.edits.indexOf(e),f.split(e.from).length-1===e.count);f=f.split(e.from).join(e.to);}ok("forward exact "+path,f===raw(path));let r=raw(path);for(const e of [...d.edits].reverse())r=r.split(e.to).join(e.from);ok("inverse exact "+path,r===O.raw[path]);pin("derived program "+path,raw(path),d.derived);}
 ok("bounded 23-role producer",O.stdoutContract.role_count===23&&O.stdoutContract.maximum_file_bytes===4194304&&O.stdoutContract.maximum_total_bytes===16777216&&O.stdoutContract.maximum_original_utf8_bytes===67108864&&O.stdoutContract.chunk_bytes===3072);
 ok("new workflow permissions unchanged",raw("workflow.yml.draft").includes("permissions:\n  contents: read\n  actions: read"));
 for(const key of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])ok("future actual slot null "+key,plan[key]===null);
 for(const key of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries"])ok("no repeated target or proof "+key,plan[key]===0);
 ok("no activation authority claimed",plan.execution_authorized===false&&plan.activation_owner==="Root");
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-native-lookup-clause-capture-first-compile-source-metadata-validation-v1",status:failed.length?"FAIL_SOURCE_METADATA":"PASS_SOURCE_METADATA_ONLY",checks:checks.length,failed_checks:failed.length,all_checks_pass:failed.length===0,results:checks,failed,subject_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0,ref_mutations:0};
}
