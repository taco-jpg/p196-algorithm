function validateNativeRepairData(S,V,Q,H){
 const checks=[],check=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);},canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}",eq=(a,b,l)=>check(canon(a)===canon(b),l),pin=p=>S.rawNew[p]!==undefined?H.describe(S.rawNew[p]):S.aliases[p];
 eq(H.describe(S.rawNew["compile_source/NativeSuccessorNormalization.lean.txt"]),S.sourcePin,"Exact repaired source");check(S.sourcePin.bytes===14005,"Current source bytes");
 eq(S.sourcePeer.pin,H.describe(S.rawNew["compile_source/independent_source_API_review.json"]),"Genuine source peer bytes");
 for(const[k,v]of Object.entries(S.acceptanceContracts.source_api.required_fields))eq(S.sourcePeer.value[k],v,"Consumed source peer "+k);
 check(S.sourcePeer.value.status===Q.request.required_status&&S.sourcePeer.value.reviewed_commit===Q.commit,"Repair-specific source peer subject");
 eq(S.inventory.modules,V.inventory.modules,"Thirteen unchanged module rows");eq(S.inventory.modules,Q.inventory.modules,"Current source inventory rows");
 const byName=Object.fromEntries(S.inventory.modules.map(r=>[r.module,r])),todo=[...S.inventory.direct_p196_imports],seen=new Set();
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;check(!!byName[n],"Closure "+n);seen.add(n);todo.push(...byName[n].direct_p196_imports);}
 eq(S.inventory.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"],"Only actual Core import");
 check(seen.size===13&&S.inventory.accepted_dependency_modules===13&&S.inventory.prospective_total_module_closure===14&&!seen.has(S.module),"Exact13/14 closure");
 eq(S.rawNew["accepted_imports.json"],V.rawNew["accepted_imports.json"],"Original import receipt bytes");
 const req=S.requirements,ds=req.destinations,cs=req.contents,old=V.requirements;
 for(const r of old.destinations){eq(ds.find(x=>x.path===r.path),r,"Original destination "+r.path);eq(cs[r.content_key],old.contents[r.content_key],"Original payload "+r.content_key);}
 check(ds.length===39&&new Set(ds.map(r=>r.path)).size===39&&Object.keys(cs).length===39,"Exact39 destinations/payloads");
 eq(S.inputs.protected_files,ds.map(({path,sha256,bytes})=>({path,sha256,bytes})),"All restoration inputs protected");
 check(req.required_bytes===ds.reduce((n,r)=>n+r.bytes,0)&&req.unique_bytes===Object.values(cs).reduce((n,r)=>n+r.bytes,0),"Exact input byte totals");
 for(const[dest,p]of S.evidencePaths){const row=ds.find(r=>r.path==="/workspace/scratch/41adaf5a294f/native_successor_normalization/first_compile/"+dest),v=pin(p);check(row&&row.sha256===v.sha256&&row.bytes===v.bytes&&cs[row.content_key].blob===v.git_blob,"Evidence "+dest);}
 check(S.evidencePaths.length===11,"26pairs+2tools+11evidence=39");
 const oldPaths=new Set(old.destinations.map(r=>r.path)),add=ds.filter(r=>!oldPaths.has(r.path));
 check(add.length===6&&add.filter(r=>r.path.includes("/original_failure/")).length===4&&add.filter(r=>r.path.includes("/repair1/")).length===2,"Exactly4failure+2source evidence");
 eq(req.artifacts,old.artifacts,"Unchanged runtime/common artifacts");eq(req.runtime,old.runtime,"Unchanged runtime");
 const rows=Object.values(cs).filter(r=>r.kind==="git_blob").map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq(rows,S.checkoutEntries,"Complete checkout index");check(rows.length===24&&H.treeId(rows)===S.checkoutTree,"Exact24 payload tree");
 check(S.checkoutIndex.total_payload_bytes===rows.reduce((n,r)=>n+r.bytes,0)&&S.checkoutIndex.maximum_payload_bytes===Math.max(...rows.map(r=>r.bytes)),"Checkout totals");
 eq(S.checkoutIndex.origin_requirements,{sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes},"Index origin");
 eq(S.checkoutContract.checkout.index,{path:"checkout_payload_index.json",...pin("checkout_payload_index.json")},"Transport index pin");
 for(const r of ds){const c=cs[r.content_key];check(c.sha256===r.sha256&&c.bytes===r.bytes&&r.content_key===r.sha256,"Payload "+r.path);}
 for(const[k,p]of Object.entries(S.namedPlanFiles))eq(S.plan[k],pin(p).sha256,"Plan pin "+k);
 for(const r of S.plan.compile_source_files){const p=pin("compile_source/"+r.path);check(p.sha256===r.sha256&&p.bytes===r.bytes,"Copy "+r.path);}
 check(S.plan.compile_source_files.length===7,"Seven compiler files");
 for(const[k,p]of Object.entries({source_review_sha256:"compile_source/independent_source_API_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json",original_failure_contract_sha256:"original_failure_contract.json"}))eq(S.contract[k],pin(p).sha256,"Compile contract "+k);
 eq(S.contract.source_review_status,S.sourcePeer.value.status,"Repair-specific contract");
 eq(S.acceptanceContracts.source_inventory,{path:"reference/current_repaired_source_inventory.json",sha256:pin("reference/current_repaired_source_inventory.json").sha256,bytes:pin("reference/current_repaired_source_inventory.json").bytes},"Current source inventory pin");
 eq(S.acceptanceContracts.accepted_native_cnf,V.acceptanceContracts.accepted_native_cnf,"Accepted NativeCNF unchanged");eq(S.acceptanceContracts.custody_inventory,V.acceptanceContracts.custody_inventory,"Accepted custody unchanged");
 eq(S.parentInventory.files,Object.entries(Q.expectedFiles).map(([path,p])=>({path,...p})),"Exact64 source paths");
 for(const k of ["first_timeout_seconds","per_attempt_maximum_seconds","address_space_limit_bytes","lean_threads","stack_kib","hosted_target_compile_limit","official_replays","old_import_compiles","old_proof_replays","solver_calls","native_queries"])eq(S.plan[k],V.plan[k],"Strict limit/hold "+k);
 check(S.plan.first_timeout_seconds===60&&S.plan.address_space_limit_bytes===8589934592&&S.plan.lean_threads===1&&S.plan.stack_kib===262144,"60s/8GiB/j1/262144");
 for(const key of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])check(S.plan[key]===null,"Future null "+key);
 eq(S.plan.endpoints,V.plan.endpoints,"Three qualified endpoints unchanged");
 return {status:"PASS",checks,check_count:checks.length,subject_calls:0,proof_calls:0};
}