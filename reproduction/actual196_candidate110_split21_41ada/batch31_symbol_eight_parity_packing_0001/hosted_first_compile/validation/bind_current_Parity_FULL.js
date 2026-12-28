function bindGenuineParityFULL(full, dep, donor, H) {
 const d=full.data,rows=[],stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x),equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const add=(id,a,b)=>{const ok=equal(a,b);rows.push({id,pass:ok,actual:a,expected:b});};
 add("schema",d.schema,"p196.root.parity4595.actual_FULL_adoption.v1");
 add("status",d.status,"FULL_STRICT_COMPILER_SAME_OBJECT_KERNEL_FRESH_AXIOM_AUDIT_ACCEPTED");
 add("accepted module",d.module,dep.module);
 for(const [key,v]of Object.entries({source_only:false,compiled:true,full_kernel_acceptance:true,whole_object_uploaded:true,accepted_imports:13,total_closure:14,original_requests:1,observer_invocations:1,decoder_invocations:1,archive_requests:0,all_intake_scopes_permanently_closed:true,accepted_imports_recompiled:0,accepted_proofs_replayed:0,canonical_Core_DFA_binding:false,numeric_adapter_accepted:false,global_Closed_Safe_labeling:false,original196_seed_bridge:false}))add(key,d[key],v);
 for(const [name,pin]of [["source",dep.source],["compiled_object",dep.object]])for(const k of ["bytes","sha256","git_blob"])add(name+"."+k,d[name][k],pin[k]);
 add("source custody commit",d.source.commit,dep.custody.commit);
 add("object custody commit",d.compiled_object.commit,dep.custody.commit);
 add("object custody path",d.compiled_object.path,dep.custody.prefix+"/"+dep.custody.object_path);
 add("actual source",d.actual.source_commit,"c6e46904b9ec082d4a097e1fc3fbf913fb02d09d");
 add("actual parent",d.actual.source_parent,"08a9ba3cb702174849fae3f2fc5f1071e87e3659");
 add("actual run",d.actual.run_id,52234115397);add("actual job",d.actual.job_id,161528386393);
 add("actual attempt",d.actual.run_attempt,1);add("actual event",d.actual.event,"push");
 add("ordered endpoints",d.ordered_endpoints,donor.plan.endpoints);
 const closure=Object.fromEntries([...donor.inputs.inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]),[dep.module,{source:dep.source.sha256,object:dep.object.sha256}]]);
 add("exact current fourteen-module closure",d.complete_closure,closure);
 add("compiler accepted",d.compiler.status,"COMPILER_SUCCESS");
 add("compiler returncode",d.compiler.returncode,0);add("kernel returncode",d.same_object_kernel.returncode,0);
 add("audit returncode",d.fresh_imported_axiom_audit.returncode,0);
 add("kernel does not recompile",d.same_object_kernel.source_recompiled,false);
 add("source snapshot exact",d.compiler.source_snapshot_exact,true);add("whole object verified",d.compiler.object_complete_binary_identity_verified,true);
 add("compiler pin",d.runtime.compiler_sha256,donor.plan.runtime.compiler_sha256);
 add("checker pin",d.runtime.checker_sha256,donor.plan.runtime.checker_sha256);
 add("runtime manifest",d.runtime.restored_runtime_manifest_sha256,donor.plan.runtime.manifest_sha256);
 add("complete original maps",d.protection.before_and_after_exact,true);
 const failed=rows.filter(r=>!r.pass);
 const keys=["source_only","compiled","full_kernel_acceptance","whole_object_uploaded","accepted_imports","total_closure","complete_closure","ordered_endpoints","ordered_axioms","original_requests","observer_invocations","decoder_invocations","archive_requests","all_intake_scopes_permanently_closed","accepted_imports_recompiled","accepted_proofs_replayed","canonical_Core_DFA_binding","numeric_adapter_accepted","global_Closed_Safe_labeling","original196_seed_bridge"];
 const required=keys.map(k=>({path:[k],value:d[k]}));
 for(const path of [["actual","source_commit"],["actual","source_parent"],["actual","run_id"],["actual","job_id"],["actual","run_attempt"],["compiler","status"],["compiler","returncode"],["compiler","source_snapshot_exact"],["compiler","object_complete_binary_identity_verified"],["same_object_kernel","returncode"],["same_object_kernel","source_recompiled"],["fresh_imported_axiom_audit","returncode"],["runtime","compiler_sha256"],["runtime","checker_sha256"],["runtime","restored_runtime_manifest_sha256"],["protection","before_and_after_exact"]])required.push({path,value:path.reduce((v,k)=>v[k],d)});
 const contract={required_schema:d.schema,required_status:d.status,full_acceptance_selector:["full_kernel_acceptance"],module_selector:["module"],required_selectors:required,
 source_identity_selectors:{bytes:["source","bytes"],sha256:["source","sha256"],git_blob:["source","git_blob"]},
 object_identity_selectors:{bytes:["compiled_object","bytes"],sha256:["compiled_object","sha256"],git_blob:["compiled_object","git_blob"]}};
 return {schema:"p196.packing8116.current_Parity_FULL_consumption.v1",status:failed.length?"FAIL_CURRENT_FULL_BINDING":"PASS_CURRENT_GENUINE_PARITY_FULL_BINDING",
 checks:rows,passed:rows.length-failed.length,failed:failed.length,contract,full_record:full.pin,full_commit:full.commit,
 adopted_actual_comparisons:997,adopted_Root_fields:64,adopted_Root_bindings:24,prior_actual_comparisons_replayed:0,subject_calls:0};
}