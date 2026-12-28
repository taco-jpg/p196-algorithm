return function inspectUniformCurrentData(input) {
  const rows=[], norm=x=>x===undefined?"<undefined>":Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const eq=(id,actual,expected)=>rows.push({id,status:JSON.stringify(norm(actual))===JSON.stringify(norm(expected))?"PASS":"FAIL",actual:norm(actual),expected:norm(expected)});
  const yes=(id,value)=>eq(id,Boolean(value),true), files=input.files, env=input.envelopes, get=p=>env[p].data, raw=p=>env[p].raw, pin=p=>files[p].pin;
  const by=(a,k)=>Object.fromEntries(a.map(x=>[x[k],x])), simple=p=>({path:p.path,sha256:p.sha256,bytes:p.bytes});
  const plan=get("plan.json"), contract=get("compile_source/first_compile_contract.json"), req=get("requirements.json"), inputs=get("compile_source/harness/execution_inputs.json"), inv=get("compile_source/harness/import_inventory.json"), receipt=get("accepted_imports.json"), sourceInv=get("reference/accepted_source_inventory.json"), binding=get("dependency_binding.json"), ac=get("acceptance_contracts.json"), peer=get("compile_source/independent_source_API_review.json"), root=get("reference/current_Root_source_API_review.json"), index=get("checkout_payload_index.json"), transport=get("checkout_transport_contract.json"), shape=get("expected_official_protection_shape.json"), parent=get("history/parent_source_inventory.json");
  const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/uniform_residue_parity_data_0001/first_compile",MODULE="P196.FoldedDFAMonitor.NativeRefinements.UniformResidueParityData0001",CORE="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core",TARGET=ROOT+"/anchored_successor_normalization/native/lean/"+MODULE.replaceAll(".","/")+".lean", STAGE="/tmp/p196_uniform_residue_parity_data_0001_first_compile_staging/UniformResidueParityData0001/attempt_0001";
  try {
    for(const [label,c,r,p] of [["peer",ac.source_api,peer,"compile_source/independent_source_API_review.json"],["Root",ac.Root_source_api,root,"reference/current_Root_source_API_review.json"]]){
      for(const [k,v] of Object.entries(c.required_fields)){eq("api_consumers/"+label+"/"+k,r[k],v);eq("api_types/"+label+"/"+k,Array.isArray(r[k])?"array":r[k]===null?"null":typeof r[k],Array.isArray(v)?"array":v===null?"null":typeof v);}
      eq("api_descriptor/"+label,c.actual_review,{path:p,sha256:pin(p).sha256,bytes:pin(p).bytes});
    }
    const sourcePin=pin("compile_source/UniformResidueParityData0001.lean.txt");
    eq("api_pair/Root_exact_source",root.source,sourcePin);
    for(const k of ["bytes","sha256","git_blob"])eq("api_pair/peer_exact_source/"+k,peer.source[k],sourcePin[k]);
    eq("api_pair/subject",peer.subject_commit,plan.compile_preparation_commit);
    eq("api_pair/source_commit",peer.source.commit,plan.compile_preparation_commit);
    eq("api_pair/Root_literal_commit",root.Root_literal_review.commit,plan.compile_preparation_commit);
    eq("api_pair/Root_peer_commit",root.independent_review.commit,plan.source_api_review_commit);
    for(const k of ["bytes","sha256","git_blob"])eq("api_pair/Root_peer_pin/"+k,root.independent_review.record[k],pin("compile_source/independent_source_API_review.json")[k]);
    yes("api_pair/distinct_raw",raw("compile_source/independent_source_API_review.json")!==raw("reference/current_Root_source_API_review.json"));
    for(const [n,v] of [["plan",plan],["contracts",ac],["binding",binding]])eq("api_pair/"+n+"/roles_alias",v.source_API_roles_alias_one_exact_Root_record,false);
    eq("api_pair/authority_count",plan.source_API_unique_authority_count,2);
    eq("api_pair/public_declarations",root.public_declarations,peer.public_declarations);
    eq("api_pair/declarations_count",peer.public_declarations.length,5);
    eq("api_pair/definitions",peer.adopted_literal_shape.public_definitions,4);
    eq("api_pair/theorems",peer.adopted_literal_shape.public_theorems,1);
    eq("api_pair/endpoints",root.ordered_audit_endpoints,plan.endpoints);
    eq("api_pair/peer_endpoints",peer.ordered_audit_endpoints,plan.endpoints);
    eq("api_pair/Root_direct_import",root.source_imports,[CORE]);
    eq("api_pair/peer_direct_import",peer.source_imports,[CORE]);
    eq("api_pair/Root_status",root.source_status,"UNCOMPILED");
    eq("api_pair/peer_status",peer.proof_status,"UNCOMPILED");
    eq("api_pair/root_checks",[root.Root_current_checks,root.failures],[24,0]);
    eq("api_pair/peer_checks",[peer.current_static_checks.passed,peer.current_static_checks.failed],[38,0]);
    eq("api_pair/permission",root.first_compile_permitted_after_separate_operations_review,true);
    eq("api_pair/peer_activation",peer.activation_authorized,false);
    eq("api_pair/nonacceptance",[root.full_kernel_acceptance,peer.full_kernel_acceptance,peer.compiler_or_kernel_acceptance],[false,false,false]);
    eq("api_pair/no_execution",[root.target_compiler_calls,root.kernel_calls,root.finite_check_calls],[0,0,0]);
    eq("api_pair/null_actuals",[root.actual_axioms,peer.actual_axioms,peer.actual_source_commit,peer.actual_run_id,peer.actual_job_id],[null,null,null,null,null]);
    eq("api_pair/no_new_claim",[root.novel_mathematical_claim,peer.novel_mathematical_claim,root.source_code_changed,peer.source_code_changed],[false,false,false,false]);
    eq("binding/status",binding.status,"BOUND_ACCEPTED_CORE_IMPORTS");
    eq("binding/source_pending",binding.source_api_review_pending,false);
    eq("binding/source_commit",binding.source_commit,plan.compile_preparation_commit);
    eq("binding/source_review",binding.source_api_review,ac.source_api.actual_review);
    eq("binding/root_review",binding.Root_source_api_review,ac.Root_source_api.actual_review);
    eq("binding/root_commit",binding.Root_source_API_commit,plan.Root_source_API_commit);
    eq("binding/inventory_hash",binding.runtime_inventory_sha256,pin("compile_source/harness/import_inventory.json").sha256);
    eq("binding/source_inventory_hash",binding.original_source_inventory_sha256,pin("reference/accepted_source_inventory.json").sha256);
    eq("binding/receipt_hash",binding.accepted_import_receipt_sha256,pin("accepted_imports.json").sha256);
    const donorRows=by(input.donor_inventory.modules,"module"), sourceRows=by(sourceInv.modules,"module"), invRows=by(inv.modules,"module");
    eq("import/current_count",[inv.modules.length,Object.keys(invRows).length,sourceInv.modules.length], [13,13,13]);
    eq("import/old_donor_count",Object.keys(donorRows).length,13);
    eq("import/current_names",Object.keys(invRows).sort(),Object.keys(donorRows).sort());
    const expected={}, pins={};
    for(const [name,row] of Object.entries(invRows)){
      eq("import/"+name+"/row_matches_source_inventory",row,sourceRows[name]);
      eq("import/"+name+"/row_matches_accepted_donor",row,donorRows[name]);
      eq("import/"+name+"/canonical_source",row.source,"anchored_successor_normalization/native/lean/"+name.replaceAll(".","/")+".lean");
      eq("import/"+name+"/canonical_object",row.object,"anchored_successor_normalization/native/lean/"+name.replaceAll(".","/")+".olean");
      for(const role of ["source","object"]){
        const p=ROOT+"/"+row[role];
        yes("import/"+name+"/"+role+"/size_positive",Number.isSafeInteger(row[role+"_bytes"])&&row[role+"_bytes"]>0);
        yes("import/"+name+"/"+role+"/sha_shape",/^[0-9a-f]{64}$/.test(row[role+"_sha256"]));
        yes("import/"+name+"/"+role+"/unique_path",!Object.hasOwn(expected,p));
        expected[p]={path:p,sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]};
      }
      pins[name]={source:row.source_sha256,object:row.object_sha256};
    }
    const reached=new Set(),todo=[...inv.direct_p196_imports];let graphClosed=true;
    while(todo.length){const n=todo.pop();if(reached.has(n))continue;if(!invRows[n]){graphClosed=false;continue;}reached.add(n);todo.push(...invRows[n].direct_p196_imports);}
    eq("import/direct",[inv.direct_p196_imports,sourceInv.direct_p196_imports],[[CORE],[CORE]]);
    eq("import/closed_graph",graphClosed,true);
    eq("import/closure_names",[...reached].sort(),Object.keys(invRows).sort());
    eq("import/target_absent",reached.has(MODULE),false);
    eq("import/binding_pins",binding.accepted_module_pins,pins);
    eq("import/aliases",[inv.source_path_aliases,binding.source_path_aliases],[[],[]]);
    eq("import/receipt_rows",by(receipt.protected_files,"path"),expected);
    eq("import/receipt_counts",[receipt.protected_files.length,receipt.accepted_dependency_modules,receipt.target_closure_modules],[26,13,14]);
    eq("import/receipt_source_inventory",receipt.source_inventory_sha256,pin("reference/accepted_source_inventory.json").sha256);
    eq("import/current_inventory_counts",[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],[13,13,0,14]);
    eq("import/current_source_inventory_counts",[sourceInv.accepted_import_module_count,sourceInv.pending_import_module_count,sourceInv.target_closure_module_count],[13,0,14]);
    const donorManifest=by(input.donor_manifest.files,"path");
    for(const p of ["reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json"]){const d=donorManifest[p];eq("adopted_unchanged_evidence/"+p,pin(p),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});}
    const tools=[
      [ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",8880,plan.runtime.compiler_sha256],
      [ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker",154840392,plan.runtime.checker_sha256]];
    for(const [p,bytes,sha256] of tools)expected[p]={path:p,bytes,sha256};
    const evidence=[
      ["accepted_imports.json","accepted_imports.json"],
      ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
      ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
      ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
      ["source_api_review.json","compile_source/independent_source_API_review.json"],
      ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
      ["reviewed_input/UniformResidueParityData0001.lean.txt","compile_source/UniformResidueParityData0001.lean.txt"]];
    for(const [dest,p] of evidence)expected[D+"/"+dest]={path:D+"/"+dest,sha256:pin(p).sha256,bytes:pin(p).bytes};
    eq("protection/expected_35",Object.keys(expected).length,35);
    eq("protection/execution_map",by(inputs.protected_files,"path"),expected);
    eq("protection/restoration_map",by(req.destinations.map(simple),"path"),expected);
    eq("protection/counts",[req.required_paths,req.distinct_payloads,req.destinations.length,Object.keys(req.contents).length,inputs.protected_files.length],[35,35,35,35,35]);
    eq("protection/requirements_status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");
    eq("protection/execution_status",inputs.status,"FROZEN_ACCEPTED_IMPORTS_ONLY");
    eq("protection/pending_flags",[req.source_api_review_pending,inputs.source_api_review_pending],[false,false]);
    eq("protection/13_14",[req.accepted_dependencies,req.target_closure,inputs.dependency_count,inputs.complete_closure_count],[13,14,13,14]);
    eq("protection/inputs_requirements_hash",inputs.requirements_sha256,pin("requirements.json").sha256);
    eq("protection/inputs_inventory_hash",inputs.import_inventory_sha256,pin("compile_source/harness/import_inventory.json").sha256);
    const donorReq=input.donor_requirements;
    for(const row of req.destinations){
      const c=req.contents[row.content_key];
      eq("content/"+row.path+"/pin",{sha256:c?.sha256,bytes:c?.bytes},{sha256:row.sha256,bytes:row.bytes});
      eq("content/"+row.path+"/key",row.content_key,row.sha256);
      yes("content/"+row.path+"/allowed_kind",["git_blob","artifact_member","runtime_manifest_field"].includes(c?.kind));
      if(row.path.startsWith(ROOT+"/anchored_successor_normalization/")){
        eq("content/"+row.path+"/unchanged_accepted_locator",c,donorReq.contents[row.content_key]);
      }
    }
    eq("content/required_bytes",req.destinations.reduce((n,r)=>n+r.bytes,0),req.required_bytes);
    eq("content/unique_bytes",Object.values(req.contents).reduce((n,r)=>n+r.bytes,0),req.unique_bytes);
    eq("content/only_existing_artifacts",req.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]);
    eq("content/unchanged_artifacts",req.artifacts,donorReq.artifacts);
    eq("content/runtime",req.runtime,plan.runtime);
    eq("content/runtime_unchanged",req.runtime,donorReq.runtime);
    eq("protection/no_target_object",Object.hasOwn(expected,TARGET.replace(/\.lean$/,".olean")),false);
    eq("protection/new_object_flag",req.new_target_object_in_inputs,false);
    const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes}));
    eq("checkout/rows",by(index.entries,"sha256"),by(gitRows,"sha256"));
    eq("checkout/count",index.entries.length,20);
    eq("checkout/total",index.entries.reduce((n,r)=>n+r.bytes,0),1347852);
    eq("checkout/maximum",Math.max(...index.entries.map(r=>r.bytes)),800836);
    eq("checkout/tree",[index.git_tree,transport.checkout.git_tree],[plan.checkout_payload_tree,plan.checkout_payload_tree]);
    eq("checkout/requirements_pin",index.origin_requirements,{path:"requirements.json",sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes});
    for(const r of index.entries)eq("checkout/file/"+r.sha256,pin("checkout_payloads/"+r.sha256),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
    eq("checkout/no_fallback",[plan.checkout_network_fallback,transport.network_fallback],[false,false]);
    eq("checkout/no_current_network",[plan.checkout_http_calls,transport.git_payload_HTTP_calls],[0,0]);
    eq("official_shape/original",by(shape.original_fixed_files,"path"),expected);
    eq("official_shape/counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
    eq("official_shape/original_paths",shape.original_fixed_paths.slice().sort(),Object.keys(expected).sort());
    const extra=[
      TARGET,TARGET.replace(/\.lean$/,".olean"),
      ...["receipt.json","started.json","source.lean.snapshot","module.olean","compiler.log","mirrors.json"].map(x=>STAGE+"/"+x),
      ...["compiled_only_report.json","compile_invocation.json"].map(x=>D+"/hosted_first_compile/"+x),
      ...["first_compile_installation.json","harness/compile_new_module.py","harness/execution_inputs.json","harness/import_inventory.json","harness/endpoint_plan.json","first_compile_contract.json","hosted_runtime/NATIVE_RUNTIME_READY.json"].map(x=>D+"/"+x),
      ...["plan.json","source_manifest.json","dispatch.json","independent_hosted_review.json","official/run_same_object.py","official/replay_owned_module.py"].map(x=>"$GITHUB_WORKSPACE/"+plan.package+"/"+x)];
    eq("official_shape/new_paths",shape.newly_bound_paths.map(x=>x.path),extra);
    eq("official_shape/disjoint_union_size",new Set([...Object.keys(expected),...extra]).size,58);
    for(const row of shape.newly_bound_paths)eq("official_shape/future_binding/"+row.path,{sha256:row.sha256,bytes:row.bytes,identity_binding:row.identity_binding},{sha256:null,bytes:null,identity_binding:"BOUND_FROM_EXACT_CURRENT_FILES_BEFORE_FIRST_OFFICIAL_STAGE"});
    eq("official_shape/symbolic_not_actual",shape.workspace_is_symbolic_until_original_predecode_binding,true);
    eq("parent/commit",parent.commit,plan.compile_preparation_commit);
    eq("parent/prefix",parent.prefix,plan.parent_source_prefix);
    eq("parent/count",[parent.files.length,parent.file_count,plan.parent_source_files],[4,4,4]);
    eq("parent/readback_rows",parent.files,get("readback/parent_source_publication.json").files);
    eq("parent/source_row",parent.files.find(x=>x.path==="UniformResidueParityData0001.lean"),{path:"UniformResidueParityData0001.lean",...sourcePin});
    eq("parent/required_set",parent.files.map(x=>x.path).sort(),["Root_source_review.json","UniformResidueParityData0001.lean","bounded_prior_art_response.json","source_literal_checks.json"].sort());
    for(const r of plan.compile_source_files){const p="compile_source/"+r.path;eq("compile_materialization/"+r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},pin(p));}
    eq("compile_materialization/count",plan.compile_source_files.length,7);
    eq("compile_contract/source_api_status",contract.source_review_status,peer.status);
    eq("compile_contract/source_api_hash",contract.source_review_sha256,pin("compile_source/independent_source_API_review.json").sha256);
    eq("compile_contract/source_boundary",contract.source_boundary_commit,parent.commit);
    eq("compile_contract/module",contract.module,MODULE);
    eq("compile_contract/counts",[contract.accepted_dependencies,contract.target_closure,contract.protected_paths,contract.endpoint_count],[13,14,35,1]);
    eq("compile_contract/resources",[contract.compiler_timeout_seconds,contract.address_space_limit_bytes,contract.lean_threads,contract.stack_kib,contract.warning_as_error],[120,8589934592,1,262144,true]);
    eq("compile_contract/official_resources",contract.official_timeout_by_stage,{official_kernel_replay:120,imported_axiom_audit:60});
    eq("endpoint_plan/order",get("compile_source/harness/endpoint_plan.json").endpoints.map(x=>x.qualified_name),plan.endpoints);
    eq("endpoint_plan/count",get("compile_source/harness/endpoint_plan.json").endpoint_count,1);
    const named=get("metadata/named_dispatch_fields.json");
    eq("dispatch/27",named.bindings.length,27);
    for(const row of named.bindings){
      if(row.path==="source_manifest.json"){eq("dispatch/manifest_runtime_identity",row.identity,null);continue;}
      eq("dispatch/current/"+row.field,row.identity,pin(row.path));
      eq("dispatch/coordinator_consumes/"+row.field,raw("run_first_compile.py").includes("'"+row.field+"': "+row.expression),true);
    }
    const pairs=[["download_bootstrap_artifacts.py","helpers/download_bootstrap_artifacts.py"],["restore_runtime_portable.py","helpers/restore_runtime_portable.py"]];
    for(const [a,b] of pairs)eq("bootstrap/alias/"+a,pin(a),pin(b));
    eq("bootstrap/runtime_helper",plan.runtime.restorer_sha256,pin("restore_runtime_portable.py").sha256);
    eq("source_alias/current_bytes",root.source,sourcePin);
    eq("source_scope/no_new_math",root.novel_mathematical_claim,false);
    eq("source_scope/no_old_literal_replay",get("metadata/compatibility_contracts.json").prior_numeric_literal_comparisons_replayed,0);
    eq("intake_known_finding/future_endpoint_count",get("original_intake_contract.json").sequence[5].includes("fresh one-endpoint audit"),true);
  } catch(error) {
    rows.push({id:"checker_exception",status:"FAIL",error_class:error.name,message:String(error.message)});
  }
  return {schema:"p196.independent.uniform_residue_parity.current_data_consumer_checks.v1",scope:"Current immutable metadata and source-text relationships only. Accepted donor proofs, NativeCNF validator, literal certificates and subject programs are not executed.",rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,subject_calls:0,prior_validators_replayed:0};
};
