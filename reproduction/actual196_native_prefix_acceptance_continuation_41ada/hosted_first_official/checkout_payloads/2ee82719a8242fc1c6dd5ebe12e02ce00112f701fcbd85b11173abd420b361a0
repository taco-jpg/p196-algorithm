function buildPrograms(N,H){
 const j=x=>JSON.stringify(x,null,2)+"\n",scope=x=>{let s=JSON.stringify(x);for(const[a,b]of N.replacements)s=s.split(a).join(b);return JSON.parse(s);},pin=p=>H.describe(N.rawNew[p]);
 const oldPlan=N.base["plan.json"];
 function derive(path,extra){
  const before=N.parentRaw[path];let s=before;const ops=[];
  const change=(a,b,why,count=null)=>{const n=s.split(a).length-1;if(n<1||(count!==null&&n!==count))throw Error(path+": "+why+" found "+n);s=s.split(a).join(b);ops.push({before:a,after:b,reason:why,count:n});};
  for(const[a,b]of N.replacements)if(s.includes(a))change(a,b,"new target scope: "+a);
  extra(change);
  let inverse=s;for(const x of [...ops].reverse()){const n=inverse.split(x.after).length-1;if(n!==x.count)throw Error(path+": inverse "+x.reason+" found "+n);inverse=inverse.split(x.after).join(x.before);}
  if(inverse!==before)throw Error("inverse bytes "+path);
  N.rawNew[path]=s;N.derivations[path]={schema:"p196-prefix-first-compile-exact-source-derivation-v1",parent_commit:N.parent_operations,parent_path:N.parent_operations_prefix+"/"+path,parent:H.describe(before),current:pin(path),operation_count:ops.length,replacement_count:ops.reduce((a,x)=>a+x.count,0),operations:ops,exact_inverse:true,subject_calls:0};
 }
 derive("compile_source/harness/compile_new_module.py",change=>{
  change(oldPlan.accepted_import_receipt_sha256,pin("accepted_imports.json").sha256,"current accepted import receipt",1);
  change(oldPlan.execution_inputs_sha256,pin("compile_source/harness/execution_inputs.json").sha256,"current execution inputs",1);
 });
 const contract=scope(N.base["compile_source/first_compile_contract.json"]);Object.assign(contract,{source_boundary_commit:N.source_commit,source_sha256:N.sourcePin.sha256,source_bytes:N.sourcePin.bytes,source_review_sha256:N.source_peer_pin.sha256,source_review_status:N.source_peer.status,harness_sha256:pin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:pin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:pin("compile_source/harness/endpoint_plan.json").sha256,requirements_sha256:pin("requirements.json").sha256,accepted_import_receipt_sha256:pin("accepted_imports.json").sha256,endpoints:N.endpoints,source_api_review_pending:false});
 N.contract=contract;N.rawNew["compile_source/first_compile_contract.json"]=j(contract);
 derive("install_new_source.py",change=>{
  change(oldPlan.compile_contract_sha256,pin("compile_source/first_compile_contract.json").sha256,"current exact compile contract",1);
  change(oldPlan.compile_preparation_commit,N.source_commit,"actual reviewed source subject commit",1);
  change(oldPlan.source_sha256,N.sourcePin.sha256,"current exact target source",1);
 });
 derive("require_actual_dependencies.py",change=>{
  change("14359","17527","both new source byte guards",2);
  change("p196-native-prefix-acceptance-continuation-source-import-inventory-v1","p196-native-prefix-acceptance-continuation-import-inventory-v1","actual current source inventory schema",1);
 });
 derive("print_retained_diagnostics.py",()=>{});
 derive("workflow.yml.draft",()=>{});
 derive("restore_inputs.py",change=>{
  change(oldPlan.requirements_sha256,pin("requirements.json").sha256,"current requirements and index origin",2);
  change(oldPlan.checkout_payload_index_sha256,pin("checkout_payload_index.json").sha256,"current checkout index",1);
  change("CHECKOUT_INDEX_BYTES = "+H.describe(N.parentRaw["checkout_payload_index.json"]).bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,"current checkout index bytes",1);
  change(oldPlan.checkout_payload_tree,N.checkoutTree,"current exact checkout payload tree",1);
  change("== "+N.base["checkout_payload_index.json"].total_payload_bytes+" and","== "+N.checkoutIndex.total_payload_bytes+" and","current exact checkout total bytes",1);
 });
 const plan=scope(oldPlan);
 Object.assign(plan,{branch:N.branch,workflow_path:N.workflow,workflow_sha256:pin("workflow.yml.draft").sha256,package:N.prefix,parent_source_prefix:N.source_prefix,compile_preparation_commit:N.source_commit,parent_source_inventory_sha256:pin("history/parent_source_inventory.json").sha256,parent_source_files:41,module:N.module,source_sha256:N.sourcePin.sha256,source_bytes:N.sourcePin.bytes,endpoints:N.endpoints,source_api_review_sha256:N.source_peer_pin.sha256,source_preparation_review_sha256:N.source_peer_pin.sha256,source_api_review_pending:false,harness_sha256:pin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:pin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:pin("compile_source/harness/endpoint_plan.json").sha256,compile_contract_sha256:pin("compile_source/first_compile_contract.json").sha256,dependency_guard_sha256:pin("require_actual_dependencies.py").sha256,dependency_binding_sha256:pin("dependency_binding.json").sha256,acceptance_contracts_sha256:pin("acceptance_contracts.json").sha256,accepted_import_receipt_sha256:pin("accepted_imports.json").sha256,requirements_sha256:pin("requirements.json").sha256,restorer_sha256:pin("restore_inputs.py").sha256,installer_sha256:pin("install_new_source.py").sha256,source_preparation_review_role:"Exact accepted source/API review for the new prefix and acceptance continuation",operations_parent_commit:N.parent_operations,operations_parent_review_sha256:N.operations_peer_pin.sha256,accepted_import_source_inventory_sha256:pin("reference/accepted_source_inventory.json").sha256,checkout_payload_index_sha256:pin("checkout_payload_index.json").sha256,checkout_transport_contract_sha256:pin("checkout_transport_contract.json").sha256,checkout_payload_tree:N.checkoutTree,checkout_payload_count:37,checkout_payload_bytes:N.checkoutIndex.total_payload_bytes,checkout_original_records_unchanged:false,accepted_source_object_pairs_unchanged:true,constructor_is_not_an_import:true,activation_precondition:N.activationHold});
 plan.stdout_diagnostic={...plan.stdout_diagnostic,sha256:pin("print_retained_diagnostics.py").sha256};
 plan.compile_source_files=oldPlan.compile_source_files.map(row=>{const name=row.path.replace("Seed196Constructor","PrefixAcceptanceContinuation");return {path:name,sha256:pin("compile_source/"+name).sha256,bytes:pin("compile_source/"+name).bytes};});
 N.plan=plan;N.rawNew["plan.json"]=j(plan);
 derive("run_first_compile.py",change=>{
  change("PLAN_SHA = '"+H.describe(N.parentRaw["plan.json"]).sha256+"'","PLAN_SHA = '"+pin("plan.json").sha256+"'","current named hosted plan digest",1);
  change("len(parent_inventory['files']) == 31","len(parent_inventory['files']) == 41","exact forty-one current source preparation paths",1);
  change("All thirty-one unchanged reviewed constructor source-preparation files","All forty-one unchanged reviewed prefix-continuation source-preparation files","accurate source preparation scope label",1);
  change("plan['source_sha256'], 14359","plan['source_sha256'], 17527","both actual target postcompile byte guards",2);
 });
 return N;
}
