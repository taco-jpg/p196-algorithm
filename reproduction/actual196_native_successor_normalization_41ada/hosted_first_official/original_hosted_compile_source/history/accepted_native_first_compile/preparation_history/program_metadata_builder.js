function buildNativeSuccessorPrograms(Z,H){
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),scope=x=>{let s=JSON.stringify(x);for(const[a,b]of Z.replacements)s=s.split(a).join(b);return JSON.parse(s);};
 const pin=p=>Z.rawNew[p]!==undefined?H.describe(Z.rawNew[p]):Z.aliases[p],put=(p,v)=>{Z.rawNew[p]=typeof v==="string"?v:J(v);return pin(p);},base=Z.parentBase,oldPlan=base["plan.json"];
 function derive(path,fn){
  const before=Z.parentRaw[path];let s=before,ops=[];
  function change(a,b,reason,expected=null){const count=s.split(a).length-1;if(!a||count<1||(expected!==null&&count!==expected))throw Error(path+" "+reason+" count "+count);const offsets=[];let at=0;while((at=s.indexOf(a,at))>=0){offsets.push(at);at+=a.length;}const afterOffsets=offsets.map((x,i)=>x+i*(b.length-a.length));s=s.split(a).join(b);ops.push({before:a,after:b,count,reason,offsets_before:offsets,offsets_after:afterOffsets});}
  for(const[a,b]of Z.replacements)if(s.includes(a))change(a,b,"Current owned scope "+a);
  fn(change,()=>s);
  let back=s;for(const op of [...ops].reverse())for(const at of [...op.offsets_after].reverse()){if(back.slice(at,at+op.after.length)!==op.after)throw Error("Inverse span "+path);back=back.slice(0,at)+op.before+back.slice(at+op.after.length);}
  if(back!==before)throw Error("Exact inverse "+path);
  const d={schema:"p196-native-successor-first-compile-exact-source-derivation-v1",parent_commit:Z.operations_parent,parent_path:Z.operations_parent_prefix+"/"+path,parent:H.describe(before),current:H.describe(s),operation_count:ops.length,replacement_count:ops.reduce((n,x)=>n+x.count,0),operations:ops,exact_inverse:true,subject_calls:0};
  Z.derivations[path]=d;put(path,s);put("derivations/"+path+".json",d);
 }
 derive("compile_source/harness/compile_new_module.py",change=>{
  change(oldPlan.accepted_import_receipt_sha256,pin("accepted_imports.json").sha256,"Current thirteen-pair receipt",1);
  change(oldPlan.execution_inputs_sha256,pin("compile_source/harness/execution_inputs.json").sha256,"Current thirty-three protected inputs",1);
  change("!=30","!=13","Both exact thirteen-import checks",2);
  change("!=31","!=14","Both exact fourteen-closure checks",2);
  change("!=60","!=26","Exactly twenty-six accepted source/object paths",2);
  change("!=67","!=33","Exactly thirty-three full protected paths",2);
  change("constructor","normalization","Accurate current-target diagnostic captions",5);
 });
 Z.contract=scope(base["compile_source/first_compile_contract.json"]);
 Object.assign(Z.contract,{source_boundary_commit:Z.source_commit,module:Z.module,source_sha256:Z.sourcePin.sha256,source_bytes:Z.sourcePin.bytes,source_review_sha256:Z.source_peer.pin.sha256,source_review_status:Z.source_peer.value.status,accepted_dependencies:13,target_closure:14,protected_paths:33,prospective_compile_protection_entries:34,module_count:1,endpoint_count:3,endpoints:Z.endpoints,source_api_review_pending:false});
 for(const[k,p]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))Z.contract[k]=pin(p).sha256;
 put("compile_source/first_compile_contract.json",Z.contract);
 derive("install_new_source.py",change=>{
  change(oldPlan.compile_contract_sha256,pin("compile_source/first_compile_contract.json").sha256,"Exact current compile contract",1);
  change(oldPlan.compile_preparation_commit,Z.source_commit,"Actual reviewed mathematical source commit",1);
  change(oldPlan.source_sha256,Z.sourcePin.sha256,"Exact new source bytes",1);
  change("contract['protected_paths']==67","contract['protected_paths']==33","Exact thirteen-pair full protection boundary",1);
 });
 derive("require_actual_dependencies.py",change=>{
  change("14359","13859","Both current source byte selectors",2);
  change("BOUND_ACCEPTED_CLAUSE_RULES_IMPORTS","BOUND_ACCEPTED_CORE_IMPORTS","Current accepted Core closure",1);
  change("PASS_EXACT_ACCEPTED_CLAUSE_RULES_IMPORT_BINDING","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","Current Core dependency verdict",1);
  change("p196-native-successor-normalization-source-import-inventory-v1",Z.sourceInventory.schema,"Actual current source inventory schema",1);
  change("source_inventory['pending_import_modules'] == []","source_inventory['pending_import_module_count'] == 0","Actual current no-pending-import field",1);
  change("== 30","== 13","Exact thirteen accepted dependencies");
  change("== 31","== 14","Exact fourteen-module closure");
  change("['P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules']","['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']","Only the actual direct Core import",1);
  change("Exact thirty accepted imports and direct ClauseRules dependency","Exact thirteen accepted imports and direct Core dependency","Accurate current dependency description",1);
  change("    need(len(aliases) == 2 and inventory['source_path_aliases'] == binding['source_path_aliases'] and\n         set(aliases) == {'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics',\n                         'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules'},\n         'Only the two explicit canonical path aliases')","    need(len(aliases) == 0 and inventory['source_path_aliases'] == binding['source_path_aliases'] == [],\n         'All thirteen accepted rows already use their exact canonical runtime paths')","No path aliases in the unchanged Core dependency rows",1);
  change("len(import_receipt['protected_files']) == 60","len(import_receipt['protected_files']) == 26","Exactly twenty-six imported files",1);
  change("== 67","== 33","Exactly thirty-three complete protected inputs");
  change("Exactly sixty pair files, two tools and five evidence files","Exactly twenty-six pair files, two tools and five evidence files","Accurate minimal restoration boundary",1);
  change("== 37","== 18","Every one of the eighteen selected Git payloads");
  change("'accepted_dependency_modules': 30","'accepted_dependency_modules': 13","Exact dependency result count",1);
  change("'complete_target_closure': 31","'complete_target_closure': 14","Exact result closure",1);
  change("'protected_paths': 67","'protected_paths': 33","Exact result protection count",1);
  change("Exact sixty-seven protected inputs, thirty imports and fresh review","Exact thirty-three protected inputs, thirteen imports and fresh review","Accurate current input scope",1);
  change("accepted ClauseRules closure before constructor restoration","accepted Core closure before normalization restoration","Accurate guard scope docstring",1);
 });
 derive("print_retained_diagnostics.py",()=>{});
 derive("workflow.yml.draft",()=>{});
 derive("restore_inputs.py",change=>{
  change(oldPlan.requirements_sha256,pin("requirements.json").sha256,"Both current requirements constants",2);
  change(oldPlan.checkout_payload_index_sha256,pin("checkout_payload_index.json").sha256,"Current exact checkout index",1);
  change("CHECKOUT_INDEX_BYTES = "+H.describe(Z.parentRaw["checkout_payload_index.json"]).bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,"Current index byte size",1);
  change("CHECKOUT_TREE = '"+base["checkout_payload_index.json"].git_tree+"'","CHECKOUT_TREE = '"+Z.checkoutTree+"'","Current immutable payload tree",1);
  change("== 37","== 18","Exactly eighteen selected Git payloads",2);
  change(String(base["checkout_payload_index.json"].total_payload_bytes),String(Z.checkoutIndex.total_payload_bytes),"Exact selected payload byte total",1);
  change(String(base["checkout_payload_index.json"].maximum_payload_bytes),String(Z.checkoutIndex.maximum_payload_bytes),"Every bounded checkout read uses the current maximum",4);
  change("int('67')","int('33')","Exact current destinations and distinct payloads",3);
  change("== 30","== 13","Exact thirteen accepted dependencies",1);
  change("== 31","== 14","Exact fourteen-module closure",1);
  change("'source_object_import_pairs': 30","'source_object_import_pairs': 13","Accurate restoration receipt pair count",1);
  change("BOUND_EXACT_ACCEPTED_CONSTRUCTOR_INPUTS","BOUND_EXACT_ACCEPTED_CORE_INPUTS","Actual current requirements status",1);
 });
 Z.plan=scope(oldPlan);
 Object.assign(Z.plan,{parent_source_prefix:Z.source_prefix,compile_preparation_commit:Z.source_commit,parent_source_files:30,module:Z.module,module_count:1,endpoint_count:3,endpoints:Z.endpoints,source_sha256:Z.sourcePin.sha256,source_bytes:Z.sourcePin.bytes,accepted_dependencies:13,target_closure:14,protected_paths:33,distinct_payloads:33,prospective_compile_protection_entries:34,source_api_review_pending:false,operations_parent_commit:Z.operations_parent,operations_parent_review_sha256:H.describe(Z.operationsPeerRaw).sha256,checkout_payload_tree:Z.checkoutTree,checkout_payload_count:18,checkout_payload_bytes:Z.checkoutIndex.total_payload_bytes,checkout_maximum_payload_bytes:Z.checkoutIndex.maximum_payload_bytes,accepted_source_object_pairs_unchanged:true,unrelated_proof_artifacts_restored:false,mathematical_pending_imports:[],source_preparation_review_role:"Exact independent source/API review of NativeSuccessorNormalization; actual Core imports only"});
 const paths={requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft",parent_source_inventory_sha256:"history/parent_source_inventory.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py"};
 for(const[k,p]of Object.entries(paths))Z.plan[k]=pin(p).sha256;Z.namedPlanFiles=paths;
 Z.plan.compile_source_files=oldPlan.compile_source_files.map(({path})=>{const q=path.replace("Seed196Constructor","NativeSuccessorNormalization");return {path:q,sha256:pin("compile_source/"+q).sha256,bytes:pin("compile_source/"+q).bytes};});
 Z.plan.stdout_diagnostic.sha256=pin("print_retained_diagnostics.py").sha256;put("plan.json",Z.plan);
 derive("run_first_compile.py",(change,get)=>{
  change(H.describe(Z.parentRaw["plan.json"]).sha256,pin("plan.json").sha256,"Exact current hosted plan",1);
  change("PROTECTED_COUNT = int('67')","PROTECTED_COUNT = int('33')","Exact selected protection boundary",1);
  change("== 30","== 13","All actual thirteen-import scope selectors",4);
  change("len(parent_inventory['files']) == 31","len(parent_inventory['files']) == 30","All thirty original reviewed source-preparation files",1);
  change("== 31","== 14","All actual fourteen-module closure selectors",5);
  change("['endpoint_count'] == 4","['endpoint_count'] == 3","Both actual endpoint-count guards",2);
  change("14359","13859","Both source snapshot/current-source byte guards",2);
  const match=get().match(/plan\['endpoints'\] == (\[[^\n]+\])/);
  if(!match)throw Error("Actual literal endpoint gate missing");
  change(match[1],"["+Z.endpoints.map(x=>"'"+x+"'").join(",")+"]","Exact three current qualified endpoints",1);
  change("PASS_EXACT_ACCEPTED_CLAUSE_RULES_IMPORT_BINDING","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","Current accepted Core dependency boundary",1);
  change("All thirty-one unchanged reviewed constructor source-preparation files","All thirty unchanged reviewed normalization source-preparation files","Accurate source-preparation inventory label",1);
  change("four fresh imported endpoint audits.","three fresh imported endpoint audits.","Accurate later official scope only",1);
  change("'accepted_dependencies': 30","'accepted_dependencies': 13","Exact emitted compiled-only dependency count",1);
  change("Actual 30-import inventory","Actual 13-import inventory","Accurate installed-closure caption",1);
 });
 Z.compiler_status="PASS_NATIVE_SUCCESSOR_NORMALIZATION_FIRST_COMPILE_SOURCE";
 Z.rawNew["stdout_export_contract.json"]=J({...scope(base["stdout_export_contract.json"]),producer:{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")}});
 return Z;
}