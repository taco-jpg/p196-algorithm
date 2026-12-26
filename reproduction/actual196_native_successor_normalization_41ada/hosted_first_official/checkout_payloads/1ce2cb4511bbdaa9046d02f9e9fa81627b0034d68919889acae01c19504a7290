function buildNativeRepair1Programs(S,V,R,Q,H){
 const J=x=>JSON.stringify(x,null,2)+"\n",cl=x=>JSON.parse(JSON.stringify(x)),pin=p=>S.rawNew[p]!==undefined?H.describe(S.rawNew[p]):S.aliases[p],put=(p,x)=>{S.rawNew[p]=typeof x==="string"?x:J(x);return pin(p);};
 function transform(path,before,fn,parentCommit=S.baseline_commit,parentPath=S.baseline_prefix+"/"+path){
  let s=before,ops=[];
  const change=(a,b,reason,n=null)=>{const count=s.split(a).length-1;if(!a||count<1||(n!==null&&n!==count))throw Error(path+" "+reason+" count "+count);const offsets=[];let at=0;while((at=s.indexOf(a,at))>=0){offsets.push(at);at+=a.length;}const afterOffsets=offsets.map((x,i)=>x+i*(b.length-a.length));s=s.split(a).join(b);ops.push({before:a,after:b,count,reason,offsets_before:offsets,offsets_after:afterOffsets});};
  fn(change,()=>s);
  let back=s;for(const op of [...ops].reverse())for(const at of [...op.offsets_after].reverse()){if(back.slice(at,at+op.after.length)!==op.after)throw Error("Inverse span "+path);back=back.slice(0,at)+op.before+back.slice(at+op.after.length);}
  if(back!==before)throw Error("Inverse "+path);
  const d={schema:"p196-native-successor-elaboration-repair1-exact-source-derivation-v1",parent_commit:parentCommit,parent_path:parentPath,parent:H.describe(before),current:H.describe(s),operation_count:ops.length,replacement_count:ops.reduce((n,x)=>n+x.count,0),operations:ops,exact_forward:true,exact_inverse:true,subject_calls:0};
  S.derivations[path]=d;put(path,s);put("derivations/"+path+".json",d);return s;
 }
 const d=(p,fn)=>transform(p,V.rawNew[p],fn);
 const F=S.original_failure_contract;
 const fg=transform("reference/current_original_failure_guard.py.txt",R.failureGuard.source,change=>{
  const pairs=[["p196-native-prefix-acceptance-continuation-original-compiler-failure-contract-v1",F.schema],[R.original_failure_contract.original_source_commit,F.original_source_commit],[R.original_failure_contract.original_mathematical_source_commit,F.original_mathematical_source_commit],[R.original_failure_contract.original_custody_commit,F.original_custody_commit],[R.original_failure_contract.original_source_sha256,F.original_source_sha256],[String(R.original_failure_contract.original_source_bytes),String(F.original_source_bytes)],[R.original_failure_contract.changed_source_commit,F.changed_source_commit],[R.original_failure_contract.changed_source_sha256,F.changed_source_sha256],[String(R.original_failure_contract.changed_source_bytes),String(F.changed_source_bytes)],["Prefix continuation source","Native normalization source"],["p196-prefix-acceptance-original-first-compile-failure-verification-v1","p196-native-successor-original-compiler-failure-verification-v1"],["GENUINE_COMPILER_ERROR_NO_ACCEPTED_TARGET_OBJECT","COMPILER_FAILURE_ALL_THREE_ENDPOINTS_REJECTED"],[String(R.original_failure_contract.original_run),String(F.original_run)],[String(R.original_failure_contract.original_job),String(F.original_job)]];
  for(const[a,b]of pairs)change(a,b,"Exact published Native failure identity",1);
  change("         failure['compiler_exit_code'] == 1 and failure['error_count'] == 1 and\n         failure['accepted_endpoints'] == contract['original_accepted_endpoints'] == 0 and\n         contract['original_official_replays'] == 0 and\n         failure['successful_object'] is False and failure['partial_printed_sorryAx_rejected'] is True and\n         failure['receipt_sha256'] == files['receipt']['sha256'] and","         failure['returncode'] == 1 and len(failure['errors']) == 3 and\n         failure['all_endpoints_rejected'] == plan['endpoints'] and\n         contract['original_accepted_endpoints'] == contract['original_official_replays'] == 0 and\n         failure['no_object'] is True and failure['printed_sorryAx_is_failure_evidence'] is True and\n         failure['proof_acceptance'] is False and\n         failure['accepted_imports'] == 13 and failure['prospective_closure'] == 14 and\n         failure['compile_receipt_sha256'] == files['receipt']['sha256'] and","Use the actual published Native failure fields and reject all three endpoint prints",1);
  change("         failure['original_intake_closed'] is True and failure['original_artifact_reads'] == 0 and","         failure['original_intake_closed'] is True and failure['original_artifact_reads'] == 0 and\n         failure['artifact_unread'] == contract['original_artifact_id'] == 17898651970 and\n         failure['same_failed_source_retry_authorized'] is False and","Bind the exact original unread-artifact and no-retry fields",1);
  change("prior_plan['protected_paths'] == 67","prior_plan['protected_paths'] == 33","All original thirty-three non-target inputs",1);
  change("prior_inventory['accepted_dependency_modules'] == 30","prior_inventory['accepted_dependency_modules'] == 13","Original thirteen accepted imports",1);
  change("prior_inventory['prospective_total_module_closure'] == 31","prior_inventory['prospective_total_module_closure'] == 14","Original fourteen-module closure",1);
  change("    expected = {row['path']: row['sha256'] for row in rows}","    current_inputs = load_json(package / 'compile_source/harness/execution_inputs.json',\n                               plan['execution_inputs_sha256'])\n    current_by_path = {row['path']: row for row in current_inputs['protected_files']}\n    need(all(current_by_path.get(row['path']) == row for row in rows),\n         'Every original protected path and byte descriptor survives the additive repair')\n    expected = {row['path']: row['sha256'] for row in rows}","Preserve every original input row at its original path",1);
  change("         failure['all_checks_pass'] is True and\n         len(expected) == contract['original_compile_protection_entries'] == failure['protected_inputs'] == 68,\n         'All original 68 compile protections were unchanged')","         failure['all_checks_pass'] is True and failure['all34protections_unchanged'] is True and\n         len(expected) == contract['original_compile_protection_entries'] == 34,\n         'All original 34 compile protections were unchanged')","Use actual original protection evidence without an invented count field",1);
 }, "6771faccfa69e294f51fe25da7f53f5cb2d5cda7",R.prefix+"/run_first_compile.py::require_original_failure");
 S.failureGuard={source:fg,parent:R.failureGuard.source,derivation:S.derivations["reference/current_original_failure_guard.py.txt"]};
 d("compile_source/harness/compile_new_module.py",change=>{
  change(V.plan.execution_inputs_sha256,pin("compile_source/harness/execution_inputs.json").sha256,"Additive 39-input protection map",1);
  change("!=33","!=39","Both exact current protection cardinality checks",2);
 });
 S.contract=cl(V.contract);Object.assign(S.contract,{source_boundary_commit:Q.commit,source_sha256:Q.sourcePin.sha256,source_bytes:Q.sourcePin.bytes,source_review_sha256:S.sourcePeer.pin.sha256,source_review_status:S.sourcePeer.value.status,protected_paths:39,prospective_compile_protection_entries:40,original_protected_paths_unchanged:33,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256,original_compiler_helper_invocations:1,new_source_compile_limit:1});
 for(const[k,p]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))S.contract[k]=pin(p).sha256;put("compile_source/first_compile_contract.json",S.contract);
 d("install_new_source.py",change=>{
  change(V.plan.compile_contract_sha256,pin("compile_source/first_compile_contract.json").sha256,"New contract pin",1);
  change(V.plan.compile_preparation_commit,Q.commit,"Repair source boundary",1);
  change(V.plan.source_sha256,Q.sourcePin.sha256,"Changed mathematical source",1);
  change("PASS_NATIVE_SUCCESSOR_NORMALIZATION_SOURCE_API",S.sourcePeer.value.status,"Require genuine repair-specific source verdict",1);
  change("contract['protected_paths']==33","contract['protected_paths']==39","Complete additive current input map",1);
  change("D/'source_api_review.json'","D/'repair1/source_api_review.json'","Preserve original source review path; install only the additional repair review",2);
 });
 d("require_actual_dependencies.py",change=>{
  change("13859","14005","Both current source byte guards",2);
  change("PASS_NATIVE_SUCCESSOR_NORMALIZATION_SOURCE_API",S.sourcePeer.value.status,"Repair-specific source review",1);
  change("== 33","== 39","Every exact current input and payload count");
  change("'protected_paths': 33","'protected_paths': 39","Actual dependency readback input count",1);
  change("Exact thirty-three protected inputs, thirteen imports and fresh review","Exact thirty-nine protected inputs, thirteen imports and a retained original failure","Accurate current scope",1);
  const before="        ('source_api_review.json', 'compile_source/independent_source_API_review.json')]";
  const added="        ('source_api_review.json', 'reference/original_source_API_review.json'),\n        ('repair1/accepted_source_inventory.json', 'reference/current_repaired_source_inventory.json'),\n        ('repair1/source_api_review.json', 'compile_source/independent_source_API_review.json'),\n        ('original_failure/failure_verification.json', 'original_failure/failure_verification.json'),\n        ('original_failure/compile_receipt.json', 'original_failure/compile_receipt.json'),\n        ('original_failure/compiler.log', 'original_failure/compiler.log'),\n        ('original_failure/failed_source.lean.txt', 'original_failure/failed_source.lean.txt')]";
  change(before,added,"Retain all five old evidence files and add exactly six new files",1);
  change("Exactly twenty-six pair files, two tools and five evidence files","Exactly twenty-six pair files, two tools and eleven evidence files","Accurate additive evidence count",1);
  change("== 18","== 24","Exact checkout payload count",3);
 });
 d("print_retained_diagnostics.py",()=>{});
 d("workflow.yml.draft",()=>{});
 d("restore_inputs.py",change=>{
  change(V.plan.requirements_sha256,pin("requirements.json").sha256,"Both current consumed requirements constants",2);
  change(V.plan.checkout_payload_index_sha256,pin("checkout_payload_index.json").sha256,"Exact current checkout index",1);
  change("CHECKOUT_INDEX_BYTES = "+H.describe(V.rawNew["checkout_payload_index.json"]).bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,"Exact current index byte size",1);
  change("CHECKOUT_TREE = '"+V.checkoutTree+"'","CHECKOUT_TREE = '"+S.checkoutTree+"'","Exact additive checkout tree",1);
  change("== 18","== 24","Both actual checkout payload-count gates",2);
  change(String(V.checkoutIndex.total_payload_bytes),String(S.checkoutIndex.total_payload_bytes),"Exact total checkout payload bytes",1);
  change("int('33')","int('39')","All current destination/payload cardinality gates",3);
  change("BOUND_EXACT_ACCEPTED_CORE_INPUTS",S.requirements.status,"Consumed requirements status matches actual current JSON",1);
 });
 S.plan=cl(V.plan);Object.assign(S.plan,{compile_preparation_commit:Q.commit,parent_source_prefix:Q.source_prefix,parent_source_files:Object.keys(Q.expectedFiles).length,source_sha256:Q.sourcePin.sha256,source_bytes:Q.sourcePin.bytes,source_api_review_sha256:S.sourcePeer.pin.sha256,source_preparation_review_sha256:S.sourcePeer.pin.sha256,protected_paths:39,distinct_payloads:39,prospective_compile_protection_entries:40,repair_index:1,operations_parent_commit:S.baseline_commit,operations_parent_review_sha256:pin("reference/accepted_native_operations_review.json").sha256,source_preparation_review_role:"Genuine repair-specific source/API review; unchanged thirteen accepted Core imports; failed original source retained",required_review_status:S.required_status,dispatch_schema:"p196-native-successor-normalization-elaboration-repair1-first-compile-dispatch-v1",original_failure_contract_sha256:pin("original_failure_contract.json").sha256,original_protected_paths_unchanged:33,original_closed_compiler_calls:1,original_log_requests:1,original_decoder_invocations:1,original_artifact_reads:0,same_failed_source_retry_authorized:false,checkout_payload_tree:S.checkoutTree,checkout_payload_count:S.checkoutEntries.length,checkout_payload_bytes:S.checkoutIndex.total_payload_bytes,checkout_maximum_payload_bytes:S.checkoutIndex.maximum_payload_bytes,source_api_review_pending:false,target_source_unchanged:false,public_statements_unchanged:true,accepted_source_object_pairs_unchanged:true,owned_stdout_decoder:V.plan.owned_stdout_decoder});
 S.namedPlanFiles=cl(V.namedPlanFiles);S.namedPlanFiles.accepted_import_source_inventory_sha256="reference/current_repaired_source_inventory.json";S.namedPlanFiles.original_failure_contract_sha256="original_failure_contract.json";
 for(const[k,p]of Object.entries(S.namedPlanFiles))S.plan[k]=pin(p).sha256;
 S.plan.compile_source_files=V.plan.compile_source_files.map(({path})=>({path,sha256:pin("compile_source/"+path).sha256,bytes:pin("compile_source/"+path).bytes}));
 S.plan.stdout_diagnostic.sha256=pin("print_retained_diagnostics.py").sha256;put("plan.json",S.plan);
 d("run_first_compile.py",change=>{
  change(H.describe(V.rawNew["plan.json"]).sha256,pin("plan.json").sha256,"Exact complete changed-source plan",1);
  change("PROTECTED_COUNT = int('33')","PROTECTED_COUNT = int('39')","Complete additive current protected map",1);
  change("len(parent_inventory['files']) == 30","len(parent_inventory['files']) == 64","All exact repair source packet paths",1);
  change("All thirty unchanged reviewed normalization source-preparation files","All sixty-four reviewed normalization repair source-preparation files","Accurate current source history caption",1);
  change("13859","14005","Both source snapshot/current target byte guards",2);
  change("                 'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256']}","                 'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],\n                 'original_failure_contract_sha256': plan['original_failure_contract_sha256']}","Consume the exact original failure contract in review and dispatch",1);
  change("def sanitized_environment():",fg+"\ndef sanitized_environment():","Adopt the independently reviewed original-failure gate with exact Native schema",1);
  change("    workspace, parent_inventory, provenance = context(package, plan, evidence)\n","    workspace, parent_inventory, provenance = context(package, plan, evidence)\n    state['phase'] = 'ORIGINAL_FAILURE_BINDING'\n    failure_boundary = require_original_failure(package, plan)\n    dump(evidence / 'original_failure_binding.json', failure_boundary)\n","Bind the retained original failure before any guard import or restoration",1);
  change("        'compile_helper_invocations': 1, 'new_target_compilations': 1,","        'compile_helper_invocations': 1, 'new_target_compilations': 1,\n        'repair_index': 1, 'original_closed_compiler_invocations': 1,\n        'global_target_compiler_invocations': 2,\n        'original_failure_contract_sha256': plan['original_failure_contract_sha256'],","Distinguish one current compile from the retained original failed compile",1);
 });
 put("stdout_export_contract.json",V.rawNew["stdout_export_contract.json"]);
 return S;
}