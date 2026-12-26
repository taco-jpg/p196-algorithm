function validateCheckoutTreeCorrectedEdgeSource(I,describe,gitTree,sha1Bytes,utf8Bytes) {
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(name,value)=>checks.push({name,pass:!!value});
 const F=I.current,P=I.acceptedParent,N=I.inert,A=I.aliases,J=I.actual;
 const json=p=>JSON.parse(F[p]),pin=p=>describe(F[p]),selected=(v,path)=>path.reduce((v,k)=>v[k],v);
 const plan=json('plan.json'),gate=json('prefix_full_gate.json'),req=json('requirements.json'),inputs=json('compile_source/harness/execution_inputs.json');
 const inventory=json('compile_source/harness/import_inventory.json'),receipt=json('accepted_imports.json'),binding=json('dependency_binding.json');
 const contracts=json('acceptance_contracts.json'),compileContract=json('compile_source/first_compile_contract.json'),index=json('checkout_payload_index.json'),transport=json('checkout_transport_contract.json');
 const expectedNames=['root_full_acceptance','primary','official_receipt','invocation_receipt','official_report'];
 eq('five actual roles',Object.keys(gate.actual).sort(),expectedNames.slice().sort());
 eq('gate bound status',gate.status,'BOUND_GENUINE_PREFIX_FULL_ACCEPTANCE');
 eq('gate pending false',gate.full_acceptance_pending,false);
 eq('plan bound status',plan.status,'BOUND_PREFIX_FULL_FIRST_COMPILE_PENDING_ACTIVATION');
 eq('plan pending false',plan.prefix_full_acceptance_pending,false);
 eq('same strict record',gate.known_strict,JSON.parse(N['prefix_full_gate.json']).known_strict);
 eq('same four-endpoint requirement',gate.required_full_scope,JSON.parse(N['prefix_full_gate.json']).required_full_scope);
 for(const role of expectedNames){
  const row=gate.actual[role],actual=J[role],p=I.actualPins[role],path='reference/prefix_full/'+role+'.json';
  eq('actual path '+role,row.path,path);eq('actual alias '+role,A[path],p);
  eq('actual SHA '+role,row.sha256,p.sha256);eq('actual bytes '+role,row.bytes,p.bytes);
  eq('actual raw '+role,describe(I.actualRaw[role]),p);
  eq('actual schema '+role,gate.actual_schemas[role],actual.schema);
  eq('actual status '+role,selected(actual,gate.actual_statuses[role].selector),gate.actual_statuses[role].value);
  ok('bounded status selector '+role,gate.actual_statuses[role].selector.length>=1&&gate.actual_statuses[role].selector.length<=8);
 }
 const root=J.root_full_acceptance,primary=J.primary,report=J.official_report,invocation=J.invocation_receipt,official=J.official_receipt,known=gate.known_strict;
 const expectedRoot={module:known.module,source_sha256:known.source_sha256,object_sha256:known.object_sha256,object_bytes:known.object_bytes,compile_receipt_sha256:known.compile_receipt_sha256,primary_sha256:gate.actual.primary.sha256,official_receipt_sha256:gate.actual.official_receipt.sha256,invocation_receipt_sha256:gate.actual.invocation_receipt.sha256,official_report_sha256:gate.actual.official_report.sha256,full_kernel_acceptance:true,official_replay_count:1,endpoints:gate.required_full_scope.endpoints};
 const expectedPrimary={module:known.module,source_sha256:known.source_sha256,object_sha256:known.object_sha256,object_bytes:known.object_bytes,compile_receipt_sha256:known.compile_receipt_sha256,all_checks_pass:true};
 for(const [role,fields,expected]of [['root_full_acceptance',gate.actual_root_fields,expectedRoot],['primary',gate.actual_primary_fields,expectedPrimary]]){
  eq(role+' exact selector keys',Object.keys(fields).sort(),Object.keys(expected).sort());
  for(const [key,value]of Object.entries(expected)){const observed=selected(J[role],fields[key]);eq(role+' actual '+key,observed,value);eq(role+' actual type '+key,typeof observed,typeof value);}
 }
 eq('Root actual FULL',root.full_kernel_acceptance,true);
 eq('Root peer acceptance complete',root.proof_acceptance_pending_independent_review,false);
 eq('primary historical pending status',primary.status,'PASS_ORIGINAL_OFFICIAL_KERNEL_AND_IMPORTED_AUDITS_PENDING_INDEPENDENT_REVIEW');
 eq('primary historical review flag',primary.proof_acceptance_pending_independent_review,true);
 ok('primary has no invented FULL field',!Object.hasOwn(primary,'full_kernel_acceptance'));
 ok('Root has no invented endpoint count',!Object.hasOwn(root,'endpoint_count'));
 eq('four exact Root endpoints',root.ordered_endpoints,gate.required_full_scope.endpoints);eq('Root count derived from exact list',root.ordered_endpoints.length,4);
 eq('original run',gate.actual_official_run_id,root.run_id);eq('original job',gate.actual_official_job_id,root.job_id);eq('original source',gate.actual_official_source_commit,root.source_commit);eq('original attempt',gate.actual_official_run_attempt,root.attempt);
 eq('Root FULL commit',gate.actual_full_acceptance_commit,I.rootFullCommit);
 eq('original same object report',report.object_sha256,known.object_sha256);eq('report same object bytes',report.object_bytes,known.object_bytes);
 eq('report four audits',Object.keys(report.fresh_ordered_audits),gate.required_full_scope.endpoints);
 eq('report one replay',report.same_object_replays,1);eq('invocation one replay',invocation.official_replays,1);eq('invocation four audits',invocation.fresh_endpoint_audits,4);
 eq('actual official PASS',official.status,'PASS');eq('actual invocation PASS',invocation.status,'PASS');eq('actual report FULL',report.status,'FULL_KERNEL_PASS_ONE_MODULE_FOUR_ENDPOINTS');
 eq('invocation preserved maps',invocation.protected_before,invocation.protected_after);eq('invocation 608 keys',Object.keys(invocation.protected_before).length,608);
 eq('all 31 imported records unchanged',inventory.modules,JSON.parse(N['compile_source/harness/import_inventory.json']).modules);
 eq('all 62 imported protection rows unchanged',receipt.protected_files,JSON.parse(N['accepted_imports.json']).protected_files);
 eq('all original mathematical source bytes',F['compile_source/EdgeAcceptanceContinuation.lean.txt'],N['compile_source/EdgeAcceptanceContinuation.lean.txt']);
 eq('source/API peer unchanged',F['compile_source/independent_source_API_review.json'],N['compile_source/independent_source_API_review.json']);
 eq('Root source adoption unchanged',F['reference/root_source_api_adoption.json'],N['reference/root_source_api_adoption.json']);
 for(const [name,value]of Object.entries({plan:plan.accepted_dependencies,requirements:req.accepted_dependencies,binding:binding.accepted_dependencies,contract:compileContract.accepted_dependencies,inventory:inventory.accepted_dependency_modules,receipt:receipt.accepted_dependency_modules,inputs:inputs.accepted_dependency_modules}))eq('current 31 accepted '+name,value,31);
 for(const [name,value]of Object.entries({plan:plan.pending_full_dependencies,requirements:req.pending_full_dependencies,binding:binding.pending_full_dependencies,contract:compileContract.pending_full_dependencies,inventory:inventory.pending_full_dependency_modules,receipt:receipt.pending_full_dependency_modules,inputs:inputs.pending_full_dependency_modules}))eq('current zero pending '+name,value,0);
 for(const [name,value]of Object.entries({plan:plan.target_closure,requirements:req.target_closure,binding:binding.target_closure,contract:compileContract.target_closure,inventory:inventory.prospective_total_module_closure,receipt:receipt.target_closure_modules,inputs:inputs.complete_closure_count}))eq('current 32 closure '+name,value,32);
 const byName=Object.fromEntries(inventory.modules.map(r=>[r.module,r])),reached=new Set(),todo=[...inventory.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;ok('closed import '+n,!!byName[n]);if(!byName[n])break;reached.add(n);todo.push(...byName[n].direct_p196_imports);}
 eq('31 exact import graph',Array.from(reached).sort(),Object.keys(byName).sort());eq('31 modules',reached.size,31);
 eq('75 destinations',req.destinations.length,75);eq('75 contents',Object.keys(req.contents).length,75);eq('75 protection rows',inputs.protected_files.length,75);
 eq('requirements bytes sum',req.required_bytes,req.destinations.reduce((s,r)=>s+r.bytes,0));eq('unique bytes sum',req.unique_bytes,Object.values(req.contents).reduce((s,r)=>s+r.bytes,0));
 const oldReq=JSON.parse(N['requirements.json']),oldMap=Object.fromEntries(oldReq.destinations.map(r=>[r.path,r]));
 const expectedChanged=new Set(I.requiredMetadataReplacements.map(x=>x.oldPin.sha256)),changed=[];
 for(const row of req.destinations){
  const content=req.contents[row.content_key],old=oldMap[row.path],protection=inputs.protected_files.find(x=>x.path===row.path);
  ok('known protected path '+row.path,!!old);eq('destination/content SHA '+row.path,row.sha256,content.sha256);eq('destination/content bytes '+row.path,row.bytes,content.bytes);
  eq('destination/protection '+row.path,{path:row.path,sha256:row.sha256,bytes:row.bytes},protection);
  if(JSON.stringify(old)!==JSON.stringify(row)){changed.push(row.path);ok('only required metadata changes '+row.path,expectedChanged.has(old.sha256));}
  else eq('original immutable locator '+row.path,content,oldReq.contents[old.content_key]);
 }
 eq('exactly two changed protected metadata rows',changed.length,2);
 const gitPayloads=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq('checkout covers every Git payload',index.entries,gitPayloads);eq('checkout 45',index.entry_count,45);
 eq('checkout size sum',index.total_payload_bytes,index.entries.reduce((s,r)=>s+r.bytes,0));eq('checkout maximum',index.maximum_payload_bytes,Math.max(...index.entries.map(x=>x.bytes)));
 eq('checkout Git tree',index.git_tree,gitTree(index.entries.map(r=>({path:r.sha256,git_blob:r.git_blob})),sha1Bytes,utf8Bytes));
 for(const r of index.entries){const a=A['checkout_payloads/'+r.sha256];for(const key of ['bytes','sha256','git_blob'])eq('checkout alias '+r.sha256+'/'+key,a&&a[key],r[key]);}
 eq('same runtime artifact inputs',req.artifacts,oldReq.artifacts);eq('same runtime descriptor',req.runtime,oldReq.runtime);
 eq('same tools/helpers',plan.runtime,JSON.parse(N['plan.json']).runtime);
 eq('same helper downloader',A['helpers/download_bootstrap_artifacts.py'],I.inertAliases['helpers/download_bootstrap_artifacts.py']);
 eq('same helper restorer',A['helpers/restore_runtime_portable.py'],I.inertAliases['helpers/restore_runtime_portable.py']);
 const linked={
  'harness_sha256':'compile_source/harness/compile_new_module.py','execution_inputs_sha256':'compile_source/harness/execution_inputs.json','inventory_sha256':'compile_source/harness/import_inventory.json',
  'endpoint_plan_sha256':'compile_source/harness/endpoint_plan.json','compile_contract_sha256':'compile_source/first_compile_contract.json','dependency_guard_sha256':'require_actual_dependencies.py',
  'dependency_binding_sha256':'dependency_binding.json','acceptance_contracts_sha256':'acceptance_contracts.json','accepted_import_receipt_sha256':'accepted_imports.json',
  'requirements_sha256':'requirements.json','restorer_sha256':'restore_inputs.py','installer_sha256':'install_new_source.py','workflow_sha256':'workflow.yml.draft',
  'source_api_review_sha256':'compile_source/independent_source_API_review.json','checkout_payload_index_sha256':'checkout_payload_index.json',
  'checkout_transport_contract_sha256':'checkout_transport_contract.json','prefix_full_gate_sha256':'prefix_full_gate.json'
 };
 for(const [key,path]of Object.entries(linked))eq('plan named-file digest '+key,plan[key],pin(path).sha256);
 for(const r of plan.compile_source_files){const p=pin('compile_source/'+r.path);eq('compile copy SHA '+r.path,r.sha256,p.sha256);eq('compile copy bytes '+r.path,r.bytes,p.bytes);}
 for(const [key,path]of Object.entries(linked))if(Object.hasOwn(compileContract,key))eq('compile contract '+key,compileContract[key],pin(path).sha256);
 eq('inputs requirements',inputs.requirements_sha256,pin('requirements.json').sha256);eq('inputs inventory',inputs.import_inventory_sha256,pin('compile_source/harness/import_inventory.json').sha256);
 eq('binding inventory',binding.runtime_inventory_sha256,pin('compile_source/harness/import_inventory.json').sha256);eq('binding receipt',binding.accepted_import_receipt_sha256,pin('accepted_imports.json').sha256);
 eq('binding gate',binding.prefix_full_gate_sha256,pin('prefix_full_gate.json').sha256);eq('acceptance gate',contracts.prefix_full_gate.sha256,pin('prefix_full_gate.json').sha256);
 eq('transport requirements',transport.original_requirements,pin('requirements.json'));eq('transport checkout tree',transport.checkout.git_tree,index.git_tree);
 eq('transport checkout index',transport.checkout.index,{path:'checkout_payload_index.json',...pin('checkout_payload_index.json')});
 eq('transport checkout total bytes',transport.checkout.total_bytes,index.total_payload_bytes);
 const co=F['run_first_compile.py'],rest=F['restore_inputs.py'],harness=F['compile_source/harness/compile_new_module.py'],guard=F['require_actual_dependencies.py'],installer=F['install_new_source.py'];
 for(const [name,s,want]of [['coordinator PLAN_SHA',co,pin('plan.json').sha256],['restorer REQUIREMENTS_SHA',rest,pin('requirements.json').sha256],['restorer CHECKOUT_INDEX_SHA',rest,pin('checkout_payload_index.json').sha256],['harness import receipt',harness,pin('accepted_imports.json').sha256],['harness inputs',harness,pin('compile_source/harness/execution_inputs.json').sha256],['installer contract',installer,pin('compile_source/first_compile_contract.json').sha256]])ok('actual digest constant '+name,s.includes(want));
 for(const literal of ["source_inventory['accepted_dependency_modules'] == 30","root_source['accepted_dependencies'] == 30","strict_report['accepted_dependencies'] == 30","inventory['accepted_dependency_modules'] == 31","inventory['pending_full_dependency_modules'] == 0","import_receipt['accepted_dependency_modules'] == 31","requirements['accepted_dependencies'] == 31"])ok('guard literal '+literal,guard.includes(literal));
 for(const literal of ["inventory['accepted_dependency_modules'] == 31 and inventory['pending_full_dependency_modules'] == 0","review['accepted_dependencies'] == 31","plan['accepted_dependencies'] == 31","'official_replay_count': 1, 'endpoints': required_full['endpoints']","expected_primary['all_checks_pass'] = True","'official_report_sha256': pins['official_report'], 'full_kernel_acceptance': True"])ok('coordinator actual predicate '+literal,co.includes(literal));
 ok('Root endpoint list exact actual field map',JSON.stringify(gate.actual_root_fields.endpoints)==='["ordered_endpoints"]');
 ok('primary actual field map',JSON.stringify(gate.actual_primary_fields.all_checks_pass)==='["all_checks_pass"]'&&!Object.hasOwn(gate.actual_primary_fields,'full_kernel_acceptance'));
 ok('root count no invented selector',!Object.hasOwn(gate.actual_root_fields,'endpoint_count'));
 ok('restorer status exact',rest.includes("requirements['status'] == '"+req.status+"'"));
 ok('restorer accepts current import count',rest.includes("requirements['accepted_dependencies'] == 31"));
 ok('harness current accepted count',harness.includes('data["accepted_dependency_modules"]!=31'));
 ok('same current input status',harness.includes('extra["status"]!="'+inputs.status+'"'));
 const bindingSpan=co.match(/    bindings = \{([\s\S]*?)\n    for key, value in bindings.items\(\):/)[1];
 const fields=[...bindingSpan.matchAll(/'([a-z_0-9]+_sha256)'\s*:/g)].map(x=>x[1]);
 eq('all 20 actual dispatch digest selectors',fields,I.dispatch.digest_bindings.map(x=>x.field));eq('dispatch count',fields.length,20);
 eq('dispatch current coordinator',I.dispatch.coordinator_source,pin('run_first_compile.py'));
 for(const key of ['first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compile_receipt','actual_object','actual_compiled_only_report','independent_hosted_review_sha256'])eq('future target slot '+key,plan[key],null);
 eq('target full acceptance false',plan.full_kernel_acceptance,false);eq('target execution not authorized',plan.execution_authorized,false);
 eq('unchanged workflow bytes',F['workflow.yml.draft'],N['workflow.yml.draft']);
 eq('unchanged producer bytes',F['print_retained_diagnostics.py'],N['print_retained_diagnostics.py']);
 eq('unchanged protocol contract',F['stdout_export_contract.json'],N['stdout_export_contract.json']);
 for(const [key,want]of Object.entries({first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,hosted_target_compile_limit:1,old_import_compiles:0,old_proof_replays:0,official_replays:0}))eq('strict limit '+key,plan[key],want);
 function blocks(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/);if(!m)continue;let j=i+1;while(j<lines.length&&!/^(?:def|class) /.test(lines[j]))j++;out[m[1]]=lines.slice(i,j).join("\n").trimEnd();}return out;}
 let operationCount=0,substitutionCount=0;const unchanged=[];
 for(const [path,d]of Object.entries(I.cumulative)){
  let s=P[path];for(const [j,e]of d.operations.entries()){eq('forward multiplicity '+path+'/'+j,s.split(e.before).length-1,e.occurrences);s=s.split(e.before).join(e.after);}
  eq('forward source exact '+path,s,F[path]);
  for(const [j,e]of [...d.operations].reverse().entries()){eq('inverse multiplicity '+path+'/'+j,s.split(e.after).length-1,e.occurrences);s=s.split(e.after).join(e.before);}
  eq('inverse source exact '+path,s,P[path]);eq('source parent pin '+path,d.parent,describe(P[path]));eq('source output pin '+path,d.output,pin(path));
  operationCount+=d.operation_count;substitutionCount+=d.substitutions;
  const a=blocks(P[path]),b=blocks(F[path]);for(const [name,body]of Object.entries(a))if(b[name]===body)unchanged.push({path,name,...describe(body)});
 }
 eq('116 cumulative operations',operationCount,116);eq('170 cumulative substitutions',substitutionCount,170);eq('31 unchanged blocks',unchanged.length,31);
 eq('provider API helper exact',blocks(co).api,blocks(N['run_first_compile.py']).api);
 eq('child invocation helper exact',blocks(co).child,blocks(N['run_first_compile.py']).child);
 eq('sanitized environment exact',blocks(co).sanitized_environment,blocks(N['run_first_compile.py']).sanitized_environment);
 for(const row of I.inertRows){const now=F[row.path]!==undefined?describe(F[row.path]):A[row.path],history=A['history/inert_prefix_full_pending_88bb86ee/'+row.path];ok('original retained '+row.path,(now&&now.git_blob===row.git_blob)||(history&&history.git_blob===row.git_blob));}
 const literal=rest.match(/^CHECKOUT_TREE = '([0-9a-f]{40})'$/m);
 ok('single CHECKOUT_TREE literal',literal!==null&&[...rest.matchAll(/^CHECKOUT_TREE = /gm)].length===1);
 eq('restorer actual tree equals index',literal&&literal[1],index.git_tree);
 eq('restorer actual tree equals plan',literal&&literal[1],plan.checkout_payload_tree);
 eq('restorer actual tree equals transport',literal&&literal[1],json('checkout_transport_contract.json').checkout.git_tree);
 eq('restorer exact index bytes',Number(rest.match(/^CHECKOUT_INDEX_BYTES = ([0-9]+)$/m)[1]),pin('checkout_payload_index.json').bytes);
 eq('unchanged checkout payload tree after literal correction',index.git_tree,'a7684bc67dcd8ca7f46859d3be99b678bb1baa43');
 eq('corrected coordinator dispatch source pin',I.dispatch.coordinator_source,pin('run_first_compile.py'));
 for (const [path,pred] of Object.entries(I.correctionParents)) {
  const now=F[path],op=pred.operations[0];
  eq('narrow correction parent hash '+path,describe(pred.source),pred.pin);
  eq('narrow correction multiplicity '+path,pred.source.split(op.before).length-1,1);
  eq('narrow correction forward '+path,pred.source.replace(op.before,op.after),now);
  eq('narrow correction inverse '+path,now.replace(op.after,op.before),pred.source);
 }
 const failed=checks.filter(x=>!x.pass);
 return {schema:'p196-native-edge-checkout-tree-corrected-first-compile-source-metadata-checks-v1',status:failed.length?'FAIL_BOUND_SOURCE_METADATA':'PASS_BOUND_SOURCE_METADATA_ONLY',check_count:checks.length,failed_count:failed.length,failed,checks,cumulative_operations:operationCount,cumulative_substitutions:substitutionCount,unchanged_blocks:unchanged,source_only:true,subject_calls:0,AST_calls:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0,activation_calls:0};
}
