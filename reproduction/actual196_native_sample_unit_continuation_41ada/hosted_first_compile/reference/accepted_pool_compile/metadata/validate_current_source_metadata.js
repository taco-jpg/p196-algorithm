function validatePoolMetadata(I,H,gitTreeFromRows){
const {F,A,C,N,derivations:D}=I,checks=[];
const canon=x=>JSON.stringify(sort(x));
function sort(x){return Array.isArray(x)?x.map(sort):(x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x)}
const eq=(a,b)=>canon(a)===canon(b),get=p=>JSON.parse(F[p]),pin=p=>H.identity(F[p]);
function display(x){const raw=typeof x==='string'?x:JSON.stringify(x);return raw&&raw.length>1200?{representation:'EXACT_INPUT_HASH_COMPACT_DISPLAY',kind:typeof x==='string'?'raw_text':'json',...H.identity(raw)}:x}
function check(id,ok,observed=null,expected=null){checks.push({id,pass:!!ok,observed:display(observed),expected:display(expected)});}
function same(id,a,b){check(id,eq(a,b),a,b)}
function desc(id,d){check(id+'/descriptor',d&&typeof d.path==='string'&&typeof F[d.path]==='string');if(F[d.path]!==undefined){same(id+'/sha',pin(d.path).sha256,d.sha256);same(id+'/bytes',pin(d.path).bytes,d.bytes)}}
const plan=get('plan.json'),contracts=get('acceptance_contracts.json'),binding=get('dependency_binding.json'),inv=get('compile_source/harness/import_inventory.json'),sourceReview=get('compile_source/independent_source_API_review.json'),hist=get('reference/pool_source/import_inventory.json'),rootInv=get('reference/root_actual_import_inventory.json'),rootBinding=get('reference/root_actual_dependency_binding.json'),prepared=get('reference/prepared_import_restore_inputs.json'),req=get('requirements.json'),inputs=get('compile_source/harness/execution_inputs.json'),ep=get('compile_source/harness/endpoint_plan.json'),gate=get('lookup_full_gate.json'),known=get('data/known_required_pairs.json'),index=get('checkout_payload_index.json'),transport=get('checkout_transport_contract.json'),cc=get('compile_source/first_compile_contract.json'),dc=get('owned_decoder/binding_contract.json'),pc=get('stdout_export_contract.json'),intake=get('original_intake_contract.json'),dispatch=get('activation_dispatch_contract.json');
for(const[p,raw]of Object.entries(F)){const d=H.identity(raw);same('raw/'+p,d,A[p]);}
same('source/exact',pin('compile_source/'+C.name+'.lean.txt'),C.source);
same('source/API',pin('compile_source/independent_source_API_review.json'),C.source_api);
same('source/API-schema',sourceReview.schema,'p196-root-native-lookup-pool-transport-source-api-v1');
same('source/API-status',sourceReview.status,'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_SOURCE_API');
same('source/API-subject',sourceReview.reviewed_commit,C.source_commit);
same('source/API-historical-counts',[sourceReview.accepted_import_module_count,sourceReview.pending_import_module_count,sourceReview.all_import_module_count,sourceReview.target_closure_module_count],[31,1,32,33]);
same('source/API-endpoints',sourceReview.endpoints,C.endpoints);
same('source/API-no-compile',[sourceReview.target_compiled,sourceReview.full_kernel_acceptance,sourceReview.compiler_calls,sourceReview.proof_calls],[false,false,0,0]);
same('source/API-root-alias',F['compile_source/independent_source_API_review.json'],F['reference/root_source_api_adoption.json']);
same('source/historical-counts',[hist.accepted_import_module_count,hist.pending_import_module_count,hist.all_import_module_count,hist.target_closure_module_count],[31,1,32,33]);
same('source/historical-pending-count',hist.pending_modules.length,1);
same('source/historical-pending-originals',[hist.pending_modules[0].object_sha256,hist.pending_modules[0].object_bytes,hist.pending_modules[0].full_acceptance],[null,null,null]);
same('root/current-counts',[rootInv.accepted_import_module_count,rootInv.pending_import_module_count,rootInv.all_import_module_count,rootInv.target_closure_module_count],[32,0,32,33]);
same('root/all-historical-rows',rootInv.modules.slice(0,31),hist.modules);
same('root/sole-new-row',rootInv.modules[31].module,'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture');
same('root/unchanged-source',rootInv.source,hist.source);
same('root/binding-status',rootBinding.status,'ACTUAL_LOOKUP_FULL_BOUND_TARGET_SOURCE_API_RETAINED');
same('root/binding-source',[rootBinding.source_preparation,rootBinding.source.sha,rootBinding.source.bytes],[C.source_commit,C.source.sha256,C.source.bytes]);
same('root/binding-api',[rootBinding.source_API_commit,rootBinding.source_API.sha,rootBinding.source_API.bytes],[C.source_api_commit,C.source_api.sha256,C.source_api.bytes]);
same('root/binding-scope',[rootBinding.accepted_imports,rootBinding.target_closure,rootBinding.endpoint_count,rootBinding.endpoints],[32,33,4,C.endpoints]);
same('root/binding-no-target',[rootBinding.source_changed,rootBinding.target_full_acceptance],[false,false]);
same('root/binding-full',[rootBinding.lookup_FULL_commit,rootBinding.lookup_FULL.sha,rootBinding.lookup_original_official_report.sha],[gate.actual_full_acceptance_commit,gate.actual.root_full_acceptance.sha256,gate.actual.official_report.sha256]);
same('prepared/scope',[prepared.accepted_modules,prepared.target_closure,prepared.required_paths,prepared.distinct_payloads],[32,33,64,64]);
same('prepared/typed-boundary',[prepared.dependency_only,prepared.original_destination_and_locator_bytes_unchanged,prepared.object_reconstruction,prepared.preparation_original_reads],[true,true,0,0]);
same('prepared/binding-commit',prepared.dependency_binding_commit,C.actual_binding_commit);
same('prepared/source',[prepared.target_source.sha,prepared.target_source.bytes],[C.source.sha256,C.source.bytes]);
const rawByName=Object.fromEntries(rootInv.modules.map(r=>[r.module,r])),byName=Object.fromEntries(inv.modules.map(r=>[r.module,r]));
same('imports/unique-count',[inv.modules.length,Object.keys(byName).length],[32,32]);
same('imports/names',Object.keys(byName).sort(),Object.keys(rawByName).sort());
const pairMap={},importFiles={};
for(const row of inv.modules){
 const original=rawByName[row.module];pairMap[row.module]={source:row.source_sha256,object:row.object_sha256};
 same('imports/'+row.module+'/graph',row.direct_p196_imports,original.direct_p196_imports);
 check('imports/'+row.module+'/parents-present',row.direct_p196_imports.every(x=>byName[x]!==undefined));
 for(const[k,suffix]of [['source','.lean'],['object','.olean']]){
  same('imports/'+row.module+'/'+k+'-hash',row[k+'_sha256'],original[k+'_sha256']);
  same('imports/'+row.module+'/'+k+'-bytes',row[k+'_bytes'],original[k+'_bytes']);
  same('imports/'+row.module+'/'+k+'-path',row[k],'anchored_successor_normalization/native/lean/'+row.module.replaceAll('.','/')+suffix);
  importFiles[C.root+'/'+row[k]]={sha256:row[k+'_sha256'],bytes:row[k+'_bytes']};
 }
}
same('imports/expected-pairs',pairMap,binding.accepted_module_pins);
same('imports/known-rows',known.modules,inv.modules);
same('imports/path-aliases',binding.source_path_aliases,inv.source_path_aliases);
same('imports/alias-count',inv.source_path_aliases.length,2);
for(const a of inv.source_path_aliases)for(const k of ['source','object']){
 same('alias/'+a.module+'/'+k+'-old',a[k+'_from'],rawByName[a.module][k]);
 same('alias/'+a.module+'/'+k+'-new',a[k+'_to'],byName[a.module][k]);
 same('alias/'+a.module+'/'+k+'-hash',a[k+'_sha256'],byName[a.module][k+'_sha256']);
}
const visited=new Set(),active=new Set();
function walk(m){if(active.has(m))throw Error('Metadata import cycle '+m);if(visited.has(m))return;active.add(m);for(const p of byName[m].direct_p196_imports)walk(p);active.delete(m);visited.add(m)}
for(const d of inv.direct_p196_imports)walk(d);same('imports/transitive-closure',Array.from(visited).sort(),Object.keys(byName).sort());
same('imports/direct',inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture']);
const knownLookup=gate.known_strict,lookupSource=get('reference/lookup_source_inventory.json'),lookupReceipt=get('reference/lookup_strict/compile_receipt.json'),lookupReport=get('reference/lookup_strict/compiled_only_report.json'),lookupRoot=get('reference/lookup_strict/root_strict_adoption.json');
const lookupPairs=Object.fromEntries(lookupSource.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));lookupPairs[knownLookup.module]={source:knownLookup.source_sha256,object:knownLookup.object_sha256};
same('lookup/actual-complete-pairs',lookupReport.complete_closure,lookupPairs);same('lookup/current-all-imports',pairMap,lookupPairs);
same('lookup/historical-strict-counts',[lookupRoot.accepted_imports,lookupRoot.total_closure,lookupRoot.restored_inputs,lookupRoot.protected_inputs],[31,32,81,82]);
same('lookup/historical-strict-only',[lookupRoot.strict_compilation_adopted,lookupRoot.official_replays,lookupRoot.full_kernel_acceptance,lookupRoot.original_intake_closed],[true,0,false,true]);
for(const k of ['module','source_sha256','source_bytes','object_sha256','object_bytes','compile_receipt_sha256'])same('lookup/strict-identity/'+k,lookupRoot[k],knownLookup[k]);
same('lookup/strict-receipt-success',[lookupReceipt.status,lookupReceipt.returncode,lookupReceipt.protected_inputs_unchanged],['COMPILER_SUCCESS',0,true]);
same('lookup/strict-protection-count',Object.keys(lookupReceipt.protected_inputs_before).length,82);
same('lookup/strict-protections',lookupReceipt.protected_inputs_before,lookupReceipt.protected_inputs_after);
same('lookup/gate-schema',gate.schema,'p196-native-lookup-pool-transport-lookup-full-activation-gate-v1');
same('lookup/gate-final-scope',[gate.full_acceptance_pending,gate.required_dependencies_after_acceptance,gate.target_closure],[false,32,33]);
for(const[role,d]of Object.entries(gate.actual)){desc('lookup/actual/'+role,d);const data=get(d.path);same('lookup/schema/'+role,data.schema,gate.actual_schemas[role]);const q=gate.actual_statuses[role];same('lookup/status/'+role,q.selector.reduce((x,k)=>x[k],data),q.value)}
const fullRoot=get(gate.actual.root_full_acceptance.path),fullExpected={module:knownLookup.module,source_sha256:knownLookup.source_sha256,object_sha256:knownLookup.object_sha256,object_bytes:knownLookup.object_bytes,compile_receipt_sha256:knownLookup.compile_receipt_sha256,primary_sha256:gate.actual.primary.sha256,official_receipt_sha256:gate.actual.official_receipt.sha256,invocation_receipt_sha256:gate.actual.invocation_receipt.sha256,official_report_sha256:gate.actual.official_report.sha256,full_kernel_acceptance:true,official_replay_count:1,endpoints:gate.required_full_scope.endpoints};
same('lookup/root-selector-keys',Object.keys(gate.actual_root_fields).sort(),Object.keys(fullExpected).sort());
for(const[k,expected]of Object.entries(fullExpected)){const selector=gate.actual_root_fields[k];check('lookup/selector-bound/'+k,Array.isArray(selector)&&selector.length>0&&selector.length<=8&&selector.every(x=>typeof x==='string'&&x.length>0&&x.length<=128));same('lookup/root-selector/'+k,selector.reduce((x,p)=>x[p],fullRoot),expected)}
const fullPeer=get(gate.independent_actual_peer.path);same('lookup/full-peer-status',fullPeer.status,gate.independent_actual_peer.status);same('lookup/full-peer-pin',pin(gate.independent_actual_peer.path).sha256,gate.independent_actual_peer.sha256);
const priorPaths=Object.fromEntries(prepared.destinations.map(x=>[x.path,x])),dest=Object.fromEntries(req.destinations.map(x=>[x.path,x]));
same('prepared/exact64path-map',Object.fromEntries(Object.entries(priorPaths).map(([p,r])=>[p,{sha256:r.sha256,bytes:r.bytes}])),importFiles);
for(const[p,row]of Object.entries(priorPaths)){same('prepared/row/'+p,dest[p],row);same('prepared/locator/'+p,req.contents[row.content_key],prepared.contents[row.content_key]);}
const foundation=prepared.contents[byName['P196.Foundations.LychrelDigitSums'].object_sha256];same('prepared/foundation-kind',foundation.kind,'artifact_member');same('prepared/foundation-artifact',foundation.artifact_id,17789011542);check('prepared/no-fabricated-foundation-git',foundation.blob===undefined);
const expectedFiles={...importFiles};
for(const [p,s,b]of [['anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean',req.runtime.compiler_sha256,8880],['anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker',req.runtime.checker_sha256,154840392]])expectedFiles[C.root+'/'+p]={sha256:s,bytes:b};
same('requirements/evidence-count',contracts.evidence_aliases.length,20);
for(const row of contracts.evidence_aliases){desc('evidence/'+row.package_path,{path:row.package_path,sha256:row.sha256,bytes:row.bytes});const p=C.root+'/'+row.workspace_relative;check('evidence/unique-owned/'+row.package_path,expectedFiles[p]===undefined&&p.startsWith(C.root+'/'+C.slug+'/first_compile/'));expectedFiles[p]={sha256:row.sha256,bytes:row.bytes};}
same('requirements/complete-map',Object.fromEntries(req.destinations.map(r=>[r.path,{sha256:r.sha256,bytes:r.bytes}])),expectedFiles);
same('requirements/counts',[req.destinations.length,Object.keys(dest).length,req.required_paths,Object.keys(req.contents).length,req.distinct_payloads],[86,86,86,85,85]);
same('requirements/bytes',[req.required_bytes,req.unique_bytes],[req.destinations.reduce((n,r)=>n+r.bytes,0),Object.values(req.contents).reduce((n,r)=>n+r.bytes,0)]);
for(const row of req.destinations){same('requirements/key/'+row.path,row.content_key,row.sha256);same('requirements/content/'+row.path,[req.contents[row.content_key].sha256,req.contents[row.content_key].bytes],[row.sha256,row.bytes]);}
same('requirements/no-unused-contents',Object.keys(req.contents).sort(),[...new Set(req.destinations.map(r=>r.content_key))].sort());
same('requirements/only-two-artifacts',req.artifacts.map(r=>r.artifact_id).sort(),[17786433755,17789011542]);
same('requirements/runtime-original',req.runtime,prepared.runtime);same('requirements/common-artifact',req.artifacts.find(r=>r.artifact_id===17789011542),prepared.artifacts[0]);
const runtime=get(contracts.runtime_descriptors.path);same('requirements/runtime-descriptors',[req.artifacts,req.runtime],[runtime.artifacts,runtime.runtime]);
same('execution-inputs/complete-map',inputs.protected_files,Object.entries(expectedFiles).sort(([a],[b])=>a.localeCompare(b)).map(([path,x])=>({path,...x})));
same('execution-inputs/requirements-pin',inputs.requirements_sha256,pin('requirements.json').sha256);
same('checkout/counts',[index.entries.length,index.entry_count,N.checkoutCount],[55,55,55]);
const expectedCheckout=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
same('checkout/exact-entries',index.entries,expectedCheckout);
same('checkout/tree',index.git_tree,gitTreeFromRows(index.entries.map(x=>({path:x.sha256,...x})),H));
same('checkout/bytes',[index.total_payload_bytes,index.maximum_payload_bytes],[index.entries.reduce((n,r)=>n+r.bytes,0),Math.max(...index.entries.map(r=>r.bytes))]);
same('checkout/requirements-pin',index.origin_requirements,pin('requirements.json'));
for(const row of index.entries)same('checkout/alias/'+row.sha256,A['checkout_payloads/'+row.sha256],{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
same('checkout/transport-scope',[transport.current_records.destinations,transport.current_records.distinct_payload_locators,transport.current_records.required_source_object_rows,transport.current_records.target_evidence_rows,transport.checkout.unique_payloads],[86,85,64,20,55]);
same('plan/scope',[plan.accepted_dependencies,plan.required_dependencies,plan.target_closure,plan.endpoint_count,plan.protected_paths,plan.distinct_payloads,plan.prospective_compile_protection_entries],[32,32,33,4,86,85,87]);
same('plan/source',[plan.compile_preparation_commit,plan.source_sha256,plan.source_bytes],[C.source_commit,C.source.sha256,C.source.bytes]);
same('plan/endpoint-order',plan.endpoints,C.endpoints);same('endpoint-plan/order',ep.endpoints,C.endpoints);
same('plan/strict-limits',[plan.first_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib],[60,8589934592,1,262144]);
same('contract/limits',[cc.compiler_timeout_seconds,cc.address_space_limit_bytes,cc.lean_threads,cc.stack_kib,cc.warning_as_error],[60,8589934592,1,262144,true]);
same('plan/permissions',transport.workflow_permissions,{actions:'read',contents:'read'});
same('plan/review-status',plan.required_review_status,'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_HOSTED_FIRST_COMPILE_PACKET');
const named={acceptance_contracts_sha256:'acceptance_contracts.json',accepted_import_receipt_sha256:'accepted_imports.json',accepted_import_source_inventory_sha256:'reference/pool_source/import_inventory.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',compile_contract_sha256:'compile_source/first_compile_contract.json',dependency_binding_sha256:'dependency_binding.json',dependency_guard_sha256:'require_actual_dependencies.py',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',harness_sha256:'compile_source/harness/compile_new_module.py',installer_sha256:'install_new_source.py',inventory_sha256:'compile_source/harness/import_inventory.json',lookup_full_gate_sha256:'lookup_full_gate.json',parent_source_inventory_sha256:'history/parent_source_inventory.json',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',workflow_sha256:'workflow.yml.draft',source_api_review_sha256:'compile_source/independent_source_API_review.json'};
for(const[k,p]of Object.entries(named))same('plan/named-pin/'+k,plan[k],pin(p).sha256);
same('plan/compile-source-count',plan.compile_source_files.length,7);for(const r of plan.compile_source_files)desc('plan/compile-source/'+r.path,{...r,path:'compile_source/'+r.path});
const parent=get('history/parent_source_inventory.json');same('source/preparation-count',[parent.files.length,plan.parent_source_files],[50,50]);same('source/preparation-boundary',[parent.commit,parent.prefix],[C.source_commit,C.source_prefix]);for(const r of parent.files)same('source/preparation-alias/'+r.path,A['reference/pool_source/'+r.path],{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
for(const[p,d]of Object.entries(D)){const parentRaw=p==='owned_decoder/decode_owned_original.js'?F['owned_decoder/reference/accepted_decoder.js']:F['reference/accepted_recipe/'+p];same('derivation/'+p+'/parent',H.identity(parentRaw),d.parent);let raw=parentRaw;for(let i=0;i<d.edits.length;i++){const e=d.edits[i];same('derivation/'+p+'/forward-count/'+i,raw.split(e.from).length-1,e.count);raw=raw.split(e.from).join(e.to)}same('derivation/'+p+'/forward-output',raw,F[p]);same('derivation/'+p+'/output-pin',pin(p),d.derived);for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];same('derivation/'+p+'/inverse-count/'+i,raw.split(e.to).length-1,e.count);raw=raw.split(e.to).join(e.from)}same('derivation/'+p+'/inverse-output',raw,parentRaw);}
const spans=get('unchanged_source_spans.json').spans;for(const r of spans){const before=F['reference/accepted_recipe/'+r.path].slice(r.parent_character_offset,r.parent_character_offset+r.bytes),after=F[r.path].slice(r.current_character_offset,r.current_character_offset+r.bytes);same('span/'+r.path+'/'+r.name,before,after);same('span-pin/'+r.path+'/'+r.name,H.identity(after),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});}
const coor=F['run_first_compile.py'],restorer=F['restore_inputs.py'],guard=F['require_actual_dependencies.py'],harness=F['compile_source/harness/compile_new_module.py'];
check('coordinator/plan-literal',coor.includes("PLAN_SHA = '"+pin('plan.json').sha256+"'"));
same('coordinator/both-source-size-guards',coor.split("plan['source_sha256'], 6763").length-1,2);
check('coordinator/endpoint-scope',coor.includes("plan['endpoint_count'] == 4")&&coor.includes("review['endpoint_count'] == 4"));
check('coordinator/protection-literal',coor.includes("PROTECTED_COUNT = int('86')"));
check('coordinator/parent-files-literal',coor.includes("len(parent_inventory['files']) == 50"));
check('coordinator/dependency-status',coor.includes("'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING'")&&guard.includes("'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING'"));
for(const [literal,value]of [['REQUIREMENTS_SHA',pin('requirements.json').sha256],['ORIGINAL_REQUIREMENTS_SHA',pin('requirements.json').sha256],['CHECKOUT_INDEX_SHA',pin('checkout_payload_index.json').sha256],['CHECKOUT_TREE',index.git_tree]])check('restorer/pin/'+literal,restorer.includes(literal+" = '"+value+"'"));
check('restorer/index-bytes',restorer.includes('CHECKOUT_INDEX_BYTES = '+pin('checkout_payload_index.json').bytes));
check('restorer/scope',restorer.includes("len(contents) == int('85')")&&restorer.includes("== int('86')")&&restorer.includes('== 55')&&restorer.includes('== 6647199'));
check('harness/warning-fatal',harness.includes('warningAsError=true'));
check('harness/import-and-protection-count',harness.includes('len(rows)!=64')&&harness.includes('len(rows)!=86'));
check('guard/no-unrelated-Numeric-branch',!/\bnumeric_(?:full|primary|pairs|module)\b/.test(guard));
check('guard/exact-historical-current-boundary',guard.includes("root_inventory['modules'][:31] == source_inventory['modules']")&&guard.includes("requirements['contents'][row['content_key']] == prepared_imports['contents'][row['content_key']]"));
const block=coor.slice(coor.indexOf('    bindings = {'),coor.indexOf('\n    for key, value in bindings.items():')),keys=[...block.matchAll(/'([a-z0-9_]+_sha256)'(?=:)/g)].map(x=>x[1]);
same('dispatch/exact-source-block',dispatch.literal_source_block,block);same('dispatch/digest-keys',dispatch.exact_named_digest_keys,keys);same('dispatch/key-count',keys.length,20);
same('dispatch/coordinator-pin',dispatch.coordinator,pin('run_first_compile.py'));
same('decoder/exact-source',[dc.decoder_sha256,dc.decoder_bytes,dc.decoder_git_blob],[pin('owned_decoder/decode_owned_original.js').sha256,pin('owned_decoder/decode_owned_original.js').bytes,pin('owned_decoder/decode_owned_original.js').git_blob]);
same('decoder/exact-producer',[dc.producer_sha256,dc.producer_bytes,dc.producer_git_blob],[pin('print_retained_diagnostics.py').sha256,pin('print_retained_diagnostics.py').bytes,pin('print_retained_diagnostics.py').git_blob]);
same('decoder/roles-scope',[dc.fixed_role_count,dc.maximum_file_bytes,dc.maximum_total_bytes,dc.maximum_original_log_utf8_bytes,dc.chunk_bytes],[23,4194304,16777216,67108864,3072]);
same('decoder/producer-role-contract',dc.fixed_roles,pc.fixed_roles);
const decoder=F['owned_decoder/decode_owned_original.js'];check('decoder/function-name',decoder.includes('function decodeNativeLookupPoolTransportOwnedCompileDiagnostics(log)'));
same('decoder/unchanged-helper-count',dc.unchanged_helpers.length,5);
for(const r of dc.unchanged_helpers){const raw=decoder.slice(r.current_character_offset,r.current_character_offset+r.bytes),old=F['owned_decoder/reference/accepted_decoder.js'].slice(r.parent_character_offset,r.parent_character_offset+r.bytes);same('decoder/helper/'+r.name,raw,old);same('decoder/helper-pin/'+r.name,H.identity(raw),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});}
const cap=dc.whole_input_UTF8_gate,capRaw=decoder.slice(cap.current_begin,cap.current_begin+cap.bytes);same('decoder/UTF8-gate-pin',H.identity(capRaw),{bytes:cap.bytes,sha256:cap.sha256,git_blob:cap.git_blob});check('decoder/UTF8-before-split-and-JSON',cap.current_begin+cap.bytes<decoder.indexOf("log.split(")&&cap.current_begin+cap.bytes<decoder.indexOf("JSON.parse("));check('decoder/reject-unpaired-surrogates',capRaw.includes('code>=0xD800&&code<=0xDFFF'));
same('decoder/review-pending',[dc.decoder_source_review_pending,dc.actual_source_commit,dc.actual_run_id,dc.actual_job_id,dc.actual_original_log_sha256],[true,null,null,null,null]);
same('intake/actual-all-null',[intake.actual_source_commit,intake.actual_run_id,intake.actual_job_id,intake.actual_run_attempt,intake.actual_log_sha256,intake.actual_log_bytes],[null,null,null,null,null,null]);
same('intake/counters',[intake.original_log_requests,intake.decoder_invocations,intake.original_artifact_acquisitions],[0,0,0]);
same('intake/current-plan',intake.plan,pin('plan.json'));same('intake/current-coordinator',intake.coordinator,pin('run_first_compile.py'));
for(const k of ['actual_object','actual_compile_receipt','first_compile_source_commit','first_compile_run_id','first_compile_job_id','first_compile_artifact_id'])same('plan/future/'+k,plan[k],null);
for(const k of ['old_import_compiles','old_proof_replays','official_replays','fresh_imported_axiom_audits','new_original_intake_calls','original_local_compiler_calls','original_local_checker_calls'])same('plan/zero/'+k,plan[k],0);
same('plan/unresolved',[plan.full_kernel_acceptance,plan.execution_authorized,plan.P196],[false,false,'UNRESOLVED']);
return {schema:'p196-pooltransport-first-compile-new-source-metadata-checks-v1',status:checks.every(x=>x.pass)?'PASS_METADATA_ONLY_SUBJECT_NOT_EXECUTED':'METADATA_FINDING',checks_total:checks.length,checks_pass:checks.filter(x=>x.pass).length,all_checks_pass:checks.every(x=>x.pass),checks,subject_calls:0,compiler_calls:0,proof_calls:0,decoder_invocations:0,fixture_calls:0,original_calls:0,old_validator_replays:0};
}
return validatePoolMetadata;
