'use strict';
// New source-text and JSON-data comparisons only. No subject program is imported,
// parsed as Python, evaluated, instantiated, or executed. No earlier validator runs.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),util=require('util');
const base=path.resolve(__dirname,'..'), B=path.join(base,'corrected_gate_packet/packet');
const out=path.join(base,'gate_correction_0001/new_gate_comparisons');
if(fs.existsSync(out))throw Error('This new comparison output already exists; do not replay');
const raw=n=>fs.readFileSync(path.join(B,n),'utf8'), doc=n=>JSON.parse(raw(n));
const pin=s=>{const b=Buffer.from(s);return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const rows=[],inputs=new Map(),matched=[];
const input=n=>{if(!inputs.has(n))inputs.set(n,pin(raw(n)));return raw(n);};
const record=(id,source,expression,observed,expected,extra={})=>{const pass=util.isDeepStrictEqual(observed,expected);rows.push({id,source,expression,observed:observed===undefined?{missing:true}:observed,expected,pass,...extra});return pass;};
function capture(n,id,re,expected,numeric=false){const text=input(n),m=text.match(re);matched.push({path:n,id,expression:re.source,offset:m?.index??null,excerpt:m?.[0]??null});record(id,n,re.source,m?(numeric?Number(m[1]):m[1]):undefined,expected);}
function literal(n,id,text,fixture,expected=true){record(id,n,text,input(n).includes(text)&&util.isDeepStrictEqual(fixture,expected),true,{fixture_observed:fixture,fixture_expected:expected});}
function equals(id,observed,expected,note){record(id,'current JSON fixtures',note,observed,expected);}
const R='restore_inputs.py',G='require_actual_dependencies.py',C='run_first_compile.py',I='install_new_source.py',H='compile_source/harness/compile_new_module.py',W='official/run_same_object.py',O='official/replay_owned_module.py',P='print_retained_diagnostics.py',X='owned_decoder/decode_owned_original.js';
const plan=doc('plan.json'),req=doc('requirements.json'),index=doc('checkout_payload_index.json'),inv=doc('compile_source/harness/import_inventory.json'),ep=doc('compile_source/harness/endpoint_plan.json'),api=doc('compile_source/independent_source_API_review.json'),full=doc('reference/pool_full_acceptance.json'),accepted=doc('accepted_imports.json'),ex=doc('compile_source/harness/execution_inputs.json'),contract=doc('compile_source/first_compile_contract.json'),shape=doc('expected_official_protection_shape.json'),budget=doc('stdout_budget.json'),exp=doc('stdout_export_contract.json'),dc=doc('owned_decoder/binding_contract.json'),intake=doc('original_intake_contract.json'),parent=doc('history/parent_source_inventory.json');
const oldReq=doc('reference/accepted_pool_compile/requirements.json'),oldIndex=doc('reference/accepted_pool_compile/checkout_payload_index.json'),oldInv=doc('reference/accepted_pool_compile/compile_source/harness/import_inventory.json'),oldPlan=doc('reference/accepted_pool_compile/plan.json');
const sourcePin=pin(raw('compile_source/NativeFiniteLabelAgreement.lean.txt'));
const sizes={count:index.entries.length,total:index.entries.reduce((s,r)=>s+r.bytes,0),maximum:Math.max(...index.entries.map(r=>r.bytes)),paths:req.destinations.length,payloads:Object.keys(req.contents).length,imports:inv.modules.length,endpoints:ep.endpoints.length};
// Directly compare the executable restorer literals with actual indexed data.
capture(R,'R01',/len\(index\['entries'\]\) == (\d+)/,sizes.count,true);
capture(R,'R02',/len\(actual\) == index\['entry_count'\] == (\d+)/,sizes.count,true);
capture(R,'R03',/index\['total_payload_bytes'\] == (\d+)/,sizes.total,true);
capture(R,'R04',/index\['maximum_payload_bytes'\] == (\d+)/,sizes.maximum,true);
capture(R,'R05',/^CHECKOUT_INDEX_BYTES = (\d+)/m,pin(raw('checkout_payload_index.json')).bytes,true);
capture(R,'R06',/^CHECKOUT_INDEX_SHA = '([^']+)'/m,pin(raw('checkout_payload_index.json')).sha256);
capture(R,'R07',/^CHECKOUT_TREE = '([^']+)'/m,index.git_tree);
capture(R,'R08',/^ORIGINAL_REQUIREMENTS_SHA = '([^']+)'/m,pin(raw('requirements.json')).sha256);
capture(R,'R09',/^REQUIREMENTS_SHA = '([^']+)'/m,pin(raw('requirements.json')).sha256);
capture(R,'R10',/index\['schema'\] == '([^']+)'/,index.schema);
capture(R,'R11',/^REPOSITORY = '([^']+)'/m,index.repository);
capture(R,'R12',/index\['relative_directory'\] == '([^']+)'/,index.relative_directory);
capture(R,'R13',/len\(rows\) == len\(\{x\['path'\] for x in rows\}\) == int\('(\d+)'\)/,sizes.paths,true);
capture(R,'R14',/len\(contents\) == int\('(\d+)'\)/,sizes.payloads,true);
capture(R,'R15',/requirements\['required_paths'\] == int\('(\d+)'\)/,sizes.paths,true);
capture(R,'R16',/requirements\['accepted_dependencies'\] == (\d+)/,sizes.imports,true);
capture(R,'R17',/requirements\['required_dependencies'\] == (\d+)/,sizes.imports,true);
capture(R,'R18',/requirements\['target_closure'\] == (\d+)/,sizes.imports+1,true);
capture(R,'R19',/requirements\['status'\] == '([^']+)'/,req.status);
capture(R,'R20',/'source_object_import_pairs': (\d+)/,sizes.imports,true);
capture(R,'R21',/^DOWNLOADER_SHA = '([^']+)'/m,pin(raw('helpers/download_bootstrap_artifacts.py')).sha256);
capture(R,'R22',/^RUNTIME_RESTORER_SHA = '([^']+)'/m,pin(raw('helpers/restore_runtime_portable.py')).sha256);
literal(R,'R23',"requirements['source_api_review_pending'] is False",req.source_api_review_pending,false);
literal(R,'R24',"index['origin_requirements']['sha256'] == ORIGINAL_REQUIREMENTS_SHA",index.origin_requirements.sha256,pin(raw('requirements.json')).sha256);
equals('R25',index.origin_requirements,pin(raw('requirements.json')),'Exact original requirements bytes/Git/SHA bound by the checkout index');
equals('R26',req.workspace_root,'/workspace/scratch/41adaf5a294f','Restorer ROOT literal agrees with every destination root');
equals('R27',[index.entry_count,index.total_payload_bytes,index.maximum_payload_bytes],[sizes.count,sizes.total,sizes.maximum],'Index header equals its actual entries');
const needed={};
for(const [key,row] of Object.entries(req.contents)){
 const carrier=row.kind==='git_blob'?row:['gzip_decode','zip_member','base64_zip_member'].includes(row.kind)?row.carrier:null;
 if(carrier){const bound=Number(input(R).match(/0 <= row\['bytes'\] <= (\d+)/)[1]);record('R28/'+key,R,"0 <= row['bytes'] <= "+bound,Number.isSafeInteger(carrier.bytes)&&carrier.bytes>=0&&carrier.bytes<=bound,true);record('R29/'+key,R,"row.get('repository') == REPOSITORY",carrier.repository,index.repository);const v={sha256:carrier.sha256,git_blob:carrier.blob,bytes:carrier.bytes};if(needed[v.sha256])record('R30/'+key,R,'Consistent repeated payload descriptor',needed[v.sha256],v);needed[v.sha256]=v;}
}
equals('R31',Object.keys(needed).length,sizes.count,'Number of actual same-repository Git payloads including nested carriers');
for(const row of index.entries)record('R32/'+row.sha256,R,'actual == expected',row,needed[row.sha256]);
const sorted=Object.entries(needed).sort(([a],[b])=>a.localeCompare(b));const treeBody=Buffer.concat(sorted.map(([name,r])=>Buffer.concat([Buffer.from('100644 '+name+'\0'),Buffer.from(r.git_blob,'hex')])));const treeGit=crypto.createHash('sha1').update(Buffer.concat([Buffer.from('tree '+treeBody.length+'\0'),treeBody])).digest('hex');
equals('R33',treeGit,index.git_tree,'New exact Git-tree serialization of the 63 current payload descriptors; no blob read');
for(const p of [R,G,C,I,H,W,O,P])inputs.set(p,pin(raw(p)));
// Current installer and strict harness gates use the unchanged accepted source.
capture(I,'I01',/contract\['schema'\]=='([^']+)'/,contract.schema);
capture(I,'I02',/contract\['status'\]=='([^']+)'/,contract.status);
capture(I,'I03',/contract\['source_boundary_commit'\]=='([^']+)'/,contract.source_boundary_commit);
capture(I,'I04',/contract\['source_review_status'\]=='([^']+)'/,api.status);
capture(I,'I05',/contract\['protected_paths'\]==(\d+)/,sizes.paths,true);
capture(I,'I06',/hashlib.sha256\(contract_raw\).hexdigest\(\)=='([^']+)'/,pin(raw('compile_source/first_compile_contract.json')).sha256);
capture(I,'I07',/contract\['source_sha256'\]=='([^']+)'/,sourcePin.sha256);
equals('I08',contract.source_bytes,sourcePin.bytes,'Exact accepted target source length; never append axiom commands');
literal(I,'I09',"dst==D/'source_api_review.json'",req.destinations.some(r=>r.path===req.workspace_root+'/native_finite_label_agreement/first_compile/source_api_review.json'),true);
capture(H,'H01',/data\["schema"\]!="([^"]+)"/,accepted.schema);
capture(H,'H02',/data\["status"\]!="([^"]+)"/,accepted.status);
capture(H,'H03',/data\["accepted_dependency_modules"\]!=(\d+)/,sizes.imports,true);
capture(H,'H04',/data\["required_dependency_modules"\]!=(\d+)/,sizes.imports,true);
capture(H,'H05',/data\["target_closure_modules"\]!=(\d+)/,sizes.imports+1,true);
capture(H,'H06',/if len\(rows\)!=(\d+) or len\(\{row\["path"\] for row in rows\}\)!=(?:\d+):raise RuntimeError\("accepted import receipt count"\)/,accepted.protected_files.length,true);
capture(H,'H07',/extra\["status"\]!="([^"]+)"/,ex.status);
capture(H,'H08',/extra\["dependency_count"\]!=(\d+)/,sizes.imports,true);
capture(H,'H09',/extra\["complete_closure_count"\]!=(\d+)/,sizes.imports+1,true);
capture(H,'H10',/if len\(rows\)!=(\d+) or len\(\{row\["path"\] for row in rows\}\)!=(?:\d+):raise RuntimeError\("finite-label protection count"\)/,ex.protected_files.length,true);
capture(H,'H11',/if sha\(rp\)!="([^"]+)"/,pin(raw('accepted_imports.json')).sha256);
capture(H,'H12',/if sha\(extra_path\)!="([^"]+)"/,pin(raw('compile_source/harness/execution_inputs.json')).sha256);
capture(H,'H13',/if sha\(LEAN\)!="([^"]+)"/,req.runtime.compiler_sha256);
capture(H,'H14',/if args.module not in \{"([^"]+)"\}/,plan.module);
literal(H,'H15','if not 1<=args.seconds<=1200:raise ValueError("per-file bound")',plan.first_timeout_seconds>=1&&plan.first_timeout_seconds<=1200,true);
literal(H,'H16','if not 1<=args.stack_kib<=262144:raise ValueError("stack bound")',plan.stack_kib>=1&&plan.stack_kib<=262144,true);
literal(H,'H17','resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))',plan.address_space_limit_bytes,8*1024**3);
literal(H,'H18','cmd=[str(LEAN),"-j1",f"-s{args.stack_kib}","-DwarningAsError=true"',[plan.lean_threads,plan.warning_as_error,plan.stack_kib],[1,true,262144]);
// Every current plan count/status/source-origin gate, including inherited historical scope.
capture(C,'C01',/^PLAN_SHA = '([^']+)'/m,pin(raw('plan.json')).sha256);
capture(C,'C02',/^PROTECTED_COUNT = int\('(\d+)'\)/m,sizes.paths,true);
capture(C,'C03',/plan\['status'\] == '([^']+)'/,plan.status);
capture(C,'C04',/^MODULE = '([^']+)'/m,inv.module);
capture(C,'C05',/inventory\['required_dependency_modules'\] == (\d+)/,inv.modules.length,true);
capture(C,'C06',/inventory\['accepted_dependency_modules'\] == (\d+)/,inv.accepted_dependency_modules,true);
capture(C,'C07',/inventory\['pending_full_dependency_modules'\] == (\d+)/,inv.pending_full_dependency_modules,true);
capture(C,'C08',/inventory\['prospective_total_module_closure'\] == (\d+)/,inv.prospective_total_module_closure,true);
capture(C,'C09',/len\(parent_inventory\['files'\]\) == (\d+)/,parent.files.length,true);
capture(C,'C10',/len\(files\) == len\(\{row\['path'\] for row in files\}\) == (\d+)/,plan.compile_source_files.length,true);
capture(C,'C11',/plan\['source_bytes'\] == (\d+)/,sourcePin.bytes,true);
capture(C,'C12',/plan\['source_sha256'\] == '([^']+)'/,sourcePin.sha256);
capture(C,'C13',/plan\['source_api_review_sha256'\] == '([^']+)'/,pin(raw('compile_source/independent_source_API_review.json')).sha256);
capture(C,'C14',/plan\['address_space_limit_bytes'\] == (\d+)/,contract.address_space_limit_bytes,true);
capture(C,'C15',/plan\['first_timeout_seconds'\] == plan\['official_timeout_per_step'\] == (\d+)/,contract.compiler_timeout_seconds,true);
capture(C,'C16',/len\(new_closure\) == (\d+)/,inv.modules.length+1,true);
literal(C,'C17',"['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'], 'Exact new direct imports'",inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']);
equals('C18',raw('compile_source/NativeFiniteLabelAgreement.lean.txt').split('\n').filter(s=>s.startsWith('import ')).flatMap(s=>s.split(/\s+/).slice(1)).filter(s=>s.startsWith('P196.')),inv.direct_p196_imports,'Literal P196 imports consumed by installed_closure; no Lean parser');
equals('C19',parent.commit,plan.compile_preparation_commit,'Exact immutable mathematical source origin');
equals('C20',parent.prefix,plan.parent_source_prefix,'Exact inherited source path origin');
const byName=new Map(inv.modules.map(r=>[r.module,r]));const reach=new Set(),todo=[...inv.direct_p196_imports];while(todo.length){const n=todo.pop();if(reach.has(n))continue;reach.add(n);const r=byName.get(n);if(!r){record('C21/'+n,C,'Reachability only through inventory modules',false,true);continue;}todo.push(...r.direct_p196_imports);}equals('C22',[...reach].sort(),[...byName.keys()].sort(),'Executable reached==set(by_name) guard against current graph');
literal(C,'C23',"plan['hosted_target_compile_limit'] == plan['planned_new_target_compiles'] == 1",[plan.hosted_target_compile_limit,plan.planned_new_target_compiles],[1,1]);
literal(C,'C24',"plan['planned_same_object_kernel_replays'] == plan['planned_fresh_imported_axiom_audits'] == 1",[plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits],[1,1]);
literal(C,'C25',"plan['target_source_modified_for_audit'] is False",plan.target_source_modified_for_audit,false);
equals('C26',plan.compiler_command,['python3','-B','native_finite_label_agreement/first_compile/harness/compile_new_module.py',plan.module,'--group','NativeFiniteLabelAgreement','--seconds','60','--stack-kib','262144'],'Exact effective compiler-helper argv, overriding donor defaults');
const planPins={restorer_sha256:R,installer_sha256:I,requirements_sha256:'requirements.json',harness_sha256:H,execution_inputs_sha256:'compile_source/harness/execution_inputs.json',workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:G,compile_contract_sha256:'compile_source/first_compile_contract.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',restoration_additions_sha256:'restoration_additions.json',official_wrapper_sha256:W,official_helper_sha256:O,stdout_producer_sha256:P,owned_decoder_source_sha256:X,owned_decoder_contract_sha256:'owned_decoder/binding_contract.json',expected_official_protection_shape_sha256:'expected_official_protection_shape.json'};
for(const [field,file] of Object.entries(planPins)){inputs.set(file,pin(raw(file)));equals('C27/'+field,plan[field],pin(raw(file)).sha256,'Current executable-consumer pin resolves to actual local exact source bytes: '+file);}
for(const row of plan.compile_source_files)equals('C28/'+row.path,[row.bytes,row.sha256],[pin(raw('compile_source/'+row.path)).bytes,pin(raw('compile_source/'+row.path)).sha256],'Seven current materialization count/size/digest gates');
for(const [n,v] of Object.entries({OLD_PLAN:pin(raw('reference/accepted_pool_compile/plan.json')).sha256,OLD_GUARD:pin(raw('reference/accepted_pool_compile/require_actual_dependencies.py')).sha256,OLD_COORDINATOR:pin(raw('reference/accepted_pool_compile/run_first_compile.py')).sha256,SOURCE:sourcePin.sha256,API:pin(raw('compile_source/independent_source_API_review.json')).sha256,FULL:pin(raw('reference/pool_full_acceptance.json')).sha256}))capture(G,'G01/'+n,new RegExp('^'+n+" = '([^']+)'",'m'),v);
capture(G,'G02',/FULL, (\d+)\)/,pin(raw('reference/pool_full_acceptance.json')).bytes,true);
capture(G,'G03',/API, (\d+)\)/,pin(raw('compile_source/independent_source_API_review.json')).bytes,true);
capture(G,'G04',/full\['status'\] == '([^']+)'/,full.status);
capture(G,'G05',/full\['schema'\] == '([^']+)'/,full.schema);
capture(G,'G06',/api\['status'\] == '([^']+)'/,api.status);
capture(G,'G07',/api\['reviewed_commit'\] == '([^']+)'/,api.reviewed_commit);
capture(G,'G08',/api\['source_bytes'\] == (\d+)/,sourcePin.bytes,true);
capture(G,'G09',/api\['endpoint_count'\] == (\d+)/,ep.endpoints.length,true);
capture(G,'G10',/full\['source_commit'\] == '([^']+)'/,full.source_commit);
capture(G,'G11',/full\['run_id'\] == (\d+)/,full.run_id,true);
capture(G,'G12',/full\['job_id'\] == (\d+)/,full.job_id,true);
capture(G,'G13',/full\['accepted_imports'\] == (\d+)/,oldInv.modules.length,true);
capture(G,'G14',/full\['total_closure'\] == (\d+)/,oldInv.modules.length+1,true);
literal(G,'G15',"full['source'] == "+JSON.stringify(full.source),full.source.sha256,inv.modules.find(r=>r.module===full.module).source_sha256);
literal(G,'G16',"full['object'] == "+JSON.stringify(full.object),full.object.sha256,inv.modules.find(r=>r.module===full.module).object_sha256);
literal(G,'G17',"full['root_full_adoption'] is True",full.root_full_adoption,true);
literal(G,'G18',"full['actual_intake_closed']['log_requests'] == full['actual_intake_closed']['decoder_invocations'] == 1",[full.actual_intake_closed.log_requests,full.actual_intake_closed.decoder_invocations],[1,1]);
literal(G,'G19',"full['actual_intake_closed']['artifact_reads'] == 0",full.actual_intake_closed.artifact_reads,0);
capture(G,'G20',/len\(old_paths\) == (\d+)/,oldReq.destinations.length,true);
capture(G,'G21',/len\(paths\) == len\(requirements\['destinations'\]\) == (\d+)/,sizes.paths,true);
capture(G,'G22',/len\(new_rows\) == len\(additions\['additions'\]\) == (\d+)/,sizes.paths-oldReq.destinations.length,true);
capture(G,'G23',/len\(requirements\['contents'\]\) == requirements\['distinct_payloads'\] == (\d+)/,sizes.payloads,true);
capture(G,'G24',/len\(entries\) == len\(index\['entries'\]\) == plan\['checkout_payload_count'\] == (\d+)/,sizes.count,true);
equals('G25',oldIndex.entries.length,plan.inherited_checkout_payloads,'Historical 55 remains intentional only for preserved donor rows');
equals('G26',Object.keys(oldReq.contents).length,plan.inherited_payload_locators,'Historical 85 locators remain intentional');
equals('G27',oldReq.destinations.length,plan.inherited_protected_paths,'Historical 86 prior paths remain intentional');
equals('G28',api.endpoints,plan.endpoints,'Existing API exact ordered endpoints');
// Same-object wrapper/helper gates and their concrete future protection shape.
capture(W,'W01',/^SOURCE_BYTES = (\d+)/m,sourcePin.bytes,true);
capture(W,'W02',/^SOURCE_SHA = '([^']+)'/m,sourcePin.sha256);
capture(W,'W03',/^HELPER_SHA = '([^']+)'/m,pin(raw(O)).sha256);
capture(W,'W04',/len\(original\) == len\(inputs\['protected_files'\]\) == (\d+)/,ex.protected_files.length,true);
capture(W,'W05',/len\(original\) == (\d+),/,ex.protected_files.length+1,true);
capture(W,'W06',/len\(before\) == (\d+) and plan\['prospective_official_protection_entries'\]/,new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(r=>r.path)).size,true);
capture(W,'W07',/len\(closure\) == (\d+)/,inv.modules.length+1,true);
capture(W,'W08',/endpoint\['endpoint_count'\] == (\d+)/,ep.endpoints.length,true);
capture(W,'W09',/len\(inventory\['modules'\]\) == (\d+)/,inv.modules.length,true);
capture(W,'W10',/plan\['official_timeout_per_step'\] == (\d+)/,plan.official_timeout_per_step,true);
equals('W11',shape.expected_complete_count,shape.original_fixed_files.length+shape.newly_bound_paths.length,'No duplicate future symbolic protection paths');
equals('W12',[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[94,23,117],'Current shape count headers');
const moduleSuffix=input(W).match(/helper.NS = '([^']+)'/);const nsSuffix=input(W).match(/helper.TARGETS = \{NAME: \('([^']+)'/);const targets=ep.endpoints.map(r=>r.name);
equals('W13',(moduleSuffix?.[1]||'')+plan.module.split('.').at(-1),plan.module,'Actual helper module expression, with wrapper override');
equals('W14',targets.map(e=>'Agent104.DFASafety.'+(nsSuffix?.[1]||'')+'.'+e),plan.endpoints,'Actual helper-qualified endpoint construction, preserving two names and order');
literal(W,'W15',"helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C",true,true);
literal(W,'W16',"helper.TARGETS = {NAME:",true,true);
literal(O,'O01',"'timeout_per_step':60",plan.official_timeout_per_step,60);
literal(O,'O02','timeout=60,preexec_fn=limits',plan.official_timeout_per_step,60);
literal(O,'O03','resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))',plan.address_space_limit_bytes,8*1024**3);
literal(O,'O04',"'-j1','-s262144','-DwarningAsError=true'",[plan.lean_threads,plan.stack_kib,plan.warning_as_error],[1,262144,true]);
literal(O,'O05',"names=['Agent104.DFASafety.'+space+'.'+e for e in eps]",true,true);
literal(W,'W17',"kind == ['official_kernel_replay', 'imported_axiom_audit'][ordinal]",true,true);
literal(W,'W18',"need(len(steps) == 2",plan.planned_same_object_kernel_replays+plan.planned_fresh_imported_axiom_audits,2);
literal(W,'W19',"str(rp.parent / 'AxiomAudit.lean')",plan.fresh_imported_audit_query,'import '+plan.module+'\n'+plan.endpoints.map(e=>'#print axioms '+e).join('\n')+'\n');
equals('W20',(raw('compile_source/NativeFiniteLabelAgreement.lean.txt').match(/^#print axioms /gm)||[]).length,0,'Accepted source has no inserted axiom commands; audit uses fresh import');
// Source-produced statuses must satisfy their actual downstream consumers.
const edges=[
 [H,'"COMPILER_SUCCESS"if rc==0',C,"cr['status'] == 'COMPILER_SUCCESS'"],
 [H,'"status":"RUNNING"',C,"started['status'] == 'RUNNING'"],
 [R,"'status': 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'",C,"restored['status'] == 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED'"],
 [I,"'status':'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL'",C,"installation['status'] == 'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL'"],
 [G,"'status': 'PASS_EXACT_ACCEPTED_POOL_FULL_FINITE_LABEL_IMPORT_BINDING'",C,"dependency_readback['status'] == 'PASS_EXACT_ACCEPTED_POOL_FULL_FINITE_LABEL_IMPORT_BINDING'"],
 [C,"'status': 'COMPILED_ONLY_OFFICIAL_PENDING'",W,"report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING'"],
 [O,"rec['status']='PASS'",W,"rec['status'] == 'PASS'"],
 [W,"'status': 'PASS_ACTUAL_FIRST_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AUDIT_REVIEW_PENDING'",C,"official['status'] == 'PASS_ACTUAL_FIRST_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AUDIT_REVIEW_PENDING'"]
];edges.forEach(([a,aa,b,bb],i)=>record('FLOW'+i,a+' -> '+b,'Literal emitted status / required status contract',[input(a).includes(aa),input(b).includes(bb)],[true,true],{producer_expression:aa,consumer_expression:bb,actual_execution_observed:false}));
// Exact bounded diagnostic source literals; no producer or decoder evaluation.
capture(X,'X01',/const MAX_ORIGINAL_LOG_UTF8_BYTES=(\d+)/,budget.maximum_original_utf8_log_bytes,true);
capture(X,'X02',/v.files_planned===(\d+)/,exp.roles.length,true);
capture(X,'X03',/v.maximum_file_bytes===(\d+)/,exp.maximum_file_bytes,true);
capture(X,'X04',/v.maximum_total_bytes===(\d+)/,exp.maximum_total_bytes,true);
capture(X,'X05',/v.chunk_bytes===(\d+)/,exp.chunk_bytes,true);
capture(X,'X06',/records.length===(\d+)/,exp.roles.length,true);
capture(X,'X07',/v.file_records.length===(\d+)/,exp.roles.length,true);
capture(X,'X08',/v.schema==='([^']+)'/,exp.protocol);
literal(P,'P01','MAX_FILE_BYTES = 4 * 1024 * 1024',exp.maximum_file_bytes,4*1024*1024);
literal(P,'P02','MAX_TOTAL_BYTES = 16 * 1024 * 1024',exp.maximum_total_bytes,16*1024*1024);
capture(P,'P03',/^CHUNK_BYTES = (\d+)/m,exp.chunk_bytes,true);
capture(P,'P04',/^PACKAGE = '([^']+)'/m,plan.package);
capture(P,'P05',/'schema': '([^']+owned-original-compile-official-stdout-v1)'/,exp.protocol);
const emittedRoles=[...input(P).matchAll(/^        \('([^']+)', (.+), (workspace|ROOT|STAGING)\),$/gm)].map(m=>({role:m[1],python_path_expression:m[2],python_root:m[3]}));
equals('P06',emittedRoles,exp.roles,'Actual producer selection list and exact role order');
equals('P07',emittedRoles.length,37,'Actual selection count accepted by all decoder begin/end gates');
equals('P08',budget.maximum_base64_payload_bytes_upper_bound,4*(Math.ceil(budget.maximum_raw_total_bytes/3)+emittedRoles.length-1),'Conservative independently padded file budget');
equals('P09',budget.maximum_chunk_records_upper_bound,Math.ceil(budget.maximum_raw_total_bytes/budget.chunk_bytes)+emittedRoles.length-1,'Conservative per-file chunk count');
equals('P10',budget.expected_success_exports,emittedRoles.length-exp.expected_success_absent_roles.length,'Expected successful exports are a future custody requirement');
for(const r of emittedRoles)literal(X,'XPATH/'+r.role,r.role,true,true);
// Metadata-only origin, status and count consumers at activation stay explicit.
const dispatch=doc('activation_dispatch_contract.json');
equals('D01',dispatch.digest_key_count,Object.keys(dispatch.digest_bindings).length,'Exact current source-derived dispatch digest count');
for(const key of ['plan_sha256','coordinator_sha256','restorer_sha256'])equals('D02/'+key,dispatch.digest_bindings[key],key==='plan_sha256'?pin(raw('plan.json')).sha256:key==='coordinator_sha256'?pin(raw(C)).sha256:pin(raw(R)).sha256,'New correction pin is carried through activation data');
for(const [n,s] of [['actual_source_commit',null],['actual_run_id',null],['actual_job_id',null],['actual_attempt',null],['actual_object',null],['actual_compile_receipt',null],['actual_kernel_receipt',null],['actual_imported_axiom_receipt',null],['actual_full_acceptance',null],['independent_hosted_review',null],['independent_decoder_review',null]])equals('D03/'+n,plan[n],s,'No future runtime/proof/acceptance result invented');
equals('D04',[plan.compiler_calls,plan.official_replays,plan.fresh_imported_axiom_audits,plan.original_log_requests,plan.decoder_invocations,plan.artifact_reads],[0,0,0,0,0,0],'Actual invocation counters remain zero');
literal(C,'D05',"review['decoder_source_reviewed'] is True",true,true);
literal(C,'D06',"review['decoder_status'] == plan['required_decoder_status']",true,true);
literal(C,'D07',"review['diagnostic_role_count'] == 37 and review['decoder_evaluation_calls'] == 0",true,true);
literal(C,'D08',"[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]",true,true);
literal(C,'D09',"run['run_attempt'] == 1 and run['head_sha'] == head",true,true);
literal(C,'D10',"run['head_branch'] == plan['branch'] and run['path'] == plan['workflow_path']",true,true);
literal(C,'D11',"run['event'] == 'push' and run['repository']['full_name'] == REPOSITORY",true,true);
literal(C,'D12',"len(matching) <= 1 and all(row['id'] == int(run_text) for row in matching)",true,true);
literal(C,'D13',"need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists()",true,true);
literal(W,'D14',"report['source_commit'] == os.environ['GITHUB_SHA']",true,true);
literal(W,'D15',"report['run_id'] == int(os.environ['GITHUB_RUN_ID']) and report['run_attempt'] == 1",true,true);
for(const text of ['permissions:\n  contents: read\n  actions: read','cancel-in-progress: false','persist-credentials: false','timeout-minutes: 45'])literal('workflow.yml.draft','WF/'+text.split('\n')[0],text,true,true);
literal('workflow.yml.draft','WF/branch','branches: ['+plan.branch+']',true,true);
literal('workflow.yml.draft','WF/package','PACKAGE: '+plan.package,true,true);
// The three newly corrected operations are checked only as a new delta; prior
// ten-operation restorer derivation and 1,962/410 records are not replayed.
const oldRestorer=fs.readFileSync(path.join(base,'recovered_exact_draft/packet/restore_inputs.py'),'utf8');
const delta=doc('derivations/checkout_executable_gate_correction_0001.json');let fwd=oldRestorer;
for(const [i,o] of delta.operations.entries()){record('DELTA/FORWARD/'+i,R,'New source replacement count',fwd.split(o.from).length-1,o.count);fwd=fwd.split(o.from).join(o.to);}equals('DELTA/FORWARD',fwd,input(R),'Exact new three-operation source delta');let rev=input(R);for(const [i,o] of [...delta.operations].reverse().entries()){record('DELTA/INVERSE/'+i,R,'New source inverse count',rev.split(o.to).length-1,o.count);rev=rev.split(o.to).join(o.from);}equals('DELTA/INVERSE',rev,oldRestorer,'Exact prior source retained without restorer execution');
const oldCoord=fs.readFileSync(path.join(base,'recovered_exact_draft/packet/run_first_compile.py'),'utf8'),oldPlanRaw=fs.readFileSync(path.join(base,'recovered_exact_draft/packet/plan.json'),'utf8');
equals('DELTA/COORD',input(C).replace(pin(raw('plan.json')).sha256,pin(oldPlanRaw).sha256),oldCoord,'Coordinator changed only the 64-byte plan SHA literal');
const result={schema:'p196-finite-label-new-executable-gate-comparisons-v1',status:rows.every(r=>r.pass)?'PASS_CURRENT_EXECUTABLE_GATES_AS_SOURCE_AND_DATA':'FINDINGS_RETAINED_NO_SUBJECT_EXECUTION',source_only:true,scope:'New literal count/sum/max/status/source-size/origin and resource comparisons against current exact metadata; all actual runtime/provider/object obligations remain pending.',checks_total:rows.length,checks_pass:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,records:rows,retained_prior_comparisons:{source_data:1962,consumer:410,replayed:false,previously_uncovered_literals:['55','55','6647199']},future_unobserved_boundaries:['Actual provider source/run/job/attempt and workspace','Actual restored runtime and input file bytes','Actual new compile receipt/object','Actual same-object kernel and fresh imported audit receipts','Actual complete original diagnostic custody','Independent source acceptance and Root activation'],input_identities:[...inputs].map(([p,v])=>({path:p,...v})),subject_calls:0,python_parser_calls:0,decoder_calls:0,compiler_calls:0,proof_calls:0,original_calls:0,provider_calls:0,accepted_validator_replays:0};
fs.mkdirSync(out,{recursive:true});fs.writeFileSync(path.join(out,'records.json'),JSON.stringify(result,null,2)+'\n',{flag:'wx'});fs.writeFileSync(path.join(out,'matched_source_expressions.json'),JSON.stringify(matched,null,2)+'\n',{flag:'wx'});fs.writeFileSync(path.join(out,'summary.json'),JSON.stringify({...result,records:undefined,input_identities:undefined,record_pin:pin(JSON.stringify(result,null,2)+'\n')},null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({status:result.status,checks_total:result.checks_total,checks_pass:result.checks_pass,checks_failed:result.checks_failed,failures:rows.filter(r=>!r.pass),out},null,2));
