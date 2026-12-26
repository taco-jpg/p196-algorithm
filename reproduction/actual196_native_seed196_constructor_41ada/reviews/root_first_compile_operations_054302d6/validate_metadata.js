function reviewConstructorOperations(input,sha,C){
const checks=[],failures=[],eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),need=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)failures.push(l);},size=s=>unescape(encodeURIComponent(s)).length;
const raw=input.raw,j=p=>JSON.parse(raw[p]),q=input.request,m=input.manifest,t=input.tree,p=j('plan.json'),req=j('requirements.json'),inv=j('compile_source/harness/import_inventory.json'),si=j('reference/accepted_source_inventory.json'),ci=j('reference/current_custody_inventory.json'),con=j('acceptance_contracts.json'),bind=j('dependency_binding.json'),ex=j('compile_source/harness/execution_inputs.json'),ir=j('accepted_imports.json'),sp=j('compile_source/independent_source_API_review.json'),v=j('reference/native_cnf_verification.json'),sum=j('reference/native_cnf_canonical_summary.json'),index=j('checkout_payload_index.json'),transport=j('checkout_transport_contract.json');
const ROOT='/workspace/scratch/41adaf5a294f',MODULE='P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor';
need(t.truncated!==true,'complete scoped tree');for(const r of m.files){const x=t.tree.find(z=>z.path===r.path);need(x&&x.type==='blob'&&x.mode==='100644'&&x.sha===r.git_blob&&x.size===r.bytes,'tree '+r.path);if(Object.hasOwn(raw,r.path))need(sha(raw[r.path])===r.sha256&&size(raw[r.path])===r.bytes,'raw '+r.path);}
need(m.files.length===120&&t.tree.filter(x=>x.type==='blob').length===122,'120 manifest rows /122 exact files');
need(sha(input.requestRaw)===input.requestSHA&&input.requestSHA==='4948f3c9db4bcbca84849a8d1aad811e934589319dfdb7f59ab657727fb332b8','immutable request');
need(sha(input.manifestRaw)===input.manifestSHA&&input.manifestSHA==='2b68969a94350dfef52790f5982461b9838f6f482fd49565a30ae1da36caef7b','immutable manifest');
let opCount=0,subCount=0;
for(const s of q.derivations){const d=j(s.record),a=raw['history/accepted_parent_operations/'+s.path],b=raw[s.path];let z=a;need(sha(a)===d.parent.sha256&&size(a)===d.parent.bytes,'parent '+s.path);need(sha(b)===d.current.sha256&&size(b)===d.current.bytes,'derived '+s.path);
for(const o of d.operations){const n=z.split(o.before).length-1;need(o.before.length>0&&n===o.replacements,'forward count '+s.path+' '+o.label);z=z.split(o.before).join(o.after);opCount++;subCount+=n;}
need(z===b,'entire forward '+s.path);
for(const o of d.operations.slice().reverse()){need(z.split(o.after).length-1===o.replacements,'inverse count '+s.path+' '+o.label);z=z.split(o.after).join(o.before);}
need(z===a,'entire inverse '+s.path);need(d.operation_count===s.operations&&d.replacement_count===s.replacements,'edit totals '+s.path);}
need(opCount===83&&subCount===129,'seven derivatives83 operations129 substitutions');
function block(s,n){const all=Array.from(s.matchAll(/^(?:def|class) ([A-Za-z_0-9]+)[^\n]*(?:\n|$)/gm)),k=all.findIndex(x=>x[1]===n);if(k<0)return null;let e=k+1<all.length?all[k+1].index:s.length;const z=s.slice(all[k].index,e),h=z.indexOf('\n')+1,a=z.slice(h).search(/^[^\s#].*$/m);if(a>=0)e=all[k].index+h+a;return s.slice(all[k].index,e).trimEnd()+'\n';}
const spans=j('derivations/unchanged_top_level_blocks.json');for(const r of spans.blocks){const a=block(raw['history/accepted_parent_operations/'+r.path],r.block),b=block(raw[r.path],r.block);need(a!==null&&a===b&&sha(b)===r.sha256&&size(b)===r.bytes,'unchanged block '+r.path+'::'+r.block);}need(spans.blocks.length===32,'32 unchanged blocks');
for(const[path,pin]of Object.entries(q.immutable_source_pins)){const s=path==='source_manifest.json'?input.manifestRaw:raw[path];need(typeof s==='string'&&sha(s)===pin.sha256&&size(s)===pin.bytes,'immutable execution source '+path);}

const paths={plan_sha256:'plan.json',coordinator_sha256:'run_first_compile.py',source_manifest_sha256:null,restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',compile_contract_sha256:'compile_source/first_compile_contract.json',acceptance_contracts_sha256:'acceptance_contracts.json',source_api_review_sha256:'compile_source/independent_source_API_review.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json'},hashes=Object.fromEntries(Object.entries(paths).map(([k,path])=>[k,path===null?input.manifestSHA:sha(raw[path])]));
const co=raw['run_first_compile.py'],section=co.slice(co.indexOf('    bindings = {'),co.indexOf('    for key, value in bindings.items():')),selectors=Array.from(section.matchAll(/'([a-z_0-9]+)'\s*:/g)).map(x=>x[1]);
need(selectors.length===19&&new Set(selectors).size===19&&eq(selectors,q.actual_named_dispatch_contract.hash_selectors),'19 actual named hash selectors');
for(const k of selectors){need(q.required_review_fields[k]===hashes[k],'review hash '+k);need(q.actual_named_dispatch_contract.exact_dispatch_shape[k]===hashes[k],'dispatch hash '+k);if(k in p)need(p[k]===hashes[k],'plan hash '+k);}
const direct=Array.from(new Set(Array.from(co.matchAll(/dispatch\['([a-z_0-9]+)'\]/g)).map(x=>x[1])));
need(eq(direct.slice().sort(),q.actual_named_dispatch_contract.direct_selectors.slice().sort()),'four direct dispatch fields');
need(co.includes("PLAN_SHA = '"+hashes.plan_sha256+"'"),'literal plan pin');
need(co.split("plan['source_sha256'], 14359").length-1===2,'both14359-byte postcompile guards');
need(co.includes("PROTECTED_COUNT = int('67')")&&raw['restore_inputs.py'].includes("int('67') and len(contents) == int('67')"),'consistent67 runtime counts');
need(raw['compile_source/harness/compile_new_module.py'].includes(hashes.execution_inputs_sha256)&&raw['compile_source/harness/compile_new_module.py'].includes(hashes.accepted_import_receipt_sha256),'harness current input and receipt pins');
for(const[k,e]of Object.entries(con.source_api.required_fields))need(eq(sp[k],e)&&typeof sp[k]===typeof e,'genuine source/API '+k);
need((sp.reviewed_commit??sp.source_commit)===p.compile_preparation_commit&&p.compile_preparation_commit==='6110c400102a3ec9bbf618b5363e4f955f500434','exact source/API subject');
need(hashes.source_api_review_sha256==='84eb74900eeb774d42c770df360e223f3d17b389ef9ab5be8e8c8681a15ebacc','Root-adopted genuine source peer');
need([p,req,ex,bind].every(o=>o.source_api_review_pending===false),'source peer bound across consumers');
need(eq(con.source_api.actual_review,bind.source_api_review)&&bind.source_api_review.sha256===hashes.source_api_review_sha256,'same genuine source evidence descriptor');
need(sha(raw['compile_source/Seed196Constructor.lean.txt'])===p.source_sha256&&size(raw['compile_source/Seed196Constructor.lean.txt'])===14359,'unchanged mathematical source');
const ac=con.accepted_native_cnf;
need(v.status==='passed'&&sum.status==='passed'&&v.mode==='changed'&&sum.mode==='changed'&&v.source_commit===ac.source_commit&&sum.source_commit===ac.source_commit,'accepted NativeCNF source/status');
need(eq(v.errors,[])&&eq(v.requested_build_modules,ac.requested_build_modules)&&eq(v.allowed_axioms.slice().sort(),['Classical.choice','Quot.sound','propext']),'accepted NativeCNF modules/errors/axioms');
for(const n of ['rules','build','kernel_replay','axioms'])need(v.phases[n].status==='passed'&&sum.phases[n].status==='passed','accepted phase '+n);
const kernel=v.phases.kernel_replay;
need(eq(kernel,sum.phases.kernel_replay)&&eq(kernel.accepted_module_keys,ac.accepted_module_keys)&&kernel.module_count===2&&kernel.requested_replay_count===2&&kernel.incomplete_count===0&&kernel.accepted_unchanged_count===0&&eq(kernel.errors,[]),'actual accepted kernel record');
need(v.phases.build.returncode===0&&v.phases.build.selected_module_count===2&&v.phases.axioms.endpoint_entries_checked===26&&eq(v.phases.axioms.errors,[]),'accepted build and26 endpoint audits');

const orig=Object.fromEntries(si.modules.map(r=>[r.module,r])),cur=Object.fromEntries(inv.modules.map(r=>[r.module,r])),cust=Object.fromEntries(ci.modules.map(r=>[r.module,r])),aliases=Object.fromEntries(inv.source_path_aliases.map(r=>[r.module,r])),files={},modulePins={};
need(si.modules.length===30&&inv.modules.length===30&&Object.keys(cur).length===30,'30 actual accepted import pairs');
need(eq(inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules'])&&eq(inv.direct_p196_imports,si.direct_p196_imports),'direct ClauseRules dependency');
need(Object.keys(aliases).length===2&&eq(inv.source_path_aliases,bind.source_path_aliases),'exactly2 explicit aliases');
for(const[name,r]of Object.entries(cur)){const old=orig[name],projected=JSON.parse(JSON.stringify(old));need(eq(old,cust[name]),'original accepted custody '+name);
if(aliases[name]){const a=aliases[name];need(a.source_from===old.source&&a.object_from===old.object&&a.source_sha256===old.source_sha256&&a.object_sha256===old.object_sha256,'alias byte identity '+name);projected.original_accepted_source_path=old.source;projected.original_accepted_object_path=old.object;projected.source=a.source_to;projected.object=a.object_to;}
need(eq(r,projected),'exact projected inventory '+name);need(v.source_modules_sha256[name]===r.source_sha256,'accepted verification source '+name);
if(ac.accepted_module_keys[name])need(r.accepted_module_key===ac.accepted_module_keys[name],'accepted NativeCNF module key '+name);
for(const role of ['source','object']){const path=ROOT+'/'+r[role];need(!r[role].startsWith('/')&&!r[role].includes('..')&&!r[role].includes('\\')&&!files[path],'unique canonical pair path '+name+' '+role);files[path]={path,sha256:r[role+'_sha256'],bytes:r[role+'_bytes']};}
modulePins[name]={source:r.source_sha256,object:r.object_sha256};}
const reached=new Set(),todo=inv.direct_p196_imports.slice();while(todo.length){const n=todo.pop();if(reached.has(n))continue;need(!!cur[n],'closed import edge '+n);if(!cur[n])continue;reached.add(n);todo.push(...cur[n].direct_p196_imports);}
need(reached.size===30&&!reached.has(MODULE)&&eq(Array.from(reached).sort(),Object.keys(cur).sort())&&eq(modulePins,bind.accepted_module_pins),'exact transitive accepted closure and pins');
need(ir.protected_files.length===60&&eq(Object.fromEntries(ir.protected_files.map(r=>[r.path,r])),files),'60 exact imported source/object protections');
const expected={...files};
for(const[path,pin,bytes]of [['anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean',p.runtime.compiler_sha256,8880],['anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker',p.runtime.checker_sha256,154840392]])expected[ROOT+'/'+path]={path:ROOT+'/'+path,sha256:pin,bytes};
for(const[dest,src]of [['accepted_imports.json','accepted_imports.json'],['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],['source_api_review.json','compile_source/independent_source_API_review.json']]){const path=ROOT+'/native_seed196_constructor/first_compile/'+dest;expected[path]={path,sha256:sha(raw[src]),bytes:size(raw[src])};}
need(Object.keys(expected).length===67&&req.destinations.length===67&&Object.keys(req.contents).length===67&&eq(Object.fromEntries(req.destinations.map(r=>[r.path,{path:r.path,sha256:r.sha256,bytes:r.bytes}])),expected),'67 exact required files:60 pairs2 tools5 evidence');
need(ex.protected_files.length===67&&eq(Object.fromEntries(ex.protected_files.map(r=>[r.path,r])),expected),'same67 protected input files');
need(req.required_paths===67&&req.distinct_payloads===67&&p.protected_paths===67&&p.distinct_payloads===67&&p.prospective_compile_protection_entries===68,'consistent67/68 protection scope');
for(const r of req.destinations){const c=req.contents[r.content_key];need(c&&r.content_key===r.sha256&&c.sha256===r.sha256&&c.bytes===r.bytes&&['git_blob','artifact_member','runtime_manifest_field'].includes(c.kind),'exact content locator '+r.path);}
need(eq(req.artifacts.map(r=>r.artifact_id),[17786433755,17789011542])&&eq(bind.artifact_ids,[17786433755,17789011542])&&p.artifact_count===2,'only2 pinned runtime/common-import artifacts');
need(eq(req.runtime,p.runtime),'exact runtime descriptor');
const gitRows=Object.values(req.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes}));
need(gitRows.length===37&&index.entries.length===37&&eq(Object.fromEntries(index.entries.map(r=>[r.sha256,r])),Object.fromEntries(gitRows.map(r=>[r.sha256,r]))),'37 immutable checkout inputs cover all Git content');
need(index.git_tree===p.checkout_payload_tree&&index.git_tree===transport.checkout.git_tree&&transport.checkout.unique_payloads===37,'checkout tree/count binding');
for(const r of index.entries){const z=t.tree.find(x=>x.path==='checkout_payloads/'+r.sha256);need(z&&z.sha===r.git_blob&&z.size===r.bytes,'checkout payload '+r.sha256);}
for(const r of p.compile_source_files)need(sha(raw['compile_source/'+r.path])===r.sha256&&size(raw['compile_source/'+r.path])===r.bytes,'all installed source bytes '+r.path);

need(p.first_timeout_seconds===60&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144&&p.hosted_target_compile_limit===1,'strict one-target60s8GiBj1stack262144');
need(p.official_replays===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.full_kernel_acceptance===false&&p.whole_native_cnf_equivalence_claimed===false&&p.invariant_existence_asserted===false,'no repeated accepted proof or unsupported conclusion');
need(p.compiler_command[4]==='--group'&&p.compiler_command.includes(MODULE)&&p.compiler_command.includes('60')&&p.compiler_command.includes('262144'),'bounded target command');
const wf=raw['workflow.yml.draft'];need(wf.includes('contents: read')&&wf.includes('actions: read')&&!wf.includes('contents: write'),'read-only workflow permissions');
need(wf.includes('branches: ['+p.branch+']')&&wf.includes('cancel-in-progress: false')&&wf.includes('persist-credentials: false'),'exact branch and credential boundary');
const review={...q.required_review_fields,reviewed_commit:input.subject};for(const[k,h]of Object.entries(hashes))need(review[k]===h,'all final consumer hashes '+k);
need(Object.keys(review).length===43,'43 total required review fields');
need(review.module===MODULE&&review.module_count===1&&review.endpoint_count===4&&review.accepted_dependencies===30&&review.target_closure===31&&review.protected_paths===67&&review.distinct_payloads===67&&eq(review.endpoints,p.endpoints),'all exact consumer counts and endpoints');
need(review.status==='PASS_NATIVE_SEED196_CONSTRUCTOR_HOSTED_FIRST_COMPILE_PACKET'&&review.compile_status==='PASS_NATIVE_SEED196_CONSTRUCTOR_FIRST_COMPILE_SOURCE','exact consumer statuses');
return{schema:'p196-root-constructor-independent-operations-validation-v1',status:failures.length?'FAIL':'PASS',checks:checks.length,failures,check_records:checks,source_derivatives:7,edit_operations:opCount,replacements:subCount,unchanged_blocks:32,dispatch_hash_fields:selectors,review_fields:review,subject_calls:0,compiler_calls:0,decoder_calls:0,original_intake_calls:0};}
