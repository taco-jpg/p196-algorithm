from pathlib import Path
import ast, copy, hashlib, json, re
ROOT=Path('/workspace/scratch/ab208c869d0b')
OUT=ROOT/'research_cache/ordinary_nine_prefix_r1_controller'
BASE=ROOT/'research_cache/ordinary_nine_prefix_controller'
REPAIR=ROOT/'research_cache/ordinary_nine_prefix_r1'
CUSTODY=ROOT/'research_cache/original_ordinary_prefix_aba9'
ORIGINAL='aba9e7050b8575ca57faeabc8ab8b62b62656fd5'
FAILURE='cae81a89432afa5db43a6176687c1cd4f1bbfaac'
ARCHIVE='be84bb37be711529eff02290e01bc14a3c4c7bb4'
INTAKE='research/checkpoints/serotine91-original-intakes-20261224'
OWNER='7d74474194126fb75705691ac7f5c564053da229'
OD='research/checkpoints/serotine91-ordinary-nine-prefix-r1-20261224'
REMOVED='open DecimalPrefixObstruction\n'
checks=[]
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,ok):
 checks.append({'check':n,'status':'PASS' if ok else 'FAIL'})
 if not ok:raise AssertionError(n)
def exact(n,b,size,sha):check(n,pin(b)['bytes']==size and pin(b)['sha256']==sha)
def functions(b):
 lines=b.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def tree_for(files):
 root={};trees=[]
 for path,body in files.items():
  parts=path.split('/');node=root
  for name in parts[:-1]:node=node.setdefault(name,{})
  node[parts[-1]]=pin(body)['git_blob']
 def walk(node,path=''):
  entries=[]
  for name,value in node.items():
   ist=isinstance(value,dict);sha=walk(value,path+name+'/') if ist else value
   entries.append({'path':name,'mode':'040000' if ist else '100644','type':'tree' if ist else 'blob','sha':sha})
  entries.sort(key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode())
  body=b''.join((('40000' if r['type']=='tree' else '100644')+' '+r['path']).encode()+b'\0'+bytes.fromhex(r['sha']) for r in entries)
  sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest();trees.append({'path':path.rstrip('/'),'sha':sha,'entries':entries});return sha
 return {'root':walk(root),'trees':trees,'file_pins':{p:pin(b) for p,b in files.items()},'file_count':len(files)}
br=(BASE/'ORDINARY_NINE_PREFIX_CONTROLLER_PACKET.json').read_text();b=json.loads(br);old=b['files'];files=dict(old);oi=json.loads(old['input.json']);spec=copy.deepcopy(oi);m=spec['modules'][0];sp=m['source']['path'];ap=m['audit_path']
exact('original packet exact',br,2229381,'77f3bc2df5bd49ca6cff50735e03f3508532e370872a32ddd7ecd96fc7191949')
rp=(REPAIR/'SOURCE_PACKET.json').read_text();p=json.loads(rp);rf={r['path']:r['content'] for r in p['files']}
exact('R1 source packet exact',rp,23955,'02880be7b3d17e8ffc934bcbbca8c970c867e236b46789c41b7a467a60928ab8')
for r in p['files']:check('source packet body '+r['path'],all(pin(r['content'])[k]==r[k] for k in pin(r['content'])))
source=rf['Q1127161716OrdinaryNinePrefix.lean.txt'];audit=rf['ImportedAudit.lean.txt'];mr=rf['ENDPOINTS.json'];meta=json.loads(mr)
rr=(REPAIR/'support_source_review.json').read_text();review=json.loads(rr)
exact('independent PASS46+8 exact',rr,10462,'51d895f2dd564b93e77e0b28761560e52540f064a81fd41e087a931c3772dba1')
check('source review counts',review['check_count']==46 and review['finding_count']==8)
check('source single open removal',old[sp].count(REMOVED)==1 and source==old[sp].replace(REMOVED,'',1))
check('audit single open removal',old[ap].count(REMOVED)==1 and audit==old[ap].replace(REMOVED,'',1))
exact('new source exact',source,3782,'701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b')
exact('new audit exact',audit,1901,'adcb478c1bb1d79ed78d1899f693dc0d30590b4d233da92f699e91ac09ba28c8')
for k in ['module','imports','endpoints','audit_layout','type_examples']:check('unchanged full1 metadata '+k,meta[k]==m[k])
check('header single open removal',meta['audit_header']==m['audit_header'].replace(REMOVED,'',1))
check('metadata source and audit pins exact',meta['source']==pin(source) and meta['audit']==pin(audit))
prints=''.join('#print axioms '+n+'\n' for n in meta['endpoints'])
check('native full1 audit renderer',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+prints==audit)
check('canonical full1 audit renderer',meta['audit_header']+'\n\n'.join(t.rstrip('\n') for t in meta['type_examples'])+'\n\n'+prints==audit)
fr=(CUSTODY/'RAW_BUNDLE.json').read_text();lr=(CUSTODY/'original_intake_ledger.json').read_text();failure=json.loads(fr);ledger=json.loads(lr)
exact('full11 custody exact',fr,68773,'4309f6e88e005fb01b1f127d9f6e18c3e7f1fab6f19928365f11cc5ae7284fa6')
exact('failure ledger exact',lr,32890,'10012d2e21e409ce5286264b344da7e52b2f0e09120202bb831f6638587752f4')
check('genuine candidate carrier run',failure['candidate']==ORIGINAL and failure['carrier']==FAILURE and str(failure['run'])=='51865157908')
check('eleven unique original files',len(failure['files'])==len({r['path'] for r in failure['files']})==11)
for r in failure['files']:
 q=pin(r['content']);check('original exact body '+r['path'],q['bytes']==r['bytes'] and q['sha256']==r['sha256'] and q['git_blob']==r['gitblob']);files['history/original-cae81/raw/'+r['path']]=r['content']
raw={r['path']:r['content'] for r in failure['files']}
check('actual original source equals baseline',raw['actual-files/P196/Direct196Nongrowth/Q1127161716OrdinaryNinePrefix.lean']==old[sp])
check('actual original full1 audit equals baseline',raw['modules/00-Q1127161716OrdinaryNinePrefix/ImportedAudit.lean']==old[ap])
log=raw['modules/00-Q1127161716OrdinaryNinePrefix/evidence/compile.log']
exact('genuine compile log',log,302,'0ed40d8544a18215baaca27f7f4683178abfd2cdac1c1212d7cb61f430ca549e')
check('exact diagnosed namespace',"lean:6:5: error: unknown namespace 'DecimalPrefixObstruction'" in log)
check('original two-dependency map exact',ledger['unchanged_original_dependencies']==oi['expected_complete_dependencies'])
check('exact old2',set(oi['expected_complete_dependencies'])=={'P196.Foundations.LychrelDigitSums','P196.Direct196Nongrowth.Q1127161716NineTailStep'})
check('scope1 full1 new3 old2 native0 closure3',[b['scope'][k] for k in ['new_module_count','new_endpoint_count','new_native_processes','old_module_count','old_native_processes','project_import_closure_count']]==[1,1,3,2,0,3])
ra={'commit':OWNER,'path':OD+'/independent_review.json',**pin(rr)}
sr=copy.deepcopy(oi['source_review']);sr.update({'status':'PASS_INDEPENDENT_R1_SOURCE_DELTA_API_FULL1_NO_NATIVE','source_commit':OWNER,'source_sha256':pin(source)['sha256'],'audit_sha256':pin(audit)['sha256'],'native_status':'R1_CANONICAL_GATE_UNEXECUTED_ORIGINAL_FAILURE_PRESERVED','review_artifact':ra,'expected_primary_review':{k:pin(rr)[k] for k in ['bytes','sha256']},'local_review_path':'reviews/ordinary_prefix_r1_source_review.json','source_review_check_count':46,'source_review_finding_count':8,'original_source_review':copy.deepcopy(oi['source_review'])})
repair={'schema':'p196-r91-ordinary-nine-prefix-r1-namespace-repair-v1','baseline_candidate':ORIGINAL,'required_primary_parent':FAILURE,'original_run':'51865157908','baseline_packet':pin(br),'baseline_payload_subtree':b['tree']['root'],'original_failure_ledger':{'commit':ARCHIVE,'path':INTAKE+'/ordinary-nine-prefix-aba9e705.json',**pin(lr)},'original_full11':{'commit':ARCHIVE,'path':INTAKE+'/ordinary-nine-prefix-aba9e705-full11/RAW_BUNDLE.json',**pin(fr)},'original_status':'FAILED_ACCEPTED0_NATIVE1_NO_TARGET_OBJECT_REPLAY_OR_AUDIT','source_owner':OWNER,'source':pin(source),'audit':pin(audit),'review':ra,'exact_removed_line':REMOVED,'source_bytes_removed':30,'audit_header_bytes_removed':30,'public_types_proofs_examples_imports_unchanged':True,'source_guard_runtime_caps_native_helper_unchanged':True,'old_native_stages':0,'new_native_stages':3}
m['source'].update({'original_commit':OWNER,'original_path':OD+'/Q1127161716OrdinaryNinePrefix.lean.txt','bytes':pin(source)['bytes'],'sha256':pin(source)['sha256']})
m['audit'].update({'original_commit':OWNER,'original_path':OD+'/ImportedAudit.lean.txt','bytes':pin(audit)['bytes'],'sha256':pin(audit)['sha256']});m['audit_header']=meta['audit_header'];m['source_review']=copy.deepcopy(sr);spec['source_review']=copy.deepcopy(sr);spec['r1_repair']=repair
subs=[{'before':oi['modules'][0]['source']['original_commit'],'after':OWNER,'count':1},{'before':oi['modules'][0]['source']['sha256'],'after':pin(source)['sha256'],'count':1}]
prepare=old['prepare_packet.py']
for r in subs:check('unique prepare guard '+r['before'],prepare.count(r['before'])==1);prepare=prepare.replace(r['before'],r['after'])
rev=prepare
for r in reversed(subs):check('unique reverse guard '+r['after'],rev.count(r['after'])==1);rev=rev.replace(r['after'],r['before'])
check('whole two-guard exact reversal',rev==old['prepare_packet.py'])
files.update({'prepare_packet.py':prepare,sp:source,ap:audit,'owner-endpoints.json':mr,'input.json':dump(spec),'source-review.json':dump(sr),'reviews/ordinary_prefix_r1_source_review.json':rr,'reviews/review_ordinary_prefix_r1.py':(REPAIR/'review_support.py').read_text(),'repairs/ordinary-prefix-r1/SOURCE_PACKET.json':rp,'repairs/ordinary-prefix-r1/repair_model.json':dump(repair),'history/original-cae81/RAW_BUNDLE.json':fr,'history/original-cae81/original_failure_ledger.json':lr,'history/original-cae81/ARCHIVE_RECEIPT.json':(CUSTODY/'ARCHIVE_RECEIPT.json').read_text()})
for path,body in rf.items():files['repairs/ordinary-prefix-r1/'+path]=body
original_review=(ROOT/'research_cache/verification_route/ordinary_nine_prefix_controller/verification_final_controller_review.json').read_text()
exact('original final PASS2548 exact',original_review,385624,'344088da68d2dc7c7fae7a9dea236b591ec458ae3d81cd76aa4bb611a04fa9e7')
files['history/original-aba9/independent_final_controller_review.json']=original_review
files['history/original-aba9/workflow.yml']=b['workflow']
files['history/original-aba9/BASELINE_IDENTITY_MAP.json']=dump({'candidate':ORIGINAL,'packet':pin(br),'payload_subtree':b['tree']['root'],'file_pins':b['tree']['file_pins'],'workflow':b['workflow_pin'],'actual_failed_original':FAILURE,'all_baseline_raw_files_preserved':True})
files['owner-provenance.json']=dump({'source_owner':OWNER,'source_directory':OD,'source_packet':pin(rp),'source':pin(source),'audit':pin(audit),'source_review':ra,'target_status':'R1_SOURCE_REVIEWED_NO_CANONICAL_NATIVE_ACCEPTANCE','baseline_candidate':ORIGINAL,'actual_failed_original':FAILURE,'failure_archive':ARCHIVE,'original_owner_source_directory_retained_as_historical_bytes':True,'native_executions':0,'old_native_executions':0,'ref_mutations':0})
ws=json.loads(old['workflow_scope.json']);ws.update({'status':'R1_SOURCE_REVIEWED_AWAITING_INDEPENDENT_CONTROLLER_REVIEW','source_owner':OWNER,'required_primary_parent':FAILURE,'original_failed_candidate':ORIGINAL});files['workflow_scope.json']=dump(ws)
files['README.md']='# OrdinaryNinePrefix R1 isolated retry\n\nThe genuine original failed at line 6:5 with an unknown DecimalPrefixObstruction namespace. All eleven original files and the independent failure ledger remain preserved, with zero original acceptance and no target object, replay or audit.\n\nR1 removes exactly the unused 30-byte open line from source and audit header. Public types, proof bodies, examples, imports and options remain unchanged. The only preparer code edits are the immutable source owner and source hash guards. Driver, publisher, adapters, runtime, lexical guard, native helper and caps remain byte-identical.\n\nScope: one new module, one full endpoint and three new stages; the same accepted Foundation and NineTailStep dependencies are copied with zero old native stages, closure three. Root alone activates after independent controller and immutable binding review, with the genuine failed carrier as primary parent.\n\nOriginal owner material remains unchanged history. The repaired source, audit and independent PASS46 plus 8 review are separately pinned under repairs/r1 and reviews. Canonical native acceptance is not asserted.\n'
files['README.md']=files['README.md'].replace('under repairs/r1 and reviews','under repairs/ordinary-prefix-r1 and reviews')
retained=[k for k in oi if k not in ['modules','source_review']]
for k in retained:check('unchanged input '+k,spec[k]==oi[k])
check('source review three copies match',spec['source_review']==m['source_review']==json.loads(files['source-review.json']))
check('no pending receipt in executable input','PENDING' not in files['input.json'])
fc={}
for name in ['prepare_packet.py',b['driver'],'publish_evidence.py']:
 before,after=functions(old[name]),functions(files[name]);check('same function names '+name,list(before)==list(after));changed=[k for k in before if before[k]!=after[k]]
 check('only expected function change '+name,changed==(['prepare'] if name=='prepare_packet.py' else []));fc[name]={'unchanged':{k:pin(v) for k,v in before.items() if v==after[k]},'changed':{k:{'before':pin(before[k]),'after':pin(after[k])} for k in changed}}
for name in [b['driver'],'publish_evidence.py','workflow.template.yml','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','accepted-foundation-identity.json','dependency_union.json','adapters/restore_nine_tail_acceptance.py.txt','adapters/descriptor.py.txt','adapters/ORIGIN.json']:check('unchanged control or dependency '+name,files[name]==old[name])
for name in ['prepare_packet.py',b['driver'],'publish_evidence.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:ast.parse(files[name]);check('Python AST parse only '+name,True)
stage=functions(files['successor_gate.py'])['run_stage']
exact('run_stage unchanged',stage,2118,'a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
exact('whole native helper unchanged',files['successor_gate.py'],29007,'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
guard={};exec(compile(files['lean_source.py'],'unchanged_lexical_guard.py','exec'),guard)
for name,body in [('source',source),('full1 audit',audit)]:clean=guard['strip'](body);check('protected lexical guard '+name,not list(guard['banned_matches'](clean)) and not list(guard['meta_matches'](clean)))
check('minimal import unchanged',guard['imports'](source)==meta['imports'])
delta={'schema':'p196-r91-ordinary-nine-prefix-r1-controller-delta-v1','baseline_candidate':ORIGINAL,'baseline_packet':pin(br),'baseline_payload_subtree':b['tree']['root'],'required_primary_parent':FAILURE,'source_owner':OWNER,'recipes':{'prepare_packet.py':{'before':pin(old['prepare_packet.py']),'after':pin(prepare),'substitutions':subs,'exact_reverse':True}},'function_comparison':fc,'unchanged_input_sections':retained,'changed_input_sections':['modules','source_review'],'added_input_sections':['r1_repair'],'source_and_audit_delta':{'removed_line':REMOVED,'source_removals':1,'audit_header_removals':1},'native_run_stage':pin(stage),'driver_native_call_block':b['driver_native_call_block'],'runtime_caps_native_controls_unchanged':True,'full11_original_failure_preserved':True,'generated_controller_executions':0,'native_executions':0,'ref_mutations':0}
files['controller_delta.json']=dump(delta)
changed_expected=['prepare_packet.py',sp,ap,'owner-endpoints.json','input.json','source-review.json','owner-provenance.json','workflow_scope.json','README.md','controller_delta.json','static_checks.json','payload_manifest.json']
for path,body in old.items():
 if path in changed_expected:files['history/original-aba9/'+path]=body;check('historical original body '+path,files['history/original-aba9/'+path]==body)
 else:check('unchanged original body '+path,files[path]==body)
if (OUT/'OWNER_READBACKS.json').exists():
 rd=(OUT/'OWNER_READBACKS.json').read_text();reads=json.loads(rd);check('owner readback commit',reads['commit']==OWNER)
 for name,body in reads['files'].items():check('owner raw '+name,body==(rr if name=='independent_review.json' else rf[name]))
 files['source-owner-readbacks.json']=rd
files['validation/build_controller.py']=Path(__file__).read_text()
files['static_checks.json']=dump({'schema':'p196-r91-ordinary-prefix-r1-author-static-checks-v1','status':'PASS_STATIC_NO_NATIVE','checks':checks,'check_count':len(checks),'python_ast_parser_executed':True,'lexical_guard_executed':True,'generated_controller_executions':0,'native_executions':0,'ref_mutations':0})
files['payload_manifest.json']=dump({'schema':json.loads(old['payload_manifest.json'])['schema'],'files':{p:{k:pin(files[p])[k] for k in ['bytes','sha256']} for p in sorted(files) if p!='payload_manifest.json'}})
workflow=files['workflow.template.yml'].replace('__PAYLOAD_MANIFEST_SHA256__',pin(files['payload_manifest.json'])['sha256']);tree=tree_for(files)
packet={'schema':'serotine91-ordinary-nine-prefix-r1-controller-packet-v1','status':'FROZEN_REPAIRED_SOURCE_GENUINE_FAILURE_BOUND_REQUIRES_INDEPENDENT_REVIEW','candidate':None,'baseline_candidate':ORIGINAL,'baseline_failure_carrier':FAILURE,'required_primary_parent':FAILURE,'additional_parents':[OWNER],'directory':b['directory'],'driver':b['driver'],'branch':b['branch'],'source_owner':OWNER,'source_directory':OD,'files':files,'workflow_path':b['workflow_path'],'workflow':workflow,'workflow_installed_by_author':False,'input_pin':pin(files['input.json']),'manifest_pin':pin(files['payload_manifest.json']),'workflow_pin':pin(workflow),'scope':b['scope'],'baseline_packet':pin(br),'baseline_payload_subtree':b['tree']['root'],'source_packet':pin(rp),'source_review':ra,'original_failure_ledger':pin(lr),'original_full11':pin(fr),'actual_execution_helper':b['actual_execution_helper'],'driver_native_call_block':b['driver_native_call_block'],'changed_paths':sorted(p for p in old if old[p]!=files[p]),'added_paths':sorted(set(files)-set(old)),'function_comparison':fc,'retained_input_sections':retained,'construction':delta,'tree':tree,'static_check_count':len(checks),'independent_controller_review':None,'native_executions':0,'old_native_executions':0,'ref_mutations':0,'activation_owner':'root'}
out=dump(packet);(OUT/'ORDINARY_NINE_PREFIX_R1_CONTROLLER_PACKET.json').write_text(out)
freeze={'packet':pin(out),'tree':tree['root'],'file_count':len(files),'tree_count':len(tree['trees']),'check_count':len(checks),'input':packet['input_pin'],'manifest':packet['manifest_pin'],'workflow':packet['workflow_pin'],'required_primary_parent':FAILURE,'additional_parents':[OWNER]}
(OUT/'FREEZE.json').write_text(dump(freeze));print(dump(freeze))
