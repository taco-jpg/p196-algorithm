from pathlib import Path
import ast,copy,hashlib,json,re
R=Path('/workspace/scratch/ab208c869d0b');OUT=R/'research_cache/after_four_center_core_controller'
OWNER='1c81bec7bd6b5b2c859d3249c8812242dd6d1e7f'
OD='research/checkpoints/serotine91-after-four-center-core-20261224'
DIR='research/checkpoints/serotine91-after-four-center-core-verification-20261224'
BRANCH='research/serotine91-after-four-center-core-verify-20261224'
WF='.github/workflows/serotine91-after-four-center-core.yml'
DRIVER='after_four_center_core_gate.py';MODULE='P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore'
OLD_MODULE='P196.Direct196Nongrowth.QNineCarryLocalControl'
BC='bb88cb90a9f7405fa2fa99cf65efe3a38d9ecf7a';GC='0dac45699453510d3bed502a8ce350ac410f83da'
F='P196.Foundations.LychrelDigitSums'
SCOPE='One Foundation-only endpoint: the SAME supplied e/u rows, actual growth and next-column agreement, exact outgoing/E profiles, low E carry and j<A/2 force j+1<A/2. Copy only the accepted Foundation source/object/trace with zero old native work; compile, replay and audit only the new CenterCore full1 target.'
checks=[]
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,ok):
 checks.append({'check':n,'status':'PASS' if ok else 'FAIL'})
 if not ok:raise AssertionError(n)
def exact(n,x,size,sha):check(n,pin(x)['bytes']==size and pin(x)['sha256']==sha)
def functions(s):
 lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def tree_for(files):
 root={};trees=[]
 for path,body in files.items():
  parts=path.split('/');node=root
  for name in parts[:-1]:node=node.setdefault(name,{})
  node[parts[-1]]=pin(body)['git_blob']
 def walk(node,path=''):
  entries=[]
  for n,v in node.items():
   ist=isinstance(v,dict);sha=walk(v,path+n+'/') if ist else v
   entries.append({'path':n,'mode':'040000' if ist else '100644','type':'tree' if ist else 'blob','sha':sha})
  entries.sort(key=lambda x:(x['path']+('/' if x['type']=='tree' else '')).encode())
  body=b''.join((('40000' if x['type']=='tree' else '100644')+' '+x['path']).encode()+b'\0'+bytes.fromhex(x['sha']) for x in entries)
  sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest();trees.append({'path':path.rstrip('/'),'sha':sha,'entries':entries});return sha
 return {'root':walk(root),'trees':trees,'file_pins':{p:pin(b) for p,b in files.items()},'file_count':len(files)}
br=(R/'research_cache/q_nine_r1_controller/QNINE_R1_CONTROLLER_PACKET.json').read_text();base=json.loads(br);old=base['files'];oi=json.loads(old['input.json']);old_driver=base['driver']
exact('accepted QNine R1 controller packet exact',br,1333348,'6159025c1b1c51b92e18808b47d43969c11bbeb6c98325a7ee6676fe8093848e')
lr=(R/'research_cache/original_qnine_r1_bb88/original_intake_ledger.json').read_text();ledger=json.loads(lr);acc=ledger['accepted_import']
exact('genuine QNine R1 full16 ledger exact',lr,43199,'d13c6d1ee8430232a7c37564a428491ec100973a9d1bd8fb6afdc8546d823a74')
check('actual baseline candidate carrier run',acc['source_commit']==BC and acc['carrier_commit']==GC and str(acc['workflow_run'])=='51862315523')
check('accepted baseline full3 original1',len(acc['expected_endpoints'])==3 and acc['expected_original_dependency_count']==1 and set(acc['original_dependencies'])=={F})
union=json.loads(old['dependency_union.json']);check('same original Foundation identity',union['expected_prepared_dependencies']==acc['original_dependencies'])
check('prepared Foundation four identities',all(oi['dependencies'][F][k]==v for k,v in acc['original_dependencies'][F].items()))
pr=(R/'research_cache/after_four_center_core/SOURCE_PACKET.json').read_text();p=json.loads(pr);sf={row['path']:row['content'] for row in p['files']}
exact('exact CenterCore source packet',pr,29297,'f95d5ae12f6ac5d88daf0c3493da5d377f1e3ee74305558a768a08556137424b')
for row in p['files']:check('source packet raw '+row['path'],all(pin(row['content'])[k]==row[k] for k in pin(row['content'])))
source=sf['ElevenSixFourteenAfterFourCenterCore.lean.txt'];audit=sf['ImportedAudit.lean.txt'];meta=json.loads(sf['ENDPOINTS.json'])
rr=(R/'research_cache/after_four_center_core/support_source_review.json').read_text();review=json.loads(rr)
exact('independent source review PASS53+10',rr,11900,'ab9a4064ba568edb240aa61c58b1a656e9dbb304801fb62980987e93e42e8e3b')
check('source review count and no correction',review['check_count']==53 and review['finding_count']==10 and review['validation']['source_corrections']==0)
reads_raw=(OUT/'OWNER_READBACKS.json').read_text();reads=json.loads(reads_raw)
check('concrete source owner raw readback',reads['source_owner']==OWNER and reads['source_directory']==OD)
for name,body in reads['files'].items():check('exact immutable owner raw '+name,body==sf[name])
check('independent review existing blob readback',reads['independent_review_raw']==rr and reads['independent_review_blob']==pin(rr)['git_blob'])
files=dict(old)
common=[('Serotine91QNineCarryLocalControl','Serotine91AfterFourCenterCore'),('qnine-carry-local-control','after-four-center-core'),('QNineCarryLocalControl','ElevenSixFourteenAfterFourCenterCore'),('qnine_carry_local_control','after_four_center_core'),(oi['scope']['groups'],SCOPE),('ONE_MODULE_THREE_ENDPOINTS_PASS','ONE_MODULE_ONE_ENDPOINT_PASS')]
extras={
 'prepare_packet.py':[(oi['modules'][0]['source']['original_commit'],OWNER),(oi['modules'][0]['source']['sha256'],pin(source)['sha256']),('len(endpoints) == len(set(endpoints)) == 3, "Three endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "One endpoint required"'),('[len(r["endpoints"]) for r in spec["modules"]] == [3]','[len(r["endpoints"]) for r in spec["modules"]] == [1]'),('EXACT_QNINE_CARRY_LOCAL_CONTROL_PACKET_PREPARED_NO_NATIVE_EXECUTION','EXACT_AFTER_FOUR_CENTER_CORE_PACKET_PREPARED_NO_NATIVE_EXECUTION')],
 old_driver:[('COUNTS = [3]','COUNTS = [1]'),('len(endpoints) == len(set(endpoints)) == 3, "Exactly three endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "Exactly one endpoint required"')],
 'publish_evidence.py':[('len(result["endpoints"]) == [3][index]','len(result["endpoints"]) == [1][index]'),('sum(len(row["endpoints"]) for row in accepted) == 3','sum(len(row["endpoints"]) for row in accepted) == 1')],
 'workflow.template.yml':[('name: Serotine91 Q-nine carry local control','name: Serotine91 AfterFourCenterCore'),('three explicit type audits','one explicit type audit')]
}
recipes={}
for name in ['prepare_packet.py',old_driver,'publish_evidence.py','workflow.template.yml']:
 text=old[name];steps=[]
 for before,after in common+extras[name]:
  count=text.count(before)
  if (before,after) in extras[name]:check('required target substitution '+name+':'+before[:42],count>0)
  if count:text=text.replace(before,after);steps.append({'before':before,'after':after,'count':count})
 target=DRIVER if name==old_driver else name;reverse=text
 for step in reversed(steps):check('reverse occurrence '+name+':'+step['before'][:42],reverse.count(step['after'])==step['count']);reverse=reverse.replace(step['after'],step['before'])
 check('whole exact control reversal '+name,reverse==old[name]);files[target]=text;recipes[target]={'baseline_path':name,'before':pin(old[name]),'after':pin(text),'substitutions':steps}
sp='sources/ElevenSixFourteenAfterFourCenterCore.lean.txt';ap='audits/ElevenSixFourteenAfterFourCenterCore.lean.txt'
for name in [old_driver,oi['modules'][0]['source']['path'],oi['modules'][0]['audit_path']]:del files[name]
files[sp]=source;files[ap]=audit;files['owner-endpoints.json']=sf['ENDPOINTS.json']
for name,body in sf.items():files['owner-center-core/'+name]=body
files['owner-center-core/SOURCE_PACKET.json']=pr
files['reviews/center_core_source_review.json']=rr
files['reviews/review_center_core_source.py']=(R/'research_cache/after_four_center_core/review_support.py').read_text()
files['source-owner-readbacks.json']=reads_raw
files['original-intakes/accepted-qnine-r1-controller-model.json']=lr
ra={'binding':'CURRENT_FROZEN_PAYLOAD_WITH_EXISTING_IMMUTABLE_REVIEW_BLOB','path':'reviews/center_core_source_review.json',**pin(rr),'source_owner':OWNER}
sr={'status':'PASS_INDEPENDENT_SOURCE_API_FULL1','reviewers':['support_witness_lean'],'source_commit':OWNER,'source_sha256':pin(source)['sha256'],'audit_sha256':pin(audit)['sha256'],'full_types':1,'native_status':'CANONICAL_GATE_UNEXECUTED_NO_CANONICAL_ACCEPTANCE_ASSERTED','dependency_status':'GENUINE_ORIGINAL_FOUNDATION_ACCEPTED','review_artifact':ra,'local_review_path':ra['path'],'source_authorship':'root','controller_authorship':'support_witness_lean','independent_controller_reviewer':'verification_route','final_controller_review':'NOT_YET_PERFORMED','source_review_check_count':53,'source_review_finding_count':10,'review_source_commit_path_not_invented':True}
spec=copy.deepcopy(oi);spec.pop('r1_repair');spec['schema']='p196-r91-after-four-center-core-input-v1';spec['branch']=BRANCH
spec['modules']=[{k:copy.deepcopy(meta[k]) for k in ['module','imports','endpoints','audit_layout','audit_header','type_examples']}]
spec['modules'][0].update({'source':{'path':sp,'original_commit':OWNER,'original_path':OD+'/ElevenSixFourteenAfterFourCenterCore.lean.txt','bytes':pin(source)['bytes'],'sha256':pin(source)['sha256']},'audit_path':ap,'audit':{'original_commit':OWNER,'original_path':OD+'/ImportedAudit.lean.txt','bytes':pin(audit)['bytes'],'sha256':pin(audit)['sha256']},'source_review':copy.deepcopy(sr),'mathematical_group':'after_four_center_core'})
spec['source_review']=copy.deepcopy(sr);spec['new_endpoint_groups']={'after_four_center_core':meta['endpoints']}
spec['scope']=copy.deepcopy(oi['scope']);spec['scope'].update({'per_module_endpoint_counts':[1],'new_endpoint_count':1,'groups':SCOPE})
spec['controller_model']={'baseline_candidate':BC,'baseline_directory':base['directory'],'baseline_genuine_carrier':GC,'baseline_original_run':51862315523,'baseline_packet':pin(br),'baseline_full16_ledger':{'commit':'4a5b61d8f7b1395a6aa951b9c6445cbe4421ff34','path':'research/checkpoints/serotine91-original-intakes-20261224/qnine-carry-local-control-r1-bb88cb90.json',**pin(lr)},'baseline_final_controller_review':{'commit':'9fdd1d1fcc9593607bcd1a16c103447bd130e4a6','path':'research/checkpoints/serotine91-independent-controller-reviews-20261224/qnine-carry-local-control-r1-bb88cb90.json','bytes':189608,'sha256':'c12e8c128157b318ea2ec7c96755157857d8e4852d6075dc10723cd02d166fff'},'actual_execution_helper':copy.deepcopy(base['actual_execution_helper']),'driver_native_call_block':copy.deepcopy(base['driver_native_call_block']),'original73_transport_unchanged':True,'original_report_source_key_guards_unchanged':True,'exact_original_foundation_identity_unchanged':True,'shared_runtime_helpers_unchanged':True,'source_scope':'Foundation only','old_native_stages':0,'QNine_target_imported':False,'source_and_controller_have_same_author':False,'independent_source_review_owner':'support_witness_lean','independent_controller_reviewer':'verification_route','activation_owner':'root'}
check('new execution input contains no inherited target repair','r1_repair' not in spec and 'PENDING' not in repr(spec))
check('same original Foundation descriptor',spec['dependencies']==oi['dependencies'] and spec['expected_foundation_dependencies']==oi['expected_foundation_dependencies'])
check('new scope1 full1 new3 old1 native0 closure2',[spec['scope'][k] for k in ['new_module_count','new_endpoint_count','new_native_processes','old_module_count','old_native_processes','project_import_closure_count']]==[1,1,3,1,0,2])
files['input.json']=dump(spec);files['source-review.json']=dump(sr)
inventory=json.loads(old['inventory.json']);inventory['modules']=copy.deepcopy(spec['modules']);inventory['source_owner']=OWNER;inventory['schema']='p196-r91-after-four-center-core-inventory-v1';inventory['scope']=copy.deepcopy(spec['scope']);files['inventory.json']=dump(inventory)
union['schema']='p196-r91-after-four-center-core-original-union-v1';union['target_module']=MODULE;union['QNine_target_imported']=False;files['dependency_union.json']=dump(union)
files['owner-provenance.json']=dump({'source_owner':OWNER,'source_directory':OD,'source_packet':pin(pr),'source':pin(source),'audit':pin(audit),'independent_source_review':ra,'target_status':'SOURCE_REVIEWED_CANONICAL_NATIVE_ACCEPTANCE_NOT_ASSERTED','local_diagnostic_does_not_replace_canonical_receipts':True,'baseline_model':BC,'baseline_genuine_original':GC,'native_executions':0,'old_native_executions':0,'ref_mutations':0})
files['workflow_scope.json']=dump({**spec['scope'],'branch':BRANCH,'workflow_path':WF,'source_owner':OWNER,'required_primary_parent':GC,'candidate':None,'activation_owner':'root','native_executions':0,'ref_mutations':0})
files['README.md']='# AfterFourCenterCore isolated full1 gate\n\nCompile, same-object replay and audit only the new standalone center obstruction. Copy the exact accepted Foundation import with zero old native work. The accepted QNine R1 controller supplies the runtime and native-control model; its target is not an imported dependency.\n\nThe single full endpoint preserves the supplied e/u rows, exact carry profiles and width relations. The repaired private helpers are copied verbatim into this Foundation-only module. Independent source/API/full1 review: 53 checks plus 10 findings. The existing review blob is included in the frozen payload; no source-owner review pathname is invented.\n\nOriginal QNine repairs, failures and accepted receipt remain historical control-model evidence. None is attributed to the new CenterCore target. Root alone activates the dedicated branch after independent controller and immutable binding review. Canonical target acceptance is not asserted.\n'
fc={}
for name,bn in [('prepare_packet.py','prepare_packet.py'),(DRIVER,old_driver),('publish_evidence.py','publish_evidence.py')]:
 before,after=functions(old[bn]),functions(files[name]);check('same function names '+name,list(before)==list(after));fc[name]={'unchanged':{k:pin(v) for k,v in before.items() if v==after[k]},'retargeted':{k:{'before':pin(v),'after':pin(after[k])} for k,v in before.items() if v!=after[k]}}
for name in ['successor_gate.py','lean_source.py','consumer_runtime_hydrate.py','accepted-foundation-identity.json']:check('byte-identical common control '+name,files[name]==old[name])
stage=functions(files['successor_gate.py'])['run_stage'];exact('actual run_stage helper unchanged',stage,2118,'a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
exact('whole native helper unchanged',files['successor_gate.py'],29007,'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
def native_block(s):return s[s.index('            before = h.NATIVE_PROCESSES'):s.index('            result = {',s.index('            before = h.NATIVE_PROCESSES'))]
nb=native_block(files[DRIVER]);check('whole native block byte-identical',nb==native_block(old[old_driver]));exact('native1015 exact',nb,1015,'8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
retained=[k for k in oi if k in spec and oi[k]==spec[k]]
for key in ['state','original_report','original73','toolchain','checker_commit','runtime','runtime_artifact','allowed_axioms','dependency_compilations','dependency_replays','accepted_model','dependencies','expected_foundation_dependencies']:check('inherited exact input '+key,oi[key]==spec[key])
for name in ['prepare_packet.py',DRIVER,'publish_evidence.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:ast.parse(files[name]);check('Python AST parse only '+name,True)
guard={};exec(compile(files['lean_source.py'],'unchanged_lexical_guard.py','exec'),guard)
for name,text in [('source',source),('audit',audit)]:clean=guard['strip'](text);check('source guard '+name,not list(guard['banned_matches'](clean)) and not list(guard['meta_matches'](clean)))
check('sole Foundation import',guard['imports'](source)==meta['imports']==[F])
prints=''.join('#print axioms '+x+'\n' for x in meta['endpoints'])
check('native full1 audit exact',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+prints==audit)
check('canonical full1 audit exact',meta['audit_header']+'\n\n'.join(t.rstrip('\n') for t in meta['type_examples'])+'\n\n'+prints==audit)
check('live driver full1 and one accepted target','COUNTS = [1]' in files[DRIVER] and 'ONE_MODULE_ONE_ENDPOINT_PASS' in files[DRIVER] and 'ONE_MODULE_THREE_ENDPOINTS_PASS' not in files[DRIVER])
check('all three native stages still required','result["native_processes"] == 3' in files[DRIVER] and 'len(result["records"]) == 3' in files['publish_evidence.py'])
check('workflow title full1','one explicit type audit' in files['workflow.template.yml'] and 'three explicit type audits' not in files['workflow.template.yml'])
check('three source-review copies agree',spec['source_review']==spec['modules'][0]['source_review']==json.loads(files['source-review.json']))
check('inventory current module and full1 scope exact',inventory['modules']==spec['modules'] and inventory['scope']==spec['scope'])
delta={'schema':'p196-r91-after-four-center-core-controller-delta-v1','baseline_candidate':BC,'baseline_carrier':GC,'baseline_packet':pin(br),'recipes':recipes,'function_comparison':fc,'unchanged_input_sections':retained,'changed_input_sections':[k for k in oi if k in spec and oi[k]!=spec[k]],'removed_current_target_repair_sections':['r1_repair'],'native_run_stage':pin(stage),'driver_native_block':pin(nb),'source_owner':OWNER,'new_module':MODULE,'scope':spec['scope'],'own_native_executions':0,'own_ref_mutations':0}
files['controller_delta.json']=dump(delta)
archive_changes=[name for name in old if name not in files or old[name]!=files[name]]
for name in ['static_checks.json','payload_manifest.json']:
 if name not in archive_changes:archive_changes.append(name)
for name,body in old.items():
 if name in archive_changes:files['history/accepted-qnine-r1/'+name]=body;check('historical QNine body '+name,files['history/accepted-qnine-r1/'+name]==body)
 else:check('unchanged QNine body '+name,files[name]==body)
files['history/accepted-qnine-r1/workflow.yml']=base['workflow']
files['history/accepted-qnine-r1/BASELINE_IDENTITY_MAP.json']=dump({'candidate':BC,'carrier':GC,'packet':pin(br),'payload_subtree':base['tree']['sha'],'file_pins':{name:pin(body) for name,body in old.items()},'file_order':list(old),'all_raw_bodies_preserved':True,'accepted_model_target_is_not_imported':True})
check('new builder validation path does not overwrite baseline','validation/build_controller.py' not in old)
files['validation/build_controller.py']=Path(__file__).read_text()
files['static_checks.json']=dump({'schema':'p196-r91-after-four-center-core-author-static-checks-v1','status':'PASS_STATIC_NO_NATIVE','checks':checks,'check_count':len(checks),'python_ast_parser_executed':True,'lexical_guard_executed':True,'generated_controller_executions':0,'native_executions':0,'ref_mutations':0})
files['payload_manifest.json']=dump({'schema':'p196-r91-after-four-center-core-payload-v1','files':{name:{k:pin(files[name])[k] for k in ['bytes','sha256']} for name in sorted(files) if name!='payload_manifest.json'}})
workflow=files['workflow.template.yml'].replace('__PAYLOAD_MANIFEST_SHA256__',pin(files['payload_manifest.json'])['sha256']);tree=tree_for(files)
packet={'schema':'serotine91-after-four-center-core-controller-packet-v1','status':'FROZEN_GENUINE_BASELINE_CONTEXT_BOUND_AWAITING_INDEPENDENT_CONTROLLER_REVIEW','candidate':None,'required_primary_parent':GC,'additional_parents':[OWNER],'directory':DIR,'driver':DRIVER,'branch':BRANCH,'source_owner':OWNER,'source_directory':OD,'files':files,'workflow_path':WF,'workflow':workflow,'workflow_installed_by_author':False,'input_pin':pin(files['input.json']),'manifest_pin':pin(files['payload_manifest.json']),'workflow_pin':pin(workflow),'scope':spec['scope'],'baseline_candidate':BC,'baseline_packet':pin(br),'genuine_baseline_ledger':pin(lr),'source_packet':pin(pr),'source_review':ra,'actual_execution_helper':base['actual_execution_helper'],'driver_native_call_block':base['driver_native_call_block'],'construction':delta,'retained_input_sections':retained,'baseline_changed_paths':archive_changes,'baseline_deleted_live_paths':[name for name in old if name not in files],'tree':tree,'static_check_count':len(checks),'native_executions':0,'old_native_executions':0,'ref_mutations':0,'activation_owner':'root'}
raw=dump(packet);(OUT/'AFTER_FOUR_CENTER_CORE_CONTROLLER_PACKET.json').write_text(raw)
freeze={'packet':pin(raw),'tree':tree['root'],'file_count':len(files),'tree_count':len(tree['trees']),'checks':len(checks),'input':packet['input_pin'],'manifest':packet['manifest_pin'],'workflow':packet['workflow_pin'],'required_primary_parent':GC,'source_owner':OWNER}
(OUT/'FREEZE.json').write_text(dump(freeze));print(dump(freeze))
