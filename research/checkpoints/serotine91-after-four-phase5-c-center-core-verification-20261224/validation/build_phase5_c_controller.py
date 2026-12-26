from pathlib import Path
import ast, copy, hashlib, json, re

R=Path('/workspace/scratch/ab208c869d0b')
OUT=R/'research_cache/phase_five_c_center_core_controller'
OWNER='279499d252be589d369cdd237fb1d049610a5b26'
OD='research/checkpoints/serotine91-after-four-phase5-c-center-core-20261224'
DIR='research/checkpoints/serotine91-after-four-phase5-c-center-core-verification-20261224'
BRANCH='research/serotine91-after-four-phase5-c-center-core-verify-20261224'
WF='.github/workflows/serotine91-after-four-phase5-c-center-core.yml'
DRIVER='after_four_phase5_c_center_core_gate.py'
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore'
NAME='ElevenSixFourteenAfterFourPhaseFiveCCenterCore.lean.txt'
BASELINE='ff87dd34cae5ccf3d47217c004a395fae7d8722d'
PRIMARY='532e8fe4e4568e1bb1040702cb66a035e15b9aa0'
F='P196.Foundations.LychrelDigitSums'
GROUP='after_four_phase5_c_center_core'
SCOPE='One Foundation-only endpoint: the SAME supplied E/U rows, exact21-clause phase5 C profile, actual E growth and row agreement, U/T/R nongrowth, Q growth, S/Z nongrowth, final W-small and w<=A/2 force w<A/2. Copy the sole accepted Foundation source/object/trace with zero old native work; compile, replay and audit only this new PhaseFiveCCenterCore full1 target.'
checks=[]
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,value):
 if not value:raise AssertionError(n)
 checks.append({'check':n,'status':'PASS'})
def exact(n,s,size,sha):check(n,pin(s)['bytes']==size and pin(s)['sha256']==sha)
def functions(s):
 lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def tree_for(files):
 root={};trees=[]
 for path,body in files.items():
  node=root;parts=path.split('/')
  for part in parts[:-1]:node=node.setdefault(part,{})
  node[parts[-1]]=pin(body)['git_blob']
 def walk(node,path=''):
  entries=[]
  for name,value in node.items():
   isdir=isinstance(value,dict);sha=walk(value,path+name+'/') if isdir else value
   entries.append({'path':name,'mode':'040000' if isdir else '100644','type':'tree' if isdir else 'blob','sha':sha})
  entries.sort(key=lambda e:(e['path']+('/' if e['type']=='tree' else '')).encode())
  raw=b''.join((('40000' if e['type']=='tree' else '100644')+' '+e['path']).encode()+b'\0'+bytes.fromhex(e['sha']) for e in entries)
  sha=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
  trees.append({'path':path.rstrip('/'),'sha':sha,'entries':entries});return sha
 return {'root':walk(root),'trees':trees,'file_pins':{n:pin(s) for n,s in files.items()},'file_count':len(files)}

base_raw=(R/'research_cache/after_four_center_core_controller/AFTER_FOUR_CENTER_CORE_CONTROLLER_PACKET.json').read_text()
base=json.loads(base_raw);old=base['files'];oi=json.loads(old['input.json']);old_driver=base['driver']
exact('Exact accepted ff87 controller packet',base_raw,1753235,'dbea67f7286359d9ef9d8087ba2b681d1bd40fa9cad1eccf36ed97bd8f9aa7e2')
check('Exact baseline packet Git identity',pin(base_raw)['git_blob']=='03d72f883b6b1317a3c2b6a9083ffa919c2bf0b4')
check('Independent binary tree reproduces accepted baseline',tree_for(old)['root']==base['tree']['root']=='105d5912c2866e23fd644ca287c306d3a99dde20')
ledger_raw=(R/'research_cache/original_center_core_ff87/original_intake_ledger.json').read_text();ledger=json.loads(ledger_raw);acc=ledger['accepted_import']
exact('Genuine accepted Core full16 ledger',ledger_raw,41497,'f51c31e39eb881fc93bcf52c01fe0ba5eebe2431661e4ca848efd47f3f90733e')
check('Actual accepted baseline candidate carrier and run',acc['source_commit']==BASELINE and acc['carrier_commit']==PRIMARY and str(acc['workflow_run'])=='51868518157')
check('Genuine accepted Core context is original Foundation only',acc['expected_original_dependency_count']==1 and set(acc['original_dependencies'])=={F} and len(acc['expected_endpoints'])==1)
union=json.loads(old['dependency_union.json'])
check('Genuine original Foundation identity equals inherited map',acc['original_dependencies']==union['expected_prepared_dependencies']==oi['expected_foundation_dependencies'])
check('Operational Foundation descriptor retains all four original identities',all(oi['dependencies'][F][k]==v for k,v in acc['original_dependencies'][F].items()))
root13_raw=(R/'research_cache/original_center_core_ff87/ROOT13_BINDINGS.json').read_text()
prior_review_raw=(R/'research_cache/verification_route/after_four_center_core_controller/verification_final_controller_review.json').read_text()
exact('Exact accepted baseline final2087 review',prior_review_raw,290774,'d098f239dff8b8a6ff62ece4b99efe9adf2b85c1ccc027f66ef404fb6398665e')
prior_review_locator=json.loads((R/'research_cache/verification_route/after_four_center_core_controller/FINAL_ARCHIVE.json').read_text())
source_packet_raw=(R/'research_cache/after_first_four_phase5_center/SOURCE_PACKET.json').read_text();spacket=json.loads(source_packet_raw);sf=spacket['files']
exact('Exact independently reviewed core source packet',source_packet_raw,278253,'99214992b730f485263b48dad781e4e7eafe9504fa9e804172ed3f96d0949708')
for n,s in sf.items():check('Exact raw source-package member '+n,pin(s)==spacket['pins'][n])
source=sf[NAME];audit=sf['ImportedAudit.lean.txt'];meta=json.loads(sf['ENDPOINTS.json'])
review_raw=(R/'research_cache/verification_route/phase_five_c_center/verification_source_review.json').read_text();review=json.loads(review_raw)
exact('Independent source review211+19 exact',review_raw,40146,'6ab8a72aa23d39995cde4c12f9d723fb4d1585a390bb9ced95bcba99c4bf7bb0')
owner_raw=(OUT/'OWNER_READBACKS.json').read_text();owner=json.loads(owner_raw)
check('Exact current immutable source-owner directory',owner['owner']==OWNER and owner['directory']==OD)
for row in owner['reads']:
 body=review_raw if row['name']=='independent_review.json' else sf[row['name']]
 check('Whole immutable owner raw '+row['name'],row['response']['content']==body and row['response']['sha']==pin(body)['git_blob'])
check('Exactly four immutable owner reads',len(owner['reads'])==4)

files=dict(old)
common=[('after-four-center-core','after-four-phase5-c-center-core'),('AfterFourCenterCore','AfterFourPhaseFiveCCenterCore'),('after_four_center_core','after_four_phase5_c_center_core'),(oi['scope']['groups'],SCOPE)]
extras={'prepare_packet.py':[(oi['modules'][0]['source']['original_commit'],OWNER),(oi['modules'][0]['source']['sha256'],pin(source)['sha256']),('EXACT_AFTER_FOUR_CENTER_CORE_PACKET_PREPARED_NO_NATIVE_EXECUTION','EXACT_AFTER_FOUR_PHASE5_C_CENTER_CORE_PACKET_PREPARED_NO_NATIVE_EXECUTION')],old_driver:[],'publish_evidence.py':[],'workflow.template.yml':[]}
recipes={}
for n in ['prepare_packet.py',old_driver,'publish_evidence.py','workflow.template.yml']:
 text=old[n];steps=[]
 for before,after in common+extras[n]:
  count=text.count(before)
  if (before,after) in extras[n]:check('Required substitution '+n+':'+before[:35],count>0)
  if count:text=text.replace(before,after);steps.append({'before':before,'after':after,'count':count})
 target=DRIVER if n==old_driver else n;rev=text
 for s in reversed(steps):
  check('Reversible replacement count '+n+':'+s['before'][:35],rev.count(s['after'])==s['count']);rev=rev.replace(s['after'],s['before'])
 check('Exact whole control reversal '+n,rev==old[n]);files[target]=text
 recipes[target]={'baseline_path':n,'before':pin(old[n]),'after':pin(text),'substitutions':steps}
source_path='sources/'+NAME;audit_path='audits/'+NAME
for n in [old_driver,oi['modules'][0]['source']['path'],oi['modules'][0]['audit_path']]:del files[n]
files[source_path]=source;files[audit_path]=audit;files['owner-endpoints.json']=sf['ENDPOINTS.json']
for n,s in sf.items():files['owner-phase5-c-center-core/'+n]=s
files['owner-phase5-c-center-core/SOURCE_PACKET.json']=source_packet_raw
files['reviews/phase5_c_center_core_source_review.json']=review_raw
files['reviews/accepted_core_controller_final_review.json']=prior_review_raw
files['original-intakes/accepted-core-ff87-controller-model.json']=ledger_raw
files['original-intakes/accepted-core-ff87-root13.json']=root13_raw
files['source-owner-readbacks.json']=owner_raw
ra={'binding':'IMMUTABLE_SOURCE_OWNER_AND_CURRENT_FROZEN_PAYLOAD','source_owner':OWNER,'original_commit':OWNER,'original_path':OD+'/independent_review.json','path':'reviews/phase5_c_center_core_source_review.json',**pin(review_raw)}
sr={'status':'PASS_INDEPENDENT_SOURCE_API_FULL1','reviewers':['verification_route'],'source_commit':OWNER,'source_sha256':pin(source)['sha256'],'audit_sha256':pin(audit)['sha256'],'full_types':1,'native_status':'CANONICAL_GATE_UNEXECUTED_NO_CANONICAL_ACCEPTANCE_ASSERTED','dependency_status':'GENUINE_ORIGINAL_FOUNDATION_ACCEPTED','review_artifact':ra,'local_review_path':ra['path'],'source_authorship':'direct196_frontier','controller_authorship':'verification_route','independent_controller_reviewer':'root','final_controller_review':'NOT_YET_PERFORMED','source_review_check_count':211,'source_review_finding_count':19,'review_source_commit_path_not_invented':True}
spec=copy.deepcopy(oi);spec['schema']='p196-r91-after-four-phase5-c-center-core-input-v1';spec['branch']=BRANCH
spec['modules']=[{k:copy.deepcopy(meta[k]) for k in ['module','imports','endpoints','audit_layout','audit_header','type_examples']}]
spec['modules'][0].update({'source':{'path':source_path,'original_commit':OWNER,'original_path':OD+'/'+NAME,'bytes':pin(source)['bytes'],'sha256':pin(source)['sha256']},'audit_path':audit_path,'audit':{'original_commit':OWNER,'original_path':OD+'/ImportedAudit.lean.txt','bytes':pin(audit)['bytes'],'sha256':pin(audit)['sha256']},'source_review':copy.deepcopy(sr),'mathematical_group':GROUP})
spec['source_review']=copy.deepcopy(sr);spec['new_endpoint_groups']={GROUP:meta['endpoints']}
spec['scope']=copy.deepcopy(oi['scope']);spec['scope']['groups']=SCOPE
spec['controller_model']={'baseline_candidate':BASELINE,'baseline_directory':base['directory'],'baseline_genuine_carrier':PRIMARY,'baseline_original_run':51868518157,'baseline_packet':pin(base_raw),'baseline_full16_ledger':{'commit':'21bfbe870bb2777f6304c5ed3d235b9108e1d07a','path':'research/checkpoints/serotine91-original-intakes-20261224/after-four-center-core-ff87dd34.json',**pin(ledger_raw)},'baseline_final_controller_review':prior_review_locator,'baseline_root13':{'path':'original-intakes/accepted-core-ff87-root13.json',**pin(root13_raw)},'actual_execution_helper':copy.deepcopy(base['actual_execution_helper']),'driver_native_call_block':copy.deepcopy(base['driver_native_call_block']),'original73_transport_unchanged':True,'original_report_source_key_guards_unchanged':True,'exact_original_foundation_identity_unchanged':True,'shared_runtime_helpers_unchanged':True,'source_scope':'Foundation only','old_native_stages':0,'accepted_Core_target_imported':False,'source_and_controller_have_same_author':False,'source_author':'direct196_frontier','independent_source_review_owner':'verification_route','controller_author':'verification_route','independent_controller_reviewer':'root','activation_owner':'root'}
check('Operational input has no pending receipt or owner','PENDING' not in repr(spec))
check('Same sole original Foundation descriptor',spec['dependencies']==oi['dependencies'] and spec['expected_foundation_dependencies']==oi['expected_foundation_dependencies'])
check('New target full1/new3 old1/native0 closure2',[spec['scope'][k] for k in ['new_module_count','new_endpoint_count','new_native_processes','old_module_count','old_native_processes','project_import_closure_count']]==[1,1,3,1,0,2])
files['input.json']=dump(spec);files['source-review.json']=dump(sr)
inventory={'schema':'p196-r91-after-four-phase5-c-center-core-inventory-v1','modules':copy.deepcopy(spec['modules']),'scope':copy.deepcopy(spec['scope']),'source_owner':OWNER,'frozen':True};files['inventory.json']=dump(inventory)
union['schema']='p196-r91-after-four-phase5-c-center-core-original-union-v1';union['target_module']=MODULE;union['accepted_Core_target_imported']=False;files['dependency_union.json']=dump(union)
files['owner-provenance.json']=dump({'source_owner':OWNER,'source_directory':OD,'source_packet':pin(source_packet_raw),'source':pin(source),'audit':pin(audit),'independent_source_review':ra,'target_status':'SOURCE_REVIEWED_CANONICAL_NATIVE_ACCEPTANCE_NOT_ASSERTED','local_diagnostic_does_not_replace_canonical_receipts':True,'source_author':'direct196_frontier','controller_author':'verification_route','independent_controller_reviewer':'root','baseline_model':BASELINE,'baseline_genuine_original':PRIMARY,'native_executions':0,'old_native_executions':0,'ref_mutations':0})
files['workflow_scope.json']=dump({**spec['scope'],'branch':BRANCH,'workflow_path':WF,'source_owner':OWNER,'required_primary_parent':PRIMARY,'candidate':None,'activation_owner':'root','controller_author':'verification_route','independent_controller_reviewer':'root','native_executions':0,'ref_mutations':0})
files['README.md']='# PhaseFiveCCenterCore isolated full1 gate\n\nCompile, same-object replay and audit only the new Foundation-only phase5 C center core. The exact21-clause E/U/T/R/Q/S/Z profile, supplied width and clock facts, pointwise agreement, final W-small and weak half bound yield the strict half bound. The complete explicit imported type is frozen.\n\nReuse only the genuine accepted Foundation source/object/trace, with zero old compilation or replay. The accepted prior CenterCore supplies the controller model; its target is not imported. All original runtime, axiom, same-object, accepted-key and resource guards are unchanged.\n\nSource author: Direct. Independent source/API/full1 review: verification_route,211 checks plus19 findings. Controller author: verification_route. Independent controller reviewer and sole activation owner: Root. This packet does not claim its own independent controller review or canonical target acceptance.\n\nOriginal baseline source history, receipts, failures and local diagnostic limitations are retained as provenance. They are not target native outcomes. The dedicated workflow is prepared for an inactive commit only; Root activates after independent review and fresh checks.\n'

fc={}
for n,bn in [('prepare_packet.py','prepare_packet.py'),(DRIVER,old_driver),('publish_evidence.py','publish_evidence.py')]:
 before,after=functions(old[bn]),functions(files[n]);check('Same top-level function names '+n,list(before)==list(after))
 fc[n]={'unchanged':{k:pin(v) for k,v in before.items() if v==after[k]},'retargeted':{k:{'before':pin(v),'after':pin(after[k])} for k,v in before.items() if v!=after[k]}}
for n in ['successor_gate.py','lean_source.py','consumer_runtime_hydrate.py','accepted-foundation-identity.json']:check('Whole common helper or identity byte-exact '+n,files[n]==old[n])
stage=functions(files['successor_gate.py'])['run_stage']
exact('Actual run_stage including terminal LF unchanged',stage,2118,'a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
exact('Entire shared successor helper unchanged',files['successor_gate.py'],29007,'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
def native_block(s):return s[s.index('            before = h.NATIVE_PROCESSES'):s.index('            result = {',s.index('            before = h.NATIVE_PROCESSES'))]
nb=native_block(files[DRIVER]);check('Entire three-stage driver native block unchanged',nb==native_block(old[old_driver]))
exact('Driver native call block exact1015',nb,1015,'8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
retained=[k for k in oi if k in spec and oi[k]==spec[k]]
for k in ['state','original_report','original73','toolchain','checker_commit','runtime','runtime_artifact','allowed_axioms','dependency_compilations','dependency_replays','accepted_model','dependencies','expected_foundation_dependencies']:check('Unchanged original input section '+k,spec[k]==oi[k])
for n in ['prepare_packet.py',DRIVER,'publish_evidence.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:
 ast.parse(files[n]);check('Static Python AST parse only '+n,True)
check('Source imports only accepted Foundation',re.findall(r'(?m)^import (.+)$',source)==meta['imports']==[F])
check('Exact single public full1 endpoint',len(meta['endpoints'])==len(meta['type_examples'])==1 and meta['module']==MODULE)
prints=''.join('#print axioms '+x+'\n' for x in meta['endpoints'])
check('Full1 audit exact native renderer',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+prints==audit)
check('Full1 audit exact canonical renderer','\n\n'.join([meta['audit_header'].rstrip(),meta['type_examples'][0].rstrip(),prints.rstrip()])+'\n'==audit)
check('Driver retains full1 and exact one-target success contract','COUNTS = [1]' in files[DRIVER] and 'ONE_MODULE_ONE_ENDPOINT_PASS' in files[DRIVER])
check('Driver and publisher require exactly all three stages','result["native_processes"] == 3' in files[DRIVER] and 'len(result["records"]) == 3' in files['publish_evidence.py'])
check('Workflow title retains one explicit audit','one explicit type audit' in files['workflow.template.yml'])
check('All three current source-review summaries agree',spec['source_review']==spec['modules'][0]['source_review']==json.loads(files['source-review.json']))
check('Current inventory and source order exact',inventory['modules']==spec['modules'] and inventory['scope']==spec['scope'])
delta={'schema':'p196-r91-after-four-phase5-c-center-core-controller-delta-v1','baseline_candidate':BASELINE,'baseline_carrier':PRIMARY,'baseline_packet':pin(base_raw),'recipes':recipes,'function_comparison':fc,'unchanged_input_sections':retained,'changed_input_sections':[k for k in oi if k in spec and oi[k]!=spec[k]],'native_run_stage':pin(stage),'driver_native_block':pin(nb),'source_owner':OWNER,'new_module':MODULE,'scope':spec['scope'],'source_author':'direct196_frontier','controller_author':'verification_route','independent_controller_reviewer':'root','own_native_executions':0,'own_ref_mutations':0}
files['controller_delta.json']=dump(delta)
changed=[n for n in old if n not in files or old[n]!=files[n]]
for n in ['static_checks.json','payload_manifest.json']:
 if n not in changed:changed.append(n)
restoration={}
for n,s in old.items():
 target='history/accepted-core-ff87/'+n if n in changed else n
 if n in changed:files[target]=s
 check('Preserved every original accepted baseline body '+n,files[target]==s)
 restoration[n]={'current_path':target,**pin(s)}
files['history/accepted-core-ff87/workflow.yml']=base['workflow']
files['history/accepted-core-ff87/BASELINE_IDENTITY_MAP.json']=dump({'candidate':BASELINE,'actual_accepted_carrier':PRIMARY,'packet':pin(base_raw),'payload_subtree':base['tree']['root'],'file_order':list(old),'restoration_map':restoration,'all_raw_bodies_preserved':True,'baseline_target_imported':False})
builder_path='validation/build_phase5_c_controller.py'
check('New static builder uses a fresh provenance path',builder_path not in old)
files[builder_path]=Path(__file__).read_text()
files['static_checks.json']=dump({'schema':'p196-r91-after-four-phase5-c-center-core-author-static-checks-v1','status':'PASS_STATIC_NO_NATIVE','checks':checks,'check_count':len(checks),'python_ast_parser_executed':True,'generated_preparer_executions':0,'generated_controller_executions':0,'lean_compiler_processes':0,'checker_executions':0,'native_executions':0,'old_native_executions':0,'ref_mutations':0,'independent_controller_review_claim':False})
files['payload_manifest.json']=dump({'schema':'p196-r91-after-four-phase5-c-center-core-payload-v1','files':{n:{k:pin(files[n])[k] for k in ['bytes','sha256']} for n in sorted(files) if n!='payload_manifest.json'}})
workflow=files['workflow.template.yml'].replace('__PAYLOAD_MANIFEST_SHA256__',pin(files['payload_manifest.json'])['sha256'])
tree=tree_for(files)
packet={'schema':'serotine91-after-four-phase5-c-center-core-controller-packet-v1','status':'FROZEN_INACTIVE_AWAITING_ROOT_INDEPENDENT_CONTROLLER_REVIEW','candidate':None,'required_primary_parent':PRIMARY,'additional_parents':[OWNER],'directory':DIR,'driver':DRIVER,'branch':BRANCH,'source_owner':OWNER,'source_directory':OD,'files':files,'workflow_path':WF,'workflow':workflow,'workflow_installed_by_author':False,'input_pin':pin(files['input.json']),'manifest_pin':pin(files['payload_manifest.json']),'workflow_pin':pin(workflow),'scope':spec['scope'],'baseline_candidate':BASELINE,'baseline_packet':pin(base_raw),'genuine_baseline_ledger':pin(ledger_raw),'source_packet':pin(source_packet_raw),'source_review':ra,'source_author':'direct196_frontier','controller_author':'verification_route','independent_controller_reviewer':'root','actual_execution_helper':base['actual_execution_helper'],'driver_native_call_block':base['driver_native_call_block'],'construction':delta,'retained_input_sections':retained,'baseline_changed_paths':changed,'baseline_deleted_live_paths':[n for n in old if n not in files],'tree':tree,'static_check_count':len(checks),'generated_preparer_executions':0,'generated_controller_executions':0,'lean_compiler_processes':0,'checker_executions':0,'native_executions':0,'old_native_executions':0,'ref_mutations':0,'activation_owner':'root'}
body=dump(packet)
packet_path=OUT/'PHASE_FIVE_C_CENTER_CORE_CONTROLLER_PACKET.json';packet_path.write_text(body)
for n,s in files.items():
 q=OUT/'payload'/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s)
 assert q.read_bytes()==s.encode(),n
(OUT/'workflow.yml').write_text(workflow)
freeze={'packet':pin(body),'path':str(packet_path),'payload_tree':tree['root'],'payload_file_count':len(files),'tree_count':len(tree['trees']),'static_check_count':len(checks),'input':packet['input_pin'],'manifest':packet['manifest_pin'],'workflow':packet['workflow_pin'],'required_primary_parent':PRIMARY,'additional_parents':[OWNER],'source_owner':OWNER,'source':pin(source),'audit':pin(audit),'scope':spec['scope'],'recipes':{n:{'replacement_kinds':len(v['substitutions']),'total_occurrences':sum(s['count'] for s in v['substitutions'])} for n,v in recipes.items()},'unchanged_function_count':sum(len(v['unchanged']) for v in fc.values()),'source_author':'direct196_frontier','controller_author':'verification_route','independent_controller_reviewer':'root','all_local_raw_readbacks_exact':True,'native_executions':0,'ref_mutations':0}
(OUT/'FREEZE.json').write_text(dump(freeze))
assert packet_path.read_text()==body
print(dump(freeze))
