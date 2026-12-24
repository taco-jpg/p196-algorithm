#!/usr/bin/env python3
"""Independent source/binding review. No proof process or heavy restoration."""
from pathlib import Path
import ast, copy, hashlib, importlib.util, json, re, subprocess, sys
sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/ee28969dc423')
BASE = ROOT/'evidence/future5_controls_v2'
REFERENCE_SHA = '11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6'
EXPECTED = {
 'physical':'d0f383783fa5abe27c878438759a26281594a26df43b79332f4199fbd7fb482d',
 'forced':'5779e511a746b63e819c606b1c91c9ea27eeadb5c9b7f6b82ad5e918883c0e34'}
LIMITS = {'address_space_bytes':3221225472,'cpu_seconds':1200,'threads':1,'wall_seconds':1200}
CRITICAL = ['run_stage','run_requested','child_limits','kill_child','promote','verify_stage_timing',
 'verify_completion','verify_success','accepted_stage','state_check','stage_remaining','stage_specs',
 'stage_kind','expected_command','axiom_inventory','check_runtime','numbered','slot_reference',
 'lock_controller','write_new','save','save_latest']
CHANGED = ['audit_text','configuration','dependency_gate','input_snapshot','prepare','review_identities','verify_assembly']
native_attempts = []
def blocked(*a, **k):
 native_attempts.append(True)
 raise RuntimeError('Native process forbidden in independent source-only review')
subprocess.Popen = blocked
subprocess.run = blocked
def require(ok, msg):
 if not ok: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p): return json.loads(Path(p).read_bytes())
def funcs(text):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def pin(p, expected=None):
 p=Path(p);h=sha(p)
 if expected is not None: require(h==expected, 'File pin differs: '+str(p))
 return {'path':str(p),'sha256':h,'bytes':p.stat().st_size}

ref=BASE/'reference/engine11dc.py'
pin(ref,REFERENCE_SHA)
old=funcs(ref.read_text())
dep=read(BASE/'dependencies.json')
spec=read(BASE/'capsules.json')
require(spec['accepted_dependency_count']==113 and spec['imported_endpoint_count']==5, 'Capsule scope')
require(spec['sequential_stages']==['physical:compile','physical:replay','physical:audit-group00','forced:compile','forced:replay','forced:audit-group00'], 'Six exact planned stages')
require(spec['limits']==LIMITS, 'Limits')
require(spec['historical_control_state']['fresh_current_runtime_or_library_preflight'] is False, 'Historical preflight separation')
require(set(spec['capsules'])=={'physical','forced'}, 'Exactly two targets')
for key in ['original103_input','original154_dependency','original155_input','source_closure_review']:
 item=dep[key];pin(item['path'],item['sha256'])
prior103={x['module']:x for x in read(dep['original103_input']['path'])['imports']}
prior154={x['module']:x for x in read(dep['original154_dependency']['path'])['accepted_imports']}
prior155={x['module']:x for x in read(dep['original155_input']['path'])['imports']}
approved={x['module']:x['source_sha256'] for x in read(dep['source_closure_review']['path'])['dependency_closure']['accepted_project_sources']}
actual={x['module']:x for x in dep['accepted_imports']}
require((len(prior103),len(prior154),len(prior155),len(approved),len(actual))==(103,154,155,112,113), 'Dependency counts')
for name,source_sha in approved.items():
 expected=prior103.get(name) or prior154[name]
 require(actual[name]['source_sha256']==source_sha, 'Prior source closure: '+name)
 require(all(actual[name][k]==expected[k] for k in ['source_sha256','object_sha256','imports']), 'Prior pair identity: '+name)
 if name in prior155:
  require(all(actual[name][k]==prior155[name][k] for k in ['source_sha256','object_sha256','imports']), 'Cross-manifest pair identity: '+name)

certificate=dep['accepted_certificate']
require(certificate['module']=='P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion', 'Only actual certificate admitted')
require(certificate['permanent_commit']=='41e3e67fadd0669251b840f6ae17c0d42856887f', 'Published accepted intake')
require(set(actual)==set(approved)|{certificate['module']}, 'Exact 112 plus one accepted closure')
receipt_pins={
 'intake':'96591d107b49d995945f896f29bd8c5daaf57dc2085b149fe1c9470c4732088f',
 'acceptance':'cad0342ac12a6798a48d74f6f826e0d7d80d0c54cdf23464668adba60a7f411d',
 'root_review':'ea8f136ed474bc413a6dcb88b0aa5b2237805fad6b686d84d163b4ac17f72e01',
 'protocol_review':'f0c12710c7090594e367d28c8edf419206885ed04cea860b8070bf809acd0649',
 'protocol_validator':'e43bc8d5485f61f9ea9362565c8feed59066636e7ddcdeeee69c4d28a5817363'}
receipts={}
for k,h in receipt_pins.items():
 item=certificate[k];require(item['sha256']==h,'Known acceptance pin')
 pin(item['path'],h)
 if k!='protocol_validator':receipts[k]=read(item['path'])
require(receipts['intake']['status']=='PASS_PRIOR_ACCEPTED_MODULE', 'Actual intake status')
require(receipts['acceptance']['status']=='FULL_GATE_PASS' and receipts['acceptance']['accepted_stage_count']==13 and len(receipts['acceptance']['endpoints'])==31, 'Actual full13/31 acceptance')
require(receipts['root_review']['status']=='PASS_ACTUAL_RECEIPT_SOURCE_OBJECT_AND31_AUDIT_BINDING', 'Actual root review')
require(receipts['protocol_review']['status']=='PASS_ACTUAL_PROTOCOL_CROSSCHECK', 'Actual protocol review')
for r in receipts.values():
 require(r['source_sha256']==certificate['source_sha256']=='a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d','Accepted source')
 require(r['object_sha256']==certificate['object_sha256']=='d14fddbb7ae49d35f03bdd6eafc824e8d56649a69f78b4f842ea0085491c1d5c','Accepted object')
for k in ['root_review','protocol_review']:
 require(receipts[k]['acceptance_sha256']==receipt_pins['acceptance'],'Review acceptance binding')
pin(certificate['source']['path'],certificate['source_sha256'])
certificate_imports=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',Path(certificate['source']['path']).read_text(),re.M)
require(actual[certificate['module']]['imports']==certificate_imports,'Accepted actual source imports')
acceptance_file_map={x['path']:x for x in dep['acceptance_files']}
require(len(acceptance_file_map)==len(dep['acceptance_files']), 'Acceptance paths unique')
artifact_path=Path(certificate['acceptance']['path']).parents[1]/'artifact_manifest.json'
artifact=read(artifact_path)
require(len(artifact['files'])==242,'Complete original artifact inventory')
snapshot=artifact_path.parent
for x in artifact['files']:
 y=acceptance_file_map[str(snapshot/x['snapshot'])]
 require(y['sha256']==x['sha256'] and y['bytes']==x['bytes'],'Complete preserved evidence mapping')

results=[]
for key in ['physical','forced']:
 directory=BASE/key
 gate=directory/'gate.py';pin(gate,EXPECTED[key])
 text=gate.read_text();new=funcs(text)
 require(sorted(n for n in old if n in new and old[n]!=new[n])==CHANGED,'Only seven binding functions changed')
 require(sorted(set(new)-set(old))==['verify_certificate'],'Only certificate validator added')
 require(sorted(set(old)-set(new))==['verify_failed_assembly'],'Only obsolete source verifier removed')
 for n in CRITICAL: require(new[n]==old[n],'Execution function changed: '+n)
 require(new['configuration']==old['configuration'].replace('== 103','== 113').replace('exactly103','exactly113'),'Configuration count-only delta')
 require(new['input_snapshot']==old['input_snapshot'].replace("'input_pair_count': 103","'input_pair_count': 113"),'Snapshot count-only delta')
 require(new['prepare']==old['prepare'].replace('input_pair_count=103, accepted_old_import_count=103','input_pair_count=113, accepted_old_import_count=113').replace('depth2 target only','one reviewed consumer target only'),'Prepare count/description-only delta')
 request=read(directory/'review_request.json')
 for name in ['critical_functions_byte_identical','changed_functions']:
  require(request[name]==(CRITICAL if name.startswith('critical') else CHANGED),'Requested delta inventory')
 module_spec=importlib.util.spec_from_file_location('independent_future5_'+key,gate)
 g=importlib.util.module_from_spec(module_spec);module_spec.loader.exec_module(g)
 g.run_stage=blocked;g.run_requested=blocked
 identities=g.review_identities()
 require(identities==request['identities'],'Current exact review identities')
 for p,h in [(g.INPUT,g.INPUT_SHA),(g.ASSEMBLY,g.ASSEMBLY_SHA),(g.ENDPOINTS,g.ENDPOINTS_SHA),(g.DEPENDENCIES,g.DEPENDENCIES_SHA),(g.SPEC,g.SPEC_SHA)]:pin(p,h)
 require(g.LIMITS==LIMITS and g.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and g.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','Runtime and limits unchanged')
 config=read(g.INPUT);assembly=read(g.ASSEMBLY)
 require(g.verify_assembly(assembly)['status']=='EXACT_REVIEWED_SOURCE_AND_TYPED_AUDITS','Actual source-only assembly validation')
 require(g.audit_text(g.MODULE,assembly['endpoints'])==Path(assembly['typed_audit']['path']).read_text(),'Exact typed audit source')
 stages=g.stage_specs(config)
 require([x[0] for x in stages]==['compile','replay','audit-group00'],'Only three target stages')
 require(stages[0][1]==stages[2][1]==assembly['endpoints'] and stages[1][1]==[],'Exact compile/imported endpoint binding')
 require(len(assembly['endpoints'])==(2 if key=='physical' else 3),'Target endpoint count')
 require(not Path(config['target']['object']).exists(),'No current new native object')
 require(len(config['imports'])==113 and len({x['module'] for x in config['imports']})==113,'Sole113 pair inventory')
 for x in config['imports']:
  e=actual[x['module']]
  require(all(x[k]==e[k] for k in ['source_sha256','object_sha256','imports']),'Input pair differs')
  for suffix,field in [('.lean','source'),('.olean','object')]:
   require(x[field]==str(g.OVERLAY/g.relative(x['module'],suffix)),'Sole overlay path')
 reached=set();todo=config['target']['module'] and spec['capsules'][key]['imports'][:]
 while todo:
  name=todo.pop()
  if not name.startswith('P196.') or name in reached:continue
  require(name in actual,'Unaccepted imported module')
  reached.add(name);todo.extend(actual[name]['imports'])
 require(reached==set(actual),'Exact transitive project closure')
 require(config['target']['module'] not in reached,'Target is not admitted as an old dependency')
 wrong=copy.deepcopy(assembly);wrong['endpoints']=wrong['endpoints'][:-1]
 rejected=False
 try:g.verify_assembly(wrong)
 except g.GateError:rejected=True
 require(rejected,'Endpoint inventory tamper must block')
 review={
  'schema':'p196-future5-v2-independent-controller-source-binding-review-v1',
  'status':'PASS','reviewer':'/root/fullwidth_boundary/hosted_artifact_inventory',
  **identities,'native_processes_launched':0,'review_scope':'SOURCE_BINDINGS_AND_PRESERVED_ACCEPTANCE_METADATA_ONLY',
  'checks':{'only_seven_binding_functions_changed':True,'one_certificate_validator_added':True,
   'obsolete_failed_source_verifier_removed':True,'all_22_critical_functions_byte_identical':True,
   'configuration_input_snapshot_prepare_only_count_and_description_changes':True,
   'exact_113_prior_accepted_pair_identities_and_transitive_closure':True,
   'actual_41e3_source_object_and_13_stage_31_endpoint_receipts_pinned':True,
   'all_242_original_artifact_files_in_required_acceptance_inventory':True,
   'actual_source_and_explicit_type_audit_validation_passed':True,
   'exact_three_target_stages':True,'wrong_endpoint_inventory_rejected':True,
   'new_target_object_absent':True},
  'typed_endpoint_count':len(assembly['endpoints']),
  'source_status':'UNCOMPILED_NATIVE_PENDING',
  'current_runtime_or_library_materialization_verified':False,
  'full_prepare_executed':False,'actual_certificate_validator_reexecuted':False,
  'limitations':['This review validates frozen code and current small metadata. It does not claim fresh restoration of runtime, accepted libraries or the full actual artifact.',
   'The unchanged execution gate still requires every pinned prior acceptance file, the official read-only actual protocol validator, regular exact import pairs, runtime pins, independent review and an explicit slot receipt before native stages.',
   'Cross-capsule host orchestration is outside this controller delta review; the six-stage host route requires its own review.'],
  'review_program_sha256':sha(__file__),'defects':[]}
 require(not native_attempts,'No native process attempted')
 encoded=(json.dumps(review,indent=2,sort_keys=True)+'\n').encode()
 out=directory/'delta_review.json'
 if out.exists():require(out.read_bytes()==encoded,'Do not replace a different independent review')
 else:out.write_bytes(encoded)
 results.append({'capsule':key,'review':pin(out),'controller_sha256':EXPECTED[key],'status':'PASS_SOURCE_BINDINGS_ONLY'})
print(json.dumps({'results':results,'native_processes_attempted':len(native_attempts),'program':pin(__file__)},indent=2))
