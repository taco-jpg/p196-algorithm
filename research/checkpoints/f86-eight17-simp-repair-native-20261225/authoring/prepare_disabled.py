#!/usr/bin/env python3
"""Data-only author preparation; no project helper, controller, Lean or provider execution."""
from pathlib import Path
import ast,copy,hashlib,json,os,re
BASE=Path('/home/agent/cap_eight17_recursion_diagnostic_gate_0001')
OLD=Path('/home/agent/root_eight17_retry1_original_51875381058/original/r64-eight17-bootstrap')
SOURCE=Path('/home/agent/cap_eight17_recursion_diagnostic_source_0001/packet')
FAILURE=Path('/home/agent/cap_eight17_retry1_failure_intake_0001/packet')
PACKET=BASE/'packet'
META=json.loads((BASE/'BUILD_INPUTS.json').read_text())
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
SHORT=MODULE.rsplit('.',1)[1]
J=lambda x:(json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
H=lambda x:hashlib.sha256(x).hexdigest()
G=lambda x:hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
def bind(x):
 return {'bytes':len(x),'sha256':H(x),'git_blob_sha1':G(x),'mode':'100644'}
def allfiles(root):
 out={}
 for p in root.rglob('*'):
  if p.is_file():
   assert not p.is_symlink(),p
   out[p.relative_to(root).as_posix()]=p.read_bytes()
 return out
def fn(text,name):
 n=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
 return '\n'.join(text.splitlines()[n.lineno-1:n.end_lineno])
def jsondiff(a,b,path=()):
 if isinstance(a,dict) and isinstance(b,dict):
  out=[]
  for k in sorted(set(a)|set(b)):
   if k not in a:out.append({'path':list(path+(k,)),'before_present':False,'after_present':True,'after':b[k]})
   elif k not in b:out.append({'path':list(path+(k,)),'before_present':True,'before':a[k],'after_present':False})
   else:out.extend(jsondiff(a[k],b[k],path+(k,)))
  return out
 return [] if a==b else [{'path':list(path),'before_present':True,'before':a,'after_present':True,'after':b}]
def jsonapply(value,changes,reverse=False):
 value=copy.deepcopy(value)
 for r in (list(reversed(changes)) if reverse else changes):
  p=value
  for k in r['path'][:-1]:p=p[k]
  old,new=('after','before') if reverse else ('before','after')
  key=r['path'][-1]
  assert (key in p)==r[old+'_present']
  if r[old+'_present']:assert p[key]==r[old]
  if r[new+'_present']:p[key]=copy.deepcopy(r[new])
  else:del p[key]
 return value
def atomic(path,body):
 path.parent.mkdir(parents=True,exist_ok=True)
 temp=path.with_name(path.name+'.author-tmp')
 temp.write_bytes(body);os.chmod(temp,0o644);os.replace(temp,path)

old=allfiles(OLD);assert len(old)==771
for r in META['baseline_rows']:
 assert r['mode']=='100644' and r['type']=='blob'
 assert G(old[r['path']])==r['sha'] and len(old[r['path']])==r['size']
files=dict(old)
for prefix,path in [('recursion_diagnostic_source',SOURCE),('failure_retry1',FAILURE)]:
 for n,b in allfiles(path).items():
  assert prefix+'/'+n not in files
  files[prefix+'/'+n]=b
reviewfiles=allfiles(Path(META['source_review_local']))
assert set(reviewfiles)=={r['path'] for r in META['source_review_git_files']}
for r in META['source_review_git_files']:
 b=reviewfiles[r['path']]
 assert len(b)==r['bytes'] and G(b)==r['git_blob_sha1']
 files['recursion_source_review/'+r['path']]=b
for n,b in META['updates'].items():files[n]=b.encode()
authority=META['source_authority']
review=json.loads(reviewfiles['INDEPENDENT_SOURCE_REVIEW.json'])
assert files[authority['file']]==reviewfiles['INDEPENDENT_SOURCE_REVIEW.json']
assert H(files[authority['file']])==authority['sha256']
assert len(files[authority['file']])==authority['bytes']==9679
assert review['schema']==1 and review['status']=='PASS_UNCOMPILED'
assert review['candidate']['commit']==META['source_candidate']['commit']
source=files['sources/'+SHORT+'.lean.txt']
audit=files['audits/'+SHORT+'.lean.txt']
assert H(source)==review['source']['sha256'] and len(source)==review['source']['bytes']==30380
assert H(audit)==review['audit']['sha256'] and len(audit)==review['audit']['bytes']==1775
assert review['original_public_binders']==17 and review['original_telescope_premises']==14
assert review['exact_source_scope']=={'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1}
assert review['static_verification']['check_count']==266 and review['static_verification']['all_pass'] is True
assert review['option_delta']=={'before':100000,'after':1024,'proof_bodies_changed':0,'complete_inverse':True}
assert review['accepted_input_review']['all42_original_records_unchanged'] is True
assert review['accepted_input_review']['no_pending_dependency'] is True
assert review['limitations']['native_or_checker_invocations']==0
assert review['limitations']['full_new_module_native_acceptance'] is False
assert review['limitations']['exclusion_of_Q9_3'] is False
assert source.replace(b'set_option maxRecDepth 1024\n',b'set_option maxRecDepth 100000\n')==old['sources/'+SHORT+'.lean.txt']
assert audit==old['audits/'+SHORT+'.lean.txt']
controller=files['run_gate.py'].decode();oldcode=old['run_gate.py'].decode()
ast.parse(controller)
for n in ('runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py'):
 assert files[n]==old[n];ast.parse(files[n].decode())
old_functions={n.name:fn(oldcode,n.name) for n in ast.parse(oldcode).body if isinstance(n,ast.FunctionDef)}
new_functions={n.name:fn(controller,n.name) for n in ast.parse(controller).body if isinstance(n,ast.FunctionDef)}
assert old_functions.keys()==new_functions.keys()
assert all(new_functions[n]==b for n,b in old_functions.items() if n!='preflight')
assert controller[controller.index('def main():'):]==oldcode[oldcode.index('def main():'):]
native=controller[controller.index('        def stage('):controller.index('        need(len(record["targets"])')]
assert len(native.encode())==3921 and H(native.encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'
for delta_file in ('CONTROLLER_DELTA.json','WORKFLOW_DELTA.json'):
 d=json.loads(files[delta_file]);field='run_gate.py' if delta_file=='CONTROLLER_DELTA.json' else 'WORKFLOW.yml'
 current=old[field].decode()
 for g in d['groups']:
  before=g.get('before',g.get('old'));after=g.get('after',g.get('new'))
  assert current.count(before)==g['occurrences']
  current=current.replace(before,after)
 assert current.encode()==files[field]
 for g in reversed(d['groups']):
  before=g.get('before',g.get('old'));after=g.get('after',g.get('new'))
  assert current.count(after)==g['occurrences']
  current=current.replace(after,before)
 assert current.encode()==old[field]
pins=json.loads(old['gate_pins.json'])
pins.update(enabled=False,activation_blockers=['PENDING_GENUINE_INDEPENDENT_CURRENT_CONTROL_REVIEW','PENDING_ROOT_LIVE_FENCE_ROUTE_AND_ENABLED_PREFLIGHT'],
 native_task_fence=3,proposed_branch=META['route'],proposed_workflow=META['workflow'],
 current_source_commit=META['source_candidate']['commit'],source_authorities={MODULE:authority})
pins['targets'][0]['source_sha256']=H(source);pins['targets'][0]['source_bytes']=len(source)
pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':H(files['INDEPENDENT_CONTROL_REVIEW.json'])}
assert pins['closure']=={'file':'accepted_imports.json','sha256':H(files['accepted_imports.json']),'expected_import_count':42}
assert set(pins['control_review'])=={'file','sha256'}
oldconfig={k:v for k,v in json.loads(old['gate_pins.json']).items() if k!='files'}
newconfig={k:v for k,v in pins.items() if k!='files'}
changes=jsondiff(oldconfig,newconfig)
assert jsonapply(oldconfig,changes)==newconfig
assert jsonapply(newconfig,changes,True)==oldconfig
files['CONFIG_DELTA.json']=J({'schema':1,'baseline_commit':META['baseline_commit'],
 'baseline_file':'prior/retry1/gate_pins.json','changes':changes,
 'exact_forward':True,'exact_inverse':True,
 'files_map_rule':'Current map covers every complete body except gate_pins.json. The preserved whole original pins provide its exact inverse.',
 'control_descriptor_keys':['file','sha256']})
proj=json.loads(old['ORIGINAL_BYTE_PROJECTION.json'])
proj.update(workflow_sha256=H(files['WORKFLOW.yml']),new_source=bind(source),scope='CURRENT_EIGHT17_RECURSION_DIAGNOSTIC_ORIGINAL_BYTE_PROJECTION')
files['ORIGINAL_BYTE_PROJECTION.json']=J(proj)
files['CODE_REUSE.json']=J({'schema':1,'baseline_commit':META['baseline_commit'],
 'baseline_packet':META['baseline_packet_root'],'source_parent':META['source_candidate']['commit'],
 'native_body':bind(native.encode()),'full_main_suffix':bind(controller[controller.index('def main():'):].encode()),
 'unchanged_functions':{n:bind(b.encode()) for n,b in new_functions.items() if n!='preflight'},
 'helpers':{n:bind(files[n]) for n in ('runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py')},
 'accepted42_manifest':bind(files['accepted_imports.json']),'runtime_manifest':bind(files['runtime_manifest.json']),
 'all_original_authority_and_restoration_bytes_unchanged':True,'all_native_and_failure_preservation_bytes_unchanged':True,
 'native_or_helper_execution':False})
# PART2

# All paths are declared before computing the non-recursive metadata maps.
files['authoring/prepare_disabled.py']=Path(__file__).read_bytes()
files['authoring/BUILD_INPUTS.json']=(BASE/'BUILD_INPUTS.json').read_bytes()
recursive_names={'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json',
 'BASELINE_PRESERVATION.json','AUTHOR_STATIC_CHECKS.json','METADATA_DELTA.json','PACKAGE.json'}
for n in recursive_names:files[n]=b'{}\n'
overwritten=sorted(n for n,b in old.items() if files.get(n)!=b)
for n in overwritten:
 prior='prior/retry1/'+n
 assert prior not in old,prior
 files[prior]=old[n]
preserved=[]
for n,b in sorted(old.items()):
 dest='prior/retry1/'+n if n in overwritten else n
 assert files[dest]==b
 preserved.append({'original_path':n,'preserved_path':dest,**bind(b)})
files['BASELINE_PRESERVATION.json']=J({'schema':1,
 'baseline_commit':META['baseline_commit'],'baseline_packet_root':META['baseline_packet_root'],
 'baseline_packet_tree':META['baseline_packet_tree'],'body_count':len(preserved),
 'rows':preserved,'overwritten_count':len(overwritten),
 'all_originals_exact':True,'no_deletions':True,
 'failure_custody_commit':META['failure']['commit'],
 'original_failure_state':'No accepted object; no replay or imported audit; declaration unknown.'})
metadata_changes={}
for n in overwritten:
 if n.endswith('.json') and n not in recursive_names and n!='CONFIG_DELTA.json':
  a,b=json.loads(old[n]),json.loads(files[n]);ops=jsondiff(a,b)
  assert jsonapply(a,ops)==b and jsonapply(b,ops,True)==a
  metadata_changes[n]=ops
files['METADATA_DELTA.json']=J({'schema':1,'baseline_commit':META['baseline_commit'],
 'preserved_originals':{n:{'file':'prior/retry1/'+n,**bind(old[n])} for n in overwritten},
 'json_changes':metadata_changes,
 'controller_inverse':'CONTROLLER_DELTA.json','workflow_inverse':'WORKFLOW_DELTA.json',
 'config_nonfiles_inverse':'CONFIG_DELTA.json',
 'source_inverse':'recursion_diagnostic_source/EXACT_SOURCE_DELTA.json',
 'whole_body_inverse':'For each preserved_originals entry restore its exact complete prior/retry1 bytes. All untouched original paths already equal the native baseline.',
 'recursive_binding_metadata':'Regenerated finite maps exclude their own bytes and the mutable control review as stated in each map. Whole original metadata bytes remain under prior/retry1.',
 'current_inventory_file_count':len(files),'native_scope_or_resource_change':False})
checks=[]
def check(label,test):
 assert test,label
 checks.append({'check':label,'pass':True})
for r in META['baseline_rows']:
 b=old[r['path']]
 check('original-native-body:'+r['path'],len(b)==r['size'] and G(b)==r['sha'] and r['mode']=='100644')
for r in preserved:
 check('preserved-original:'+r['original_path'],files[r['preserved_path']]==old[r['original_path']])
for prefix,path,expected in [('failure_retry1',FAILURE,27),('recursion_diagnostic_source',SOURCE,29)]:
 incoming=allfiles(path);check(prefix+':complete-count',len(incoming)==expected)
 for n,b in incoming.items():check(prefix+':'+n,files[prefix+'/'+n]==b)
for r in META['source_review_git_files']:
 b=files['recursion_source_review/'+r['path']]
 check('genuine-root-review:'+r['path'],len(b)==r['bytes'] and G(b)==r['git_blob_sha1'])
for n in old_functions:
 if n!='preflight':check('unchanged-function:'+n,new_functions[n]==old_functions[n])
for n in ('accepted_imports.json','runtime_manifest.json','EXACT_SOURCE_CLOSURE.json','ENDPOINTS.json',
 'ACCEPTED42_HANDOFF.json','BASELINE_CONTRACT.json',
 'runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py'):
 check('unchanged-authority:'+n,files[n]==old[n])
check('exact-option-only-source-inverse',source.replace(b'set_option maxRecDepth 1024\n',b'set_option maxRecDepth 100000\n')==old['sources/'+SHORT+'.lean.txt'])
check('full-audit-exact',audit==old['audits/'+SHORT+'.lean.txt'])
check('source-review-alias-exact',files[authority['file']]==files['recursion_source_review/INDEPENDENT_SOURCE_REVIEW.json'])
check('actual-current-source-review-fields',review['static_verification']['check_count']==266 and review['static_verification']['whole_git_bodies']==29 and review['static_verification']['actual_git_mode_blob_size_rows']==29 and review['static_verification']['exact_added_files']==29)
check('actual-42-source-records',len(json.loads(files['accepted_imports.json'])['imports'])==42)
check('current42-review-contract',review['exact_source_scope']=={'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1} and review['accepted_input_review']['all42_original_records_unchanged'] and review['accepted_input_review']['no_pending_dependency'])
endpoint=json.loads(files['ENDPOINTS.json'])['endpoints'][0]
literal=source.decode().split('theorem '+endpoint['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0]
auditliteral=audit.decode().split('\nexample',1)[1].split(' :=',1)[0]
check('full-literal-type',literal==auditliteral==endpoint['literal_type']==review['literal_full_type'])
check('original17-14',endpoint['original_binders']==17 and endpoint['original_premises']==14)
check('Q9-three-retained',review['limitations']['exclusion_of_Q9_3'] is False)
check('original-unlocalized-failure',json.loads(files['SCOPE.json'])['latest_failed_original']['faulting_theorem'] is None)
check('native-stage-exact',len(native.encode())==3921 and H(native.encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
check('complete-main-suffix-exact',controller[controller.index('def main():'):]==oldcode[oldcode.index('def main():'):])
check('root-failure-propagates','if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in controller)
check('runtime-failure-propagates','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in controller)
check('mode-failure-propagates','if result["mode_failures"]:\n            result["status"] = "failed"' in controller)
claim=json.loads(files['ACTUAL_NATIVE_CLAIM.json'])['task']
check('exact-genuine-f3-snapshot',claim==META['current_task'] and claim['fence']==pins['native_task_fence']==3)
check('claim-issuance-duration',claim['expiresAt']-claim['updatedAt']==900000)
check('positive-fence-equality-guard','and claim["fence"] == pins.get("native_task_fence")' in controller and 'type(claim.get("fence")) is int and claim["fence"] > 0' in controller)
check('disabled-state',pins['enabled'] is False and len(pins['activation_blockers'])==2)
pending=json.loads(files['INDEPENDENT_CONTROL_REVIEW.json'])
check('honest-pending-current-review',pending['status']!='PASS_EIGHT17_42_SOURCE_CONTROL_REVIEW_INACTIVE')
check('exact-two-field-review-descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':H(files['INDEPENDENT_CONTROL_REVIEW.json'])})
check('exact-operative-closure',pins['closure']=={'file':'accepted_imports.json','sha256':H(files['accepted_imports.json']),'expected_import_count':42})
requirements=json.loads(files['CONTROL_REVIEW_REQUIREMENTS.json'])
check('exact-approved-code-hashes',requirements['approved_code_sha256']=={n:H(files[n]) for n in requirements['approved_code_sha256']})
check('exact-approved-workflow-hash',requirements['approved_workflow_sha256']==H(files['WORKFLOW.yml']))
check('exact-input-handoff-hash',requirements['approved_input_handoff_sha256']==H(files['ACCEPTED42_HANDOFF.json']))
check('source-review-authority-in-pins',pins['source_authorities']==requirements['genuine_source_authorities'])
check('same-scope-resources',pins['new_scope']==requirements['approved_scope']==json.loads(old['gate_pins.json'])['new_scope'] and pins['limits']==requirements['approved_limits']==json.loads(old['gate_pins.json'])['limits'])
check('workflow-outer90','timeout-minutes: 90' in files['WORKFLOW.yml'].decode())
check('sealed-nine-member-projection',proj['members']==9 and proj['sealed_before_projection'] and 'bootstrap.log' in proj['contents'])
check('fresh-route-bound',pins['proposed_branch']==META['route'] and pins['proposed_workflow']==META['workflow'] and META['route'] in files['WORKFLOW.yml'].decode())
check('source-projection-bound',proj['new_source']==bind(source) and proj['new_audit']==bind(audit))
check('controller-genuine-review-schema', 'source_review["static_verification"]["check_count"] == 266' in controller and 'source_review["option_delta"] ==' in controller)
check('no-old381-current-review-guard','source_review["static_verification"]["checks"] == 381' not in controller)
check('controller-four-groups',len(json.loads(files['CONTROLLER_DELTA.json'])['groups'])==4)
check('workflow-three-groups',len(json.loads(files['WORKFLOW_DELTA.json'])['groups'])==3)
for n in overwritten:check('whole-original-inverse:'+n,files['prior/retry1/'+n]==old[n])
files['AUTHOR_STATIC_CHECKS.json']=J({'schema':1,'status':'AUTHOR_STATIC_CHECKS_PASS_NOT_INDEPENDENT_CONTROL_APPROVAL',
 'check_count':len(checks),'all_pass':True,'checks':checks,'packet_files':len(files),
 'controller_AST_parse_only':True,'helper_AST_parse_only':True,
 'controller_import_or_invocation':False,'helper_invocation':False,'native_execution':False,
 'model_evaluation':False,'provider_acquisition':False,'original_artifact_acquisition':False,
 'ref_mutation':False,'source_review_commit':META['source_review_commit'],'current_control_review':'PENDING'})
files['PACKAGE.json']=J({'schema':1,'status':'COMPLETE_DISABLED_EIGHT17_RECURSION_DIAGNOSTIC_NATIVE_PREPARATION',
 'packet_root':META['new_packet_root'],'sole_parent':META['source_candidate']['commit'],
 'scope':pins['new_scope'],'target':MODULE,'source_candidate':META['source_candidate'],
 'source_review':{'commit':META['source_review_commit'],'root':META['source_review_root'],'body':authority},
 'original_activation':META['baseline_commit'],'original_failure':META['failure'],
 'original_bodies':len(old),'original_overwritten_bodies_preserved':len(overwritten),
 'current_source_packet_bodies':29,'current_source_review_bodies':4,'original_failure_bodies':27,
 'native_acceptance':False,'independent_control_approval':None,
 'Q9_3_excluded':False,'faulting_original_theorem':None,'runtime_improvement_observed':False,
 'current_claim':claim,'current_claim_semantics':'Frozen genuine issuance; root checks live ownership and renewal at activation.',
 'total_packet_files':len(files),'current_pin_count':len(files)-1,
 'independent_immutable_approval_count':len(files)-2,
 'author_actions':{'data_only_AST_and_hashes':True,'controller':0,'helper':0,'Lean':0,'checker':0,'model':0,'provider':0,'artifact_acquisition':0,'ref':0},
 'recursion_option':{'before':100000,'after':1024,'mathematical_proof_bodies_changed':0,'native_resource_limits_changed':False},
 'source_diagnostic_localization_guaranteed':False})
manifest_ex={'gate_pins.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json','INDEPENDENT_CONTROL_REVIEW.json'}
files['SOURCE_MANIFEST.json']=J({'schema':1,'excluded_recursive_and_mutable_metadata':sorted(manifest_ex),
 'file_count':len(files)-len(manifest_ex),'files':{n:bind(b) for n,b in sorted(files.items()) if n not in manifest_ex}})
body_ex={'gate_pins.json','BODY_BINDINGS.json','INDEPENDENT_CONTROL_REVIEW.json'}
files['BODY_BINDINGS.json']=J({'schema':1,'excluded_recursive_and_mutable_metadata':sorted(body_ex),
 'file_count':len(files)-len(body_ex),'files':{n:bind(b) for n,b in sorted(files.items()) if n not in body_ex}})
pins['files']={n:H(b) for n,b in sorted(files.items()) if n!='gate_pins.json'}
files['gate_pins.json']=J(pins)
assert len(pins['files'])==len(files)-1
assert len({n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})==len(files)-2
for n,h in pins['files'].items():assert H(files[n])==h
for n in ('SOURCE_MANIFEST.json','BODY_BINDINGS.json'):
 m=json.loads(files[n]);assert len(m['files'])==m['file_count']
 for p,binding in m['files'].items():assert bind(files[p])==binding
assert json.loads(files['PACKAGE.json'])['total_packet_files']==len(files)
for n,b in files.items():atomic(PACKET/n,b)
actual=allfiles(PACKET);assert set(actual)==set(files),(sorted(set(actual)-set(files)),sorted(set(files)-set(actual)))
for n,b in files.items():
 assert actual[n]==b and (PACKET/n).stat().st_mode&0o777==0o644,n
rows={n:bind(b) for n,b in sorted(files.items())}
atomic(BASE/'CURRENT_FULL_BODY_BINDINGS.json',J({'schema':1,'root':META['new_packet_root'],'files':rows,'count':len(rows),'bytes':sum(len(b) for b in files.values())}))
result={'schema':1,'status':'AUTHOR_PREPARATION_COMPLETE_DISABLED',
 'local_packet':str(PACKET),'packet_root':META['new_packet_root'],'sole_parent':META['source_candidate']['commit'],
 'files':len(files),'total_bytes':sum(len(b) for b in files.values()),
 'pin_count':len(pins['files']),'immutable_approval_count':len(files)-2,
 'original_bodies':771,'overwritten_originals':len(overwritten),'preserved_original_paths':overwritten,
 'source_packet_bodies':29,'source_review_bodies':4,'failure_bodies':27,
 'controller_groups':4,'workflow_groups':3,'config_groups':len(changes),'metadata_json_groups':len(metadata_changes),
 'check_count':len(checks),'data_only_AST':True,'no_native_or_helper_execution':True,
 'bindings':{n:bind(files[n]) for n in ('run_gate.py','WORKFLOW.yml','gate_pins.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','CONTROL_REVIEW_REQUIREMENTS.json','AUTHOR_STATIC_CHECKS.json','PACKAGE.json')},
 'whole_body_map':bind((BASE/'CURRENT_FULL_BODY_BINDINGS.json').read_bytes())}
atomic(BASE/'AUTHOR_RESULT.json',J(result))
print(json.dumps(result,indent=2))

