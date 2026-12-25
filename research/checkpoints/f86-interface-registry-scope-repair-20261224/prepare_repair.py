from pathlib import Path
import json,hashlib,difflib
B=Path('/tmp/f86_interfaces_activation_0001/candidate_tree_v2')
O=Path('/tmp/f86_interface_registry_scope_repair_0001')
R='research/checkpoints/f86-interface-registry-scope-repair-20261224'
def sha(b):return hashlib.sha256(b).hexdigest()
def put(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
def js(n,v):put(n,(json.dumps(v,indent=2,sort_keys=True)+'\n').encode())
rp='lean/registry.d/Full684QuadZeroColorPeriod.json'
orig=(B/rp).read_bytes()
assert sha(orig)=='ad7a17d9d358eb0c60175de51952ce9b8d665d5fe4f7ff30b64c41e21cce1043'
scope='Source-only conditional arbitrary-period head forcing for zero-color certificates. Certificate checks remain explicit; no numerical certificate or cap exclusion is asserted.'
needle='    "title": "Conditional arbitrary-period head forcing for zero-color certificates",\n'
assert orig.decode().count(needle)==1
new=orig.decode().replace(needle,needle+'    "scope": '+json.dumps(scope)+',\n',1).encode()
j=json.loads(new);oldj=json.loads(orig)
assert 'scope' not in oldj['Full684QuadZeroColorPeriod']
inverse=json.loads(new);assert inverse['Full684QuadZeroColorPeriod'].pop('scope')==scope
assert inverse==oldj
assert new.replace(('    "scope": '+json.dumps(scope)+',\n').encode(),b'',1)==orig
put('registries/Full684QuadZeroColorPeriod.json',new)
put('prior/Full684QuadZeroColorPeriod.original.json',orig)
ap=B/'research/checkpoints/f86-interfaces-activation-20261224/ACTIVATION.json'
act=json.loads(ap.read_bytes())
profraw=(B/act['profile']['path']).read_bytes()
assert sha(profraw)=='5ee2553f27b7dfc726a3e33cb85e6d68da98fde97df46010d773968cd5c24fdf'
prof=json.loads(profraw);newprof=json.loads(profraw)
hits=0
for row in newprof['registries']:
 if row['path']==rp:
  hits+=1;row.update(bytes=len(new),sha256=sha(new))
  row['preserved_source']={'path':R+'/registries/Full684QuadZeroColorPeriod.json','sha256':sha(new),'bytes':len(new)}
assert hits==1
check=json.loads(json.dumps(newprof))
for i,row in enumerate(check['registries']):
 if row['path']==rp:check['registries'][i]=prof['registries'][i]
assert check==prof
newprofraw=(json.dumps(newprof,indent=2)+'\n').encode()
put('profiles/interfaces.json',newprofraw)
put('prior/interfaces.original_99136.json',profraw)
put('REGISTRY_DELTA.patch',''.join(difflib.unified_diff(orig.decode().splitlines(True),new.decode().splitlines(True),fromfile=rp+'@019642',tofile=rp+'@scope-repair')).encode())
own={m:row['sha256'] for m,row in prof['source_modules'].items()}
for m,row in prof['source_modules'].items():
 b=(B/row['path']).read_bytes();assert sha(b)==row['sha256'] and len(b)==row['bytes']
for n in ['FAILURE.json','processes/catalog_write/output.log','processes/catalog_write/exit_receipt.json']:
 p=Path('/tmp/f86_interfaces_actual_51688230965/exact_members')/n
 put('actual_failure/'+n,p.read_bytes())
js('REPAIR_SCOPE.json',{'status':'SOURCE_NEUTRAL_METADATA_REPAIR_NOT_EXECUTED','failed_bootstrap':'0196427366807a3a06dd3833a55761ba592832ca','failed_run':51688230965,'failed_job':159779994554,'actual_error':"KeyError: 'scope'",'actual_location':'tools/research_catalog.py:584','canonical_registry':rp,'original_registry_sha256':sha(orig),'repaired_registry_sha256':sha(new),'repaired_registry_bytes':len(new),'registry_change':'Exactly one scope string added. Removing its exact line restores the original bytes.','registry_project_identity_modules_endpoints_unchanged':True,'source_modules_unchanged':own,'module_count':4,'endpoint_count':11,'profile_change':'Only the changed registry hash/size and preserved-source locator are replaced. All other profile fields compare structurally equal.','original_profile_sha256':sha(profraw),'repaired_profile_sha256':sha(newprofraw),'repaired_profile_bytes':len(newprofraw),'pilot_profile_9ad34_unchanged':True,'derived_physical_profile_unchanged':True,'runtime_or_policy_changed':False,'Lean_executed':False,'official_verifier_executed':False,'workflow_or_ref_activated':False,'P196_resolved':False})
put('README.md',b'# Interface registry scope metadata repair\n\nThe actual interface run stopped during catalog generation with a missing scope key.\nThis packet adds that one field to Full684QuadZeroColorPeriod.\nThe four Lean source bodies, four modules, eleven endpoints, verifier and runtime are unchanged.\nThe interface profile changes only the registry byte pins and preserved-source locator.\nThe original registry, original profile and actual error receipts are retained.\nNo Lean compilation, official replay, numerical query or workflow has run from this repair.\nThe original pilot profile remains unchanged and unactivated.\n')
rows={}
for p in sorted(O.rglob('*')):
 if p.is_file():b=p.read_bytes();rows[str(p.relative_to(O))]={'bytes':len(b),'sha256':sha(b)}
js('SOURCE_REPAIR.json',{'status':'EXACT_SOURCE_NEUTRAL_REPAIR_PACKET','root':R,'files':rows,'mathematical_source_unchanged':True,'acceptance_claimed':False})
print(json.dumps({'directory':str(O),'root':R,'file_count':len(rows)+1,'registry_sha256':sha(new),'registry_bytes':len(new),'profile_sha256':sha(newprofraw),'profile_bytes':len(newprofraw),'source_repair_sha256':sha((O/'SOURCE_REPAIR.json').read_bytes())},indent=2))
