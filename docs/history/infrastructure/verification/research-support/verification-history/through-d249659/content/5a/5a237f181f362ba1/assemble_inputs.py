"""Own the final D9 metadata capsule after the distinct boundary-thin acceptance exists."""
from pathlib import Path
import hashlib,json,sys
S=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-fourth-selected-native-v1')
NAMES=('P196.Direct196Overflow.BSixFourteenFifteenFourthSelected','P196.Direct196Overflow.BThirteenNineElevenFourthSelected')
MODULES={'fourth':'P196.Direct196Overflow.BSixFourteenFifteenFourth','boundary':'P196.Direct196Overflow.BSixFourteenFifteenBoundary','thin':'P196.Direct196Overflow.BThirteenNineElevenBoundary'}
ROOTS={'fourth':'input/inherited_fourth','boundary':'input/inherited_boundary','thin':'input/accepted_boundary_thin'}
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.is_file() and not p.is_symlink() and p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def copy(p,q,expected=None):
 assert p.is_file() and not p.is_symlink();b=p.read_bytes()
 if expected is not None:assert dig(b)==normal(expected),str(p)
 put(q,b)
assert len(sys.argv)==2,'provide the actual completed thin-only context root'
thin=Path(sys.argv[1]).resolve();assert str(thin).startswith('/workspace/library-files/') and not thin.is_symlink()
thin_module=MODULES['thin'];attempt=Path('stage/attempts')/thin_module.rsplit('.',1)[1]/'attempt01'
outcome=json.loads((thin/attempt/'outcome.json').read_bytes())
registry=json.loads((thin/'stage/accepted.json').read_bytes());completion=json.loads((thin/'stage/completion.json').read_bytes())
assert outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['all_actions']==4 and outcome['module']==thin_module
assert set(registry)=={thin_module} and completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and completion['targets']==[thin_module]
assert outcome['source']['git_blob']=='642bfc9895cd736d31fb7d53a1bbbba831285397'
assert outcome['audit']['git_blob']=='470a6c7416af4210d4e3a2086206666fc06775f8'
assert all(x['status']=='passed' and x['exit_code']==0 for x in outcome['actions'])
assert not (W/'stage').exists() and not (W/'controls/config.json').exists(),'fresh capsule only; never edit launched controls'
for dirname in ('input','peers','reference','controls'):
 for p in sorted((S/dirname).rglob('*')):
  if p.is_file():copy(p,W/dirname/p.relative_to(S/dirname))
for name in ('adapter_derivation.json','base_inventory_join.json','materialization.json','base_authority_checks.json'):
 copy(S/name,W/'input/preparation_records'/name)
for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):
 copy(S/name,W/name)
dest=W/ROOTS['thin'];manifest=json.loads((thin/'controls/manifest.json').read_bytes())
for f in manifest['files']:
 assert not f['relative_path'].endswith('.olean');copy(thin/f['relative_path'],dest/f['relative_path'],f)
for name in ('controls/manifest.json','path_map.json','stage/accepted.json','stage/completion.json'):
 copy(thin/name,dest/name)
for p in sorted((thin/'stage/attempts').rglob('*')):
 if p.is_file():copy(p,dest/p.relative_to(thin))
plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
compat=json.loads((W/'input/parent_repair_compatibility.json').read_bytes())
basejoin=json.loads((W/'input/preparation_records/base_inventory_join.json').read_bytes())
providers=dict(plan['accepted_providers']);parents={};retained={};locations={}
for n,e in basejoin['locations'].items():locations[n]=e['selected']
for tag,module in MODULES.items():
 D=W/ROOTS[tag];C=json.loads((D/'controls/config.json').read_bytes());P=json.loads((D/'input/providers.json').read_bytes())
 A=Path('stage/attempts')/module.rsplit('.',1)[1]/'attempt01';O=json.loads((D/A/'outcome.json').read_bytes())
 G=json.loads((D/'stage/accepted.json').read_bytes());record=G[module]
 target=next(t for t in C['targets'] if t['module']==module)
 assert O['status']=='SCOPED_RESEARCH_ACCEPTANCE' and O['all_actions']==4 and len(O['actions'])==4
 for k in ('source','audit','object'):assert normal(record[k])==normal(O[k])
 for k in ('source','audit'):assert normal(O[k])==normal(compat['parents'][module]['selected_'+k])
 frozen=plan['pending_parents'][module]
 row=dict(frozen)
 row.update(source=O['source'],audit=O['audit'],object=O['object'],
  status='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE',frozen_pending_parent=frozen,
  original_accepted_record=record,acceptance=dict(kind='ACTUAL_ALL_FOUR_REQUIRED_GATES',outcome=rec(D/A/'outcome.json'),
  registry=rec(D/'stage/accepted.json'),completion=None if tag=='boundary' else rec(D/'stage/completion.json'),
  global_completion_imputed=False,partial_original_batch=(tag=='boundary')),
  source_repair_compatibility=compat['parents'][module])
 providers[module]=row
 qualification='FOUR_TARGET_GATES_ACCEPTED_IN_PARTIALLY_FAILED_BATCH_NO_GLOBAL_COMPLETION' if tag=='boundary' else 'COMPLETE_SINGLETON_FOUR_GATES_AND_ORIGINAL_COMPLETION'
 parents[module]=dict(original_pending_row=frozen,selected_row=row,original_parent_inventory=P,
  parent_metadata_whole_row_mismatches=None,qualification=qualification)
 retained[module]=dict(files=[rec(p) for p in sorted(D.rglob('*')) if p.is_file()],
  source=O['source'],audit=O['audit'],object=O['object'],outcome=rec(D/A/'outcome.json'),registry=rec(D/'stage/accepted.json'),
  completion=None if tag=='boundary' else rec(D/'stage/completion.json'),contract=rec(D/'controls/config.json'),
  manifest=rec(D/'controls/manifest.json'),providers=rec(D/'input/providers.json'),
  actions=[dict(record=rec(D/A/(a['name']+'.json')),log=rec(D/A/(a['name']+'.log'))) for a in O['actions']],
  qualification=qualification)
 if tag=='boundary':
  assert not (D/'stage/completion.json').exists()
  retained[module]['later_sibling_failure']=rec(D/'stage/attempts/BThirteenNineElevenBoundary/attempt01/outcome.json')
 # Existing object/source locations remain provenance pointers until the pure staging step.
 origin=Path(O['contract']['path']).parent.parent
 sp=origin/'stage/sources'/(module.replace('.','/')+'.lean');op=Path(O['object']['path'])
 assert dig(sp.read_bytes())==normal(row['source']) and dig(op.read_bytes())==normal(row['object'])
 locations[module]=dict(source=pin(sp),object=pin(op),base='actual_'+tag)
for module,j in parents.items():
 j['parent_metadata_whole_row_mismatches']=[n for n,r in j['original_parent_inventory']['providers'].items() if r!=providers[n]]
 for n,r in j['original_parent_inventory']['providers'].items():
  assert all(normal(r[k])==normal(providers[n][k]) for k in ('source','object')) and r['imports']==providers[n]['imports']
order=[n for n in plan['contexts'][NAMES[1]]['topological_order'] if n not in NAMES]
assert len(providers)==len(order)==138 and set(providers)==set(order)
original=json.loads((W/ROOTS['fourth']/'controls/config.json').read_bytes())
inventory=dict(schema='p196.root105.d9-exact138-provider-inventory.v1',status='EXACT_ORIGINAL_ACCEPTED_BYTES_NO_REBUILD',
 providers=providers,topological_order=order,runtime=original['runtime'],limits=original['limits'],allowed_axioms=original['allowed_axioms'],
 historical_qualification='Original135 rows literal. Three actual target-level four-gate acceptances joined after source freeze; one accepted core came from a partially failed batch without global completion.',provider_rebuilds=0,provider_replays=0)
write(W/'input/providers.json',inventory)
write(W/'input/additive_parent_join.json',dict(schema='p196.root105.d9-actual-parent-join.v1',status='ALL_THREE_PARENTS_ACTUALLY_ACCEPTED',
 frozen_plan=rec(W/'input/source_packet/dependency_plan.json'),parent_repair_compatibility=rec(W/'input/parent_repair_compatibility.json'),
 accepted_provider_count_before=135,accepted_provider_count_after=138,node_count=140,new_target_count=2,
 original_pending_labels_preserved=True,original_accepted_provider_records_changed=0,parents=parents,native_actions=0,provider_rebuilds=0,provider_replays=0))
write(W/'input/retained_acceptances.json',retained)
write(W/'input/existing_provider_locations.json',dict(schema='p196.root105.d9-existing-provider-locations.v1',providers=locations,provider_count=138,new_restorations=0,provider_rebuilds=0,provider_replays=0))
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink())
write(W/'capsule_inputs.json',dict(schema='p196.root105.d9-capsule-inputs.v1',status='ACTUAL_PARENTS_JOINED_STAGE_UNPREPARED',
 files=[rec(p) for p in files],native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
print(json.dumps(dict(status='CAPSULE_INPUTS_OWNED_STAGE_UNPREPARED',root=str(W),providers=138,nodes=140,files=len(files),seed=pin(W/'capsule_inputs.json'))))
