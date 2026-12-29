"""Own immutable D9 source/peer/base metadata; no compiler, checker or provider replay."""
from pathlib import Path
import hashlib,json
S=Path(__file__).resolve().parent
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
D=Path('/workspace/library-files/p196-root102-six-fourteen-fifteen-nine-source-5c8c105226cc')
BASES={'fourth':B/'root103-six-fourteen-fifteen-fourth-native-retry-v2','boundary':B/'root103-six-fourteen-fifteen-boundary-name-retry-v2'}
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def copy(p,q,expected=None):
 assert p.is_file() and not p.is_symlink();b=p.read_bytes()
 if expected is not None:assert dig(b)==normal(expected)
 q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert q.read_bytes()==b
 else:q.write_bytes(b)
 return pin(q)
def write(p,j):assert not p.exists();p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(j,indent=2)+'\n');return pin(p)
source_map=json.loads((D/'path_map.json').read_bytes())
assert dig((D/'path_map.json').read_bytes())['git_blob']=='2a1b4dce6bf08b566f40c72c40cf36ef12f76047'
for f in source_map['files']:copy(D/f['path'],S/'input/source_packet'/f['path'],f)
copy(D/'path_map.json',S/'input/source_packet/path_map.json')
peer_map=json.loads((S/'peers/independent/path_map.json').read_bytes())
assert (peer_map['passed'],peer_map['failed'],peer_map['assessments'])==(651,0,20)
for f in peer_map['files']:assert dig((S/'peers/independent'/f['path']).read_bytes())==normal(f)
records={}
for tag,root in BASES.items():
 dest=S/'input'/('inherited_'+tag)
 m=json.loads((root/'controls/manifest.json').read_bytes());C=json.loads((root/'controls/config.json').read_bytes());P=json.loads((root/'input/providers.json').read_bytes())
 for f in m['files']:
  assert not f['relative_path'].endswith('.olean');copy(root/f['relative_path'],dest/f['relative_path'],f)
 for name in ('controls/manifest.json','path_map.json','stage/accepted.json','stage/completion.json'):
  if (root/name).exists():copy(root/name,dest/name)
 for p in (root/'stage/attempts').rglob('*'):
  if p.is_file():copy(p,dest/p.relative_to(root))
 if tag=='fourth':
  assert len(P['providers'])==132 and (root/'stage/completion.json').exists()
  accepted_module='P196.Direct196Overflow.BSixFourteenFifteenFourth'
 else:
  assert len(P['providers'])==127 and not (root/'stage/completion.json').exists()
  accepted_module='P196.Direct196Overflow.BSixFourteenFifteenBoundary'
  failed=json.loads((root/'stage/attempts/BThirteenNineElevenBoundary/attempt01/outcome.json').read_bytes())
  assert failed['status']=='FAILED_PRESERVED'
 o=json.loads((root/'stage/attempts'/accepted_module.rsplit('.',1)[1]/'attempt01/outcome.json').read_bytes())
 assert o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and len(o['actions'])==4 and all(a['exit_code']==0 and a['status']=='passed' for a in o['actions'])
 records[tag]=dict(original_root=str(root),owned_root=str(dest),config=pin(dest/'controls/config.json'),manifest=pin(dest/'controls/manifest.json'),providers=pin(dest/'input/providers.json'),helper=pin(dest/'controls/provider_authority.py'),provider_count=len(P['providers']),accepted_module=accepted_module,completed_target_outcome=pin(dest/'stage/attempts'/accepted_module.rsplit('.',1)[1]/'attempt01/outcome.json'),global_completion_present=(root/'stage/completion.json').exists(),qualification='Complete original target four gates; no sibling/global-completion upgrade.' if tag=='boundary' else 'Complete original singleton four gates and completion.')

plan=json.loads((D/'dependency_plan.json').read_bytes())
frozen=plan['accepted_providers'];assert len(frozen)==135
base_tables={tag:json.loads((root/'input/providers.json').read_bytes())['providers'] for tag,root in BASES.items()}
assert set(frozen)==set(base_tables['fourth'])|set(base_tables['boundary'])
locations={};overlap=[];whole={}
for tag,table in base_tables.items():
 whole[tag]=0
 for module,row in table.items():
  expected=frozen[module]
  assert normal(row['source'])==normal(expected['source'])
  assert normal(row['object'])==normal(expected['object'])
  assert row['imports']==expected['imports']
  if row==expected:whole[tag]+=1
  else:overlap.append(dict(module=module,base=tag,frozen_row=expected,original_base_row=row,source_object_import_identity=True,whole_row_equality=False))
for module,row in frozen.items():
 hits=[]
 for tag,root in BASES.items():
  if module not in base_tables[tag]:continue
  src=root/'stage/sources'/Path(*module.split('.')).with_suffix('.lean')
  obj=root/'stage/lib'/Path(*module.split('.')).with_suffix('.olean')
  if src.is_file() and obj.is_file():
   assert dig(src.read_bytes())==normal(row['source'])
   assert dig(obj.read_bytes())==normal(row['object'])
   hits.append(dict(base=tag,source=pin(src),object=pin(obj)))
 assert hits,module
 locations[module]=dict(selected=hits[0],all_verified_locations=hits)
join=dict(schema='p196.root105.d9selected.base-inventory-join.v1',status='READ_ONLY_BASE_IDENTITY_JOIN_NO_NEW_NATIVE',frozen_plan=pin(D/'dependency_plan.json'),base_records=records,provider_count=135,base_counts={k:len(v) for k,v in base_tables.items()},whole_equal_counts=whole,metadata_representation_differences=overlap,locations=locations,qualification='Frozen 135 rows remain literal. The two original metadata tables are retained whole. Only source/object/import identity is asserted for differing metadata rows. Boundary core has four accepted target gates in a partially failed batch with no global completion. Boundary thin is not accepted by this join.',native_actions=0,provider_rebuilds=0,provider_replays=0)
write(S/'base_inventory_join.json',join)
for name in ('common.template.py','run_boundary.py','reference_gate_utility.py','source_peer.py','provider_authority.py'):
 copy(BASES['boundary']/'controls'/name,S/'reference'/name)
for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):
 copy(BASES['boundary']/name,S/'reference'/name)
write(S/'materialization.json',dict(schema='p196.root105.d9selected.materialization.v1',status='SOURCE_PEER_AND_TWO_BASES_OWNED_THIN_ACCEPTANCE_PENDING',source_packet_map=pin(S/'input/source_packet/path_map.json'),independent_peer_map=pin(S/'peers/independent/path_map.json'),base_inventory_join=pin(S/'base_inventory_join.json'),base_records=records,native_actions=0,provider_rebuilds=0,provider_replays=0))
print(json.dumps(dict(status='PASS',providers=135,whole_equal_counts=whole,metadata_differences=len(overlap),source_payloads=len(source_map['files']),peer_payloads=len(peer_map['files']),base_join=pin(S/'base_inventory_join.json'))))
