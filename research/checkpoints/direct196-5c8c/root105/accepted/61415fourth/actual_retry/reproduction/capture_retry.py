"""Capture completed original retry evidence and target object, without proof execution."""
from pathlib import Path
import base64,hashlib,io,json,zipfile
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root103-six-fourteen-fifteen-fourth-native-retry-v2')
E=Path('/workspace/library-files/p196-root103-61415-fourth-retry-acceptance-export-5c8c105226cc')
MODULE='P196.Direct196Overflow.BSixFourteenFifteenFourth'
NAMES=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def write(n,v):
 p=E/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(json.dumps(v,indent=2)+'\n');return pin(p)
assert not E.exists()
manifest=json.loads((W/'controls/manifest.json').read_bytes())
assert dig((W/'controls/manifest.json').read_bytes())['sha256']=='e2bb052b24deec101df228306530387af48ed2cc6582b5093f16725c55507413'
for f in manifest['files']:
 p=W/f['relative_path'];assert p.is_file() and not p.is_symlink() and dig(p.read_bytes())==normal(f)
C=json.loads((W/'controls/config.json').read_bytes());P=json.loads((W/'input/providers.json').read_bytes())
assert len(P['providers'])==132 and C['fixed_graph_count']==133
t=C['targets'][0];assert t['module']==MODULE
attempt=W/'stage/attempts/BSixFourteenFifteenFourth/attempt01'
o=json.loads((attempt/'outcome.json').read_bytes())
registry=json.loads((W/'stage/accepted.json').read_bytes());completion=json.loads((W/'stage/completion.json').read_bytes())
assert o['status']==completion['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert o['module']==MODULE and set(registry)=={MODULE} and completion['targets']==[MODULE]
assert o['all_actions']==len(o['actions'])==4 and [a['name'] for a in o['actions']]==NAMES
assert (o['full_theorem_assertions'],o['definition_signatures'],o['axiom_endpoint_count'])==(6,2,8)
assert completion['full_theorem_assertions']==6 and completion['definition_signatures']==completion['definition_body_assertions']==2 and completion['axiom_endpoint_count']==8 and completion['successful_proof_actions']==4
assert completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0
assert normal(o['source'])==normal(t['source']) and normal(o['audit'])==normal(t['audit'])
assert o['source']['git_blob']=='d3e531390061181cdfee9404608ae94a219caa8f' and o['audit']['git_blob']=='bec184e2fbdaf9b1c13cc4e71a1fa55701c049ce'
assert normal(o['control_manifest'])==dig((W/'controls/manifest.json').read_bytes())
assert normal(completion['control_manifest'])==dig((W/'controls/manifest.json').read_bytes())
assert normal(completion['accepted_registry'])==dig((W/'stage/accepted.json').read_bytes())
actions=[]
for a,name in zip(o['actions'],NAMES):
 record=attempt/(name+'.json');log=attempt/(name+'.log')
 assert json.loads(record.read_bytes())==a and a['status']=='passed' and a['exit_code']==0 and a['wall_timeout'] is False
 assert a['log_sha256']==dig(log.read_bytes())['sha256'] and Path(a['log'])==log
 assert a['cpu_affinity']==[7] and a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
 actions.append(dict(name=name,record=pin(record),log=pin(log),seconds=a['seconds'],status=a['status'],exit_code=a['exit_code']))
assert set(o['axioms'])==set(t['endpoints']) and len(o['axioms'])==8
assert all(set(v)<=set(C['allowed_axioms']) for v in o['axioms'].values())
obj=W/'stage/lib/P196/Direct196Overflow/BSixFourteenFifteenFourth.olean'
assert obj.is_file() and not obj.is_symlink() and dig(obj.read_bytes())==normal(o['object'])
for key in ('source','audit','object'):assert normal(registry[MODULE][key])==normal(o[key])
assert registry[MODULE]['axioms']==o['axioms']
assert (attempt/'selected_source.lean').read_bytes()==(W/t['source_path']).read_bytes()
assert (attempt/'selected_audit.lean').read_bytes()==(W/t['audit_path']).read_bytes()
files=[]
for p in sorted(W.rglob('*')):
 if p.is_symlink():raise AssertionError('symlink in completed context '+str(p))
 if not p.is_file() or '__pycache__' in p.parts:continue
 if str(p.relative_to(W)).startswith('stage/lib/') and p!=obj:continue
 files.append(p)
rows=[dict(path=str(p.relative_to(W)),**dig(p.read_bytes())) for p in files]
names={r['path'] for r in rows}
assert {f['relative_path'] for f in manifest['files']}<=names
assert {str(p.relative_to(W)) for p in attempt.iterdir() if p.is_file()}<=names
assert str(obj.relative_to(W)) in names
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p,row in zip(files,rows):
  info=zipfile.ZipInfo(row['path'],(2000,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,p.read_bytes())
raw=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.testzip() is None and z.namelist()==[r['path'] for r in rows]
 for row in rows:assert dig(z.read(row['path']))==normal(row)
for p,row in zip(files,rows):assert dig(p.read_bytes())==normal(row)
E.mkdir();(E/'retry_controls_and_actual_acceptance.zip').write_bytes(raw)
index=write('index.json',dict(schema='p196.61415fourth.retry-complete-original-acceptance-index.v2',status='ORIGINAL_FOUR_GATE_ACCEPTANCE_CAPTURED',original_root=str(W),module=MODULE,control_manifest=pin(W/'controls/manifest.json'),control_map=pin(W/'path_map.json'),source=pin(W/t['source_path']),audit=pin(W/t['audit_path']),outcome=pin(attempt/'outcome.json'),registry=pin(W/'stage/accepted.json'),completion=pin(W/'stage/completion.json'),object=pin(obj),actions=actions,axioms=o['axioms'],files=rows,file_count=len(rows),file_bytes=sum(r['bytes'] for r in rows),zip=pin(E/'retry_controls_and_actual_acceptance.zip'),complete_archive_crc_and_each_member_verified=True,raw_target_object_included=True,accepted_provider_object_payloads_included=False,accepted_provider_custody='All132 original source/object/import records and full original qualification metadata remain in the frozen inventory. Their binary objects are not duplicated by this export.',original_v1_failure_receipt='1074cb6252a2a679a148299d01c6b9ff15d60397',completed_root_delta_review='f59105407121a4affb80963363da312623da10fd',source_repair_map='f35a2776d804fdf40bec20f4cdd45b7f97771dcf',read_only_capture_native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,original_context_mutations=0))
parts=[];size=600000;count=(len(raw)+size-1)//size
for i in range(count):
 chunk=raw[i*size:(i+1)*size]
 parts.append(write(f'carriers/part_{i:03d}.json',dict(schema='p196.binary-carrier-part.v1',label='61415Fourth_retry_v2_controls_actual_acceptance',index=i,count=count,encoding='base64',decoded=dig(chunk),data=base64.b64encode(chunk).decode())))
assert b''.join(base64.b64decode(json.loads(Path(p['path']).read_bytes())['data'],validate=True) for p in parts)==raw
descriptor=write('descriptor.json',dict(schema='p196.61415fourth.retry-acceptance-export-descriptor.v2',status='LOCAL_COMPLETE_REMOTE_PUBLICATION_PENDING',index=index,zip=pin(E/'retry_controls_and_actual_acceptance.zip'),carriers=parts,whole_decoded_archive_verified=True,original_actual_gate_count=4,new_native_actions=0,original_context_mutations=0))
print(json.dumps(dict(directory=str(E),descriptor=descriptor,index=index,object=pin(obj),outcome=pin(attempt/'outcome.json'),file_count=len(rows),zip_bytes=len(raw),carrier_count=count,actions=actions),indent=2))
