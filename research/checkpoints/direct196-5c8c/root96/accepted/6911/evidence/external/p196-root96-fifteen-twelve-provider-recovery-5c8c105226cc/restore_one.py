from pathlib import Path
import json,hashlib,zipfile
W=Path(__file__).resolve().parent
N=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root96-six-nine-edge-native-v1')
name='P196.Direct196Overflow.BFifteenTwelveNineReturn'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return dict(path=str(p),**dig(b))
descriptor=json.loads((W/'archive_descriptor.json').read_bytes())
archive=W/descriptor['archive_name'];assert dig(archive.read_bytes())==descriptor['archive']
assert dig((W/'acceptance_index.json').read_bytes())==descriptor['acceptance_index']
plan=json.loads((N/'input/dependency_plan.json').read_bytes());wanted=plan['providers'][name]
with zipfile.ZipFile(archive) as z:
 assert len(z.infolist())==65
 outcome_body=z.read('stage/attempts/BFifteenTwelveNineReturn/attempt01/outcome.json')
 o=json.loads(outcome_body)
 assert o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['module']==name and o['all_actions']==4
 assert len(o['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in o['actions'])
 assert o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False
 assert all(set(a)<=set(['propext','Classical.choice','Quot.sound']) for a in o['axioms'].values())
 rows={}
 for kind,member in [('source','sources/P196/Direct196Overflow/BFifteenTwelveNineReturn.lean'),('object','stage/lib/P196/Direct196Overflow/BFifteenTwelveNineReturn.olean')]:
  body=z.read(member);assert dig(body)==norm(wanted[kind])==norm(o[kind])
  rows[kind]=put(W/'restored'/member,body)
  rows[kind]['archive_member']=member
 prior=put(W/'original_outcome.json',outcome_body)
report=dict(schema='p196.root96.exact-single-provider-recovery.v1',status='EXACT_ACCEPTED_OBJECT_RESTORED_NO_PROOF_ACTION',
 module=name,archive=dict(path=str(archive),**descriptor['archive']),descriptor=dict(path=str(W/'archive_descriptor.json'),**dig((W/'archive_descriptor.json').read_bytes())),
 original_library_file_id='libfile_de8df28aa88081918f9ce524a9ac4a0b',original_archive_descriptor_git='0aff2e24f792bf406d8705513968550912f43450',
 original_outcome=prior,selected_provider_record=wanted,restored=rows,accepted_object_restorations=1,
 accepted_dependency_rebuilds=0,accepted_dependency_replays=0,new_lean_actions=0,new_acceptance_credit=0,
 note='External recovery completed after the preserved host-preparation missing-input stop. The sealed portable scripts performed zero restoration. Original accepted authority and all source/object bytes are unchanged.')
body=(json.dumps(report,indent=2)+'\n').encode();put(W/'recovery.json',body);put(N/'external_provider_recovery.json',body)
locations={name:{kind:rows[kind]['path'] for kind in ('source','object')}}
put(N/'host_locations.json',(json.dumps(locations,indent=2)+'\n').encode())
print(json.dumps({'status':report['status'],'restored':rows,'native_actions':0,'recovery':dict(path=str(W/'recovery.json'),**dig(body))},indent=2))
