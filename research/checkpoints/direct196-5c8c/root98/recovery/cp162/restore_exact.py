"""Restore two existing CP162 source/object pairs. No native or proof execution."""
from pathlib import Path
import base64,gzip,hashlib,json,re
D=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(e):return dict(bytes=e['bytes'],sha256=e['sha256'],git_blob=e.get('git_blob',e.get('blob')))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def exact(b,e):assert dig(b)==normal(e)
def cached(e):
 p=D/'blobs'/(e.get('git_blob',e.get('blob'))+'.txt');assert p.is_file() and not p.is_symlink();b=p.read_bytes();exact(b,e);return b
def put(p,b):
 assert not p.is_symlink() and not any(x.is_symlink() for x in p.parents)
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
def js(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
index=json.loads((D/'index.json').read_bytes())
assert len(index['files'])==13 and len(index['providers'])==2
for e in index['files']:exact((D/e['path']).read_bytes(),e)
records=[]
for p in index['providers']:
 module=p['module'];assert re.fullmatch(r'P196\.[A-Za-z0-9_]+',module)
 original=p['authority']['original_record']
 assert p['authority']['kind']=='original_three_gate_CP162_attempt011'
 assert original['module']==module and original['status']=='PASSED_ALL_THREE_NATIVE_STAGES'
 result=json.loads(cached(original['original_result']))
 assert result['schema']=='p196.native162.hosted-target.v1' and result['status']=='PASSED'
 assert result['target']['module']==module and result['target']['imports']==p['imports']
 assert normal(result['target']['source'])==normal(p['source'])==normal(original['source'])
 assert normal(result['object'])==normal(p['object'])==normal(original['raw_olean_identity'])
 assert result['stages']==original['stages'] and len(result['stages'])==result['proof_invocations']==3
 assert [x['name'] for x in result['stages']]==['strict-build','official-replay','imported-audit']
 assert result['provider_compilations']==result['provider_replays']==0
 assert result['same_object_unchanged'] is True and result['input_files_unchanged'] is True and result['terminal_identity_errors']==[] and result['actual196_resolved'] is False
 assert result['audited_public_theorems']==original['public_export_count']==len(original['public_exports'])
 assert result['build_axioms']==result['imported_axioms']
 assert set(result['build_axioms'])==set(original['public_exports'])
 assert all(set(xs)<={'propext','Classical.choice','Quot.sound'} for xs in result['build_axioms'].values())
 for action in result['stages']:
  assert action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False
  assert action['limits']==dict(address_space_bytes=8589934592,cpu_seconds=1200,wall_seconds=1210,threads=1)
  cached(action['log_pin'])
 assert len({x['LEAN_PATH'] for x in result['stages']})==1 and result['stages'][1]['command'][-1]==module
 assert original['subsequent_duplicate_source_runs']==1 and original['original_primary_acceptance_unchanged'] is True
 cached(original['duplicate_execution_incident']);cached(p['authority']['binding_report'])
 source=cached(p['source'])
 imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',source.decode(),re.M)
 assert imports==p['imports']
 transport=cached(p['exact_object_transport'])
 encoded=b''.join(transport.splitlines());compressed=base64.b64decode(encoded,validate=True)
 assert compressed[:2]==b'\x1f\x8b'
 raw=gzip.decompress(compressed);exact(raw,p['object'])
 stem=module.replace('.','/')
 source_path=D/'stage/sources'/(stem+'.lean');object_path=D/'stage/lib'/(stem+'.olean')
 put(source_path,source);put(object_path,raw)
 exact(source_path.read_bytes(),p['source']);exact(object_path.read_bytes(),p['object'])
 records.append(dict(module=module,imports=imports,source=pin(source_path),object=pin(object_path),exact_object_transport=normal(p['exact_object_transport']),original_result=normal(original['original_result']),original_authority=p['authority'],original_gate_count=3,new_native_actions=0,new_compilations=0,new_replays=0,original_duplicate_incident_preserved=True,new_math_credit=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
report=dict(schema='p196.cp162.two-provider.exact-restoration.v1',status='RESTORED_EXACT_TWO_CP162_PROVIDERS',index=pin(D/'index.json'),decoder=pin(Path(__file__)),provider_count=2,records=records,verified_physical_inputs=13,new_native_actions=0,new_compilations=0,new_replays=0,new_admissions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,qualification='Exact existing raw source/object bytes restored from original physical gzip/base64 carriers. Original CP162 three-stage qualifications and separately recorded duplicate011 incident retained. No old or new proof executed.')
js(D/'restoration_report.json',report)
print(json.dumps(dict(status=report['status'],report=pin(D/'restoration_report.json'),providers=[dict(module=x['module'],source=x['source'],object=x['object']) for x in records],native_actions=0),indent=2))
