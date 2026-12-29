from pathlib import Path
import json,copy,hashlib
R=Path(__file__).resolve().parent
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
o=json.loads((R/'BASE135_MANIFEST.json').read_text());m=copy.deepcopy(o)
shared=json.loads((R.parent/'shared-providers-618/SHARED_CP158_CP159.json').read_text())
local=json.loads((R.parent/'root-providers/RECOVERED_INPUTS.json').read_text())
lookup={r['git_blob']:r for r in local['files']}
for p in shared['providers']:
 for role in ['source','object']:lookup[p[role]['git_blob']]=p[role]
changes=[];files=[]
for old,p in zip(o['providers'],m['providers']):
 for role in ['source','object']:
  s=p[role]
  if not Path(s['path']).exists():
   r=lookup[s['git_blob']];assert all(r[k]==s[k] for k in ['bytes','sha256','git_blob']);changes.append({'module':p['module'],'role':role,'old_path':s['path'],'new_path':r['path'],'git_blob':s['git_blob']});s['path']=r['path']
  a=pin(Path(s['path']));assert all(a[k]==s[k] for k in ['bytes','sha256','git_blob']);assert {k:v for k,v in s.items() if k!='path'}=={k:v for k,v in old[role].items() if k!='path'};files.append(a)
 assert p['imports']==old['imports'] and p['acceptance']==old['acceptance']
t=m['targets'][0]
for role,p in [('source',R/'TenSevenTenGrowingSelection.lean'),('audit',R/'TenSevenTenImportedAudit.lean')]:
 a=pin(p);assert all(a[k]==t[role][k] for k in ['bytes','sha256','git_blob']);t[role]=a
t.update(source_api_review_status='PASS',source_api_review='5046efb77d75bad2e33e820669763e4f17dc103b')
low=json.loads((R.parent/'low-propagation/API_BINDINGS.json').read_text())['ElevenSevenLowPropagation']
m['targets']=[t,{'module':'P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation','kind':'FIRST_NATIVE_LOW_PREFIX_EXCLUSIONS',**low,'source_api_review_status':'PASS','source_api_review':'3c201e05c7365cd71957dc4363f5aa8aea13ad4d'}]
m['local_reuse_inputs']['path']='/workspace/scratch/02f47ca1bccf/p196-root93-custody-618/LOCAL_REUSE_INPUTS.json'
assert pin(Path(m['local_reuse_inputs']['path']))['git_blob']==m['local_reuse_inputs']['git_blob']
runtime=pin(Path('/workspace/scratch/02f47ca1bccf/p196-root95-ci/M199-accepted-original/runtime/runtime_manifest.json'))
for t in m['targets']:files.extend([t['source'],t['audit']])
ep=R/'CURRENT_EXTRA_INPUTS.json';save(ep,{'schema':'p196-local-native-extra-inputs-v1','files':files+[runtime]});m['local_extra_inputs']=pin(ep)
c=pin(R/'accounting_controller.py');assert c['git_blob']=='c095a93d649ea71a8e2237e81098730a23c95fbe'
m['execution_controller']={**c,'independent_review':'e5ccbf71683f8a5277a44364b391d31b3f047ea2','wall_seconds':900,'cpu_seconds':300,'address_space_bytes':3221225472}
m['source_status']='BOTH_EXACT_SOURCES_INDEPENDENTLY_REVIEWED_NATIVE_PENDING'
m['continuation']={'scope':'First10710 and first low-propagation native','original135_provider_pins_unchanged':True,'provider_path_changes':changes,'accepted_provider_builds':0,'accepted_provider_replays':0}
save(R/'CURRENT_MANIFEST.json',m);save(R/'CURRENT_REBIND.json',{'original':pin(R/'BASE135_MANIFEST.json'),'current':pin(R/'CURRENT_MANIFEST.json'),'provider_count':135,'path_changes':changes,'native_runs_performed':0})
print(json.dumps({'providers':135,'rebound_paths':len(changes),'manifest':pin(R/'CURRENT_MANIFEST.json')}))
