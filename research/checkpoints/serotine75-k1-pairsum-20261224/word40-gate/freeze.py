"""Freeze four reviewed word targets after validating nine original accepted objects.
Only Python byte/receipt validation occurs; no Lean or checker process is started.
"""
from pathlib import Path
import argparse,hashlib,json,re,shutil,zipfile
from word_dependencies import inspect_dependencies,MODULES as DEPENDENCIES
from word_reuse import inspect_word40_prior,TARGETS

HERE=Path(__file__).resolve().parent
PREFIX='research/checkpoints/serotine75-k1-pairsum-20261224'
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

p=argparse.ArgumentParser()
p.add_argument('--source-dir',type=Path,required=True)
p.add_argument('--root7-archive',type=Path,required=True)
p.add_argument('--own-artifact',type=Path,required=True)
p.add_argument('--nat12-artifact',type=Path,required=True)
p.add_argument('--reuse-spec',type=Path)
p.add_argument('--reuse-artifact',type=Path)
a=p.parse_args()
if bool(a.reuse_spec)!=bool(a.reuse_artifact):
    raise SystemExit('Reuse requires both original artifact and exact identity specification')
review=json.loads((HERE/'reviewed-endpoints.json').read_text())
closure=json.loads((HERE/'reviewed-closure.json').read_text())
specs=json.loads((HERE/'dependency-specs.json').read_text())
repair=json.loads((HERE/'WordStep-repair-review.json').read_text())
with zipfile.ZipFile(a.own_artifact) as z:old=json.loads(z.read('manifest.json'))
targets=[];matches={}
for item in review['modules']:
    m=item['module'];short=m.rsplit('.',1)[1];source=a.source_dir/(short+'.lean.txt')
    raw=source.read_text();namespace=re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
    if namespace!=['P196.K1WindowRetention']:raise SystemExit('Reviewed namespace differs')
    endpoints=[e if e.startswith(namespace[0]+'.') else namespace[0]+'.'+e
        for e in re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)]
    imports=re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw)
    if endpoints!=item['selected_endpoints'] or imports!=item['direct_imports']:
        raise SystemExit('Reviewed endpoint/import inventory differs')
    dest=HERE/'sources/P196/K1WindowRetention'/(short+'.lean.txt')
    dest.parent.mkdir(parents=True,exist_ok=True)
    if source.resolve()!=dest.resolve():shutil.copyfile(source,dest)
    targets.append({'module':m,'source_path':str(dest.relative_to(HERE)),'sha256':sha(dest),
                    'bytes':dest.stat().st_size,'imports':imports,'endpoints':endpoints})
    matches[m]={'initial_source':sha(dest)==item['source']['sha256'],
                'approved_two_argument_repair':m==repair['module'] and sha(dest)==repair['repaired']['sha256']}
if [t['module'] for t in targets]!=TARGETS:raise SystemExit('Unexpected word targets')
endpoints=[e for t in targets for e in t['endpoints']]
if len(endpoints)!=40 or len(set(endpoints))!=40 or [len(t['endpoints']) for t in targets]!=[11,9,11,9]:
    raise SystemExit('Expected the exact reviewed forty endpoints')
audit_path=HERE/'WordImportedTypeAudit.lean.txt';audit=audit_path.read_bytes();text=audit.decode()
if (sha(audit_path)!='8e8793f1919810476d9db0489ff226451bdc45f0e50123f8b77f24c9c2fe931d'
    or len(re.findall(r'(?m)^example\s*:',text))!=40
    or re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',text)!=endpoints
    or re.findall(r'(?m)^import\s+([\w.]+)\s*$',text)!=TARGETS):
    raise SystemExit('Exact supplied forty explicit contracts differ')
executed=audit+b'\n'+''.join('#check @'+e+'\n' for e in endpoints).encode()
bindings=[{'module':r['module'],'source_sha256':r['source']['sha256'],'source_bytes':r['source']['bytes'],
    'object_sha256':r['object']['sha256'],'object_bytes':r['object']['bytes'],'imports':r['direct_imports']}
    for r in closure['accepted_dependencies']]
if [r['module'] for r in bindings]!=DEPENDENCIES:raise SystemExit('Reviewed minimal closure differs')
controls=['gate.py','base_gate.py','runtime_inputs.py','composition_inputs.py','prior_reuse.py',
 'accepted_inputs.py','window_dependencies.py','window_reuse.py','nat12_dependency.py',
 'word_dependencies.py','word_reuse.py','dependency-specs.json','reviewed-endpoints.json',
 'reviewed-closure.json','api-review.json','SOURCE_BINDING.json','WORD_AUDIT_BINDING.json',
 'WordStep-repair-review.json','WordImportedTypeAudit.lean.txt']
config={'schema':'p196-r75-word40-gate-v1','ready':True,'source_owner':88,'verification_owner':75,
 'repository':'taco-jpg/p196-algorithm','candidate_parent':'90f152a9ee758ce49802b1efeeb5a67d3b114e5f',
 'accepted_nat12_publication':'0479fca08ce2c03869c84882222ae762c0f93023',
 'original_cpp_blob':old['original_cpp_blob'],'controls':{name:sha(HERE/name) for name in controls},
 'targets':targets,'endpoints':endpoints,'project_dependencies':DEPENDENCIES,
 'expected_dependency_bindings':bindings,'own_dependency_targets':old['targets'],
 'own_dependency_policy':old['policy'],'accepted_dependencies':specs,'policy':old['policy'],
 'runtime':old['runtime'],'reuse_word40':None,
 'imported_audit':{'source_path':'WordImportedTypeAudit.lean.txt','sha256':sha(audit_path),'bytes':len(audit),
     'executed_sha256':hashlib.sha256(executed).hexdigest(),'explicit_examples':40,'printed_types':40},
 'archives':{'runtime':old['archives']['runtime'],
 'root7':{'kind':'carrier_base64','format':'tar.gz',
   'path':PREFIX+'/composition-dependencies/accepted_norm_bounds_word64.tar.gz.b64',
   'sha256':specs['root7']['archive_sha256'],'download_limit_bytes':1<<20,
   'decoded_bytes':specs['root7']['archive_bytes'],'encoded_limit_bytes':1<<20}}}
for group in ['own','nat12']:
    spec=specs[group]
    config['archives'][group]={'kind':'artifact','format':'zip','artifact_id':spec['artifact_id'],
        'run_id':spec['run_id'],'source_commit':spec['carrier_commit'],
        'sha256':spec['artifact_sha256'],'download_limit_bytes':8<<20}
dependencies=inspect_dependencies(a.root7_archive,a.own_artifact,a.nat12_artifact,config)
reused=[]
if a.reuse_spec:
    spec=json.loads(a.reuse_spec.read_text());config['reuse_word40']=spec
    config['archives'][spec['archive']]={'kind':'artifact','format':'zip','artifact_id':spec['artifact_id'],
       'run_id':spec['run_id'],'source_commit':spec['carrier_commit'],'sha256':spec['artifact_sha256'],
       'download_limit_bytes':64<<20}
    original=inspect_word40_prior(a.reuse_artifact,spec,config,dependencies)
    reused=[r['module'] for r in original['modules']]
(HERE/'manifest.json').write_text(json.dumps(config,indent=2,sort_keys=True)+'\n')
msha=sha(HERE/'manifest.json')
(HERE/'workflow.yml.txt').write_text((HERE/'workflow-template.yml.txt').read_text().replace('MANIFEST_SHA',msha))
receipt={'status':'FROZEN_WORD40_TARGETS_NOT_EXECUTED','native_processes_started':0,
 'source_owner':88,'verification_owner':75,'source_review_matches':matches,
 'project_dependencies':DEPENDENCIES,'dependency_objects':dependencies['objects'],
 'target_count':4,'endpoint_count':40,'explicit_contract_count':40,'reused_word40_targets':reused,
 'new_native_stages_planned':3*(4-len(reused))+1,'dependency_compilations_planned':0,
 'dependency_replays_planned':0,'manifest_sha256':msha,'workflow_sha256':sha(HERE/'workflow.yml.txt'),
 'dependency_validation_status':dependencies['status'],'executed_audit_sha256':config['imported_audit']['executed_sha256']}
(HERE/'freeze-review.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,indent=2))
