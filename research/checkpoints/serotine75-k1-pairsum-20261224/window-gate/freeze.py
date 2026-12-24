"""Freeze the reviewed window batch; validate original inputs without native execution."""
from pathlib import Path
import argparse,hashlib,json,re,shutil,zipfile
from window_dependencies import inspect_dependencies,MODULES as DEPENDENCIES
from window_reuse import inspect_window_prior,TARGETS

HERE=Path(__file__).resolve().parent
PREFIX='research/checkpoints/serotine75-k1-pairsum-20261224'

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

p=argparse.ArgumentParser()
p.add_argument('--source-dir',type=Path,required=True)
p.add_argument('--root7-archive',type=Path,required=True)
p.add_argument('--own-artifact',type=Path,required=True)
p.add_argument('--reuse-spec',type=Path)
p.add_argument('--reuse-artifact',type=Path)
a=p.parse_args()
if bool(a.reuse_spec)!=bool(a.reuse_artifact):raise SystemExit('Reuse requires both original artifact and exact identity specification')
review=json.loads((HERE/'reviewed-endpoints.json').read_text())
with zipfile.ZipFile(a.own_artifact) as z:old=json.loads(z.read('manifest.json'))
root7={'archive':'root7','archive_bytes':306559,
 'archive_sha256':'b673a5f674d6c1f331a07abbfbd49535eb0716317d534917070001d12165eb8c',
 'manifest_sha256':'46475b187e53c479ed7ad0ccc9588ccb0776bebf0e6613b00765ca10b343460f',
 'checkpoint_commit':'ffbe1ade06e1180f9224126783320072bd4fb139',
 'modules':['P196.K1MaskNormalization.Norm','P196.K1MaskNormalization.Bounds','P196.K1MaskNormalization.Word64']}
own={'archive':'own','artifact_id':17798471161,'artifact_bytes':1068556,
 'artifact_sha256':'ede9c0c328552af941dce9964ce2968ba4a9552f1a38fc8629272bba1c43d3e3',
 'carrier_commit':'c1fa0e8ea1a91b11023bdda804597d8193f3e6cd','run_id':51659757464,
 'manifest_sha256':'785ec60ae6c95a7a5345355b6d48b70a764ae08e3ccd518ee44b71f9f8514d73',
 'modules':DEPENDENCIES[1:],'object_hashes':{
 'P196.K1MaskNormalization.ClearBit':'beab9ea32d25ba0cda27c91d06a76f7cf01bb9b53d673e5396516e0dc906ebed',
 'P196.K1MaskNormalization.PairSum':'d6a96c9725beb552413f0124cd746c497ac1af2f3937e32e7899b20947a3cea9'}}
targets=[];matches={}
for item in review['targets']:
    m=item['module'];short=m.rsplit('.',1)[1];source=a.source_dir/(short+'.lean.txt')
    raw=source.read_text();namespace=re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
    if namespace!=['P196.K1WindowRetention']:raise SystemExit('Reviewed namespace differs')
    endpoints=[namespace[0]+'.'+name for name in re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)]
    imports=re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw)
    if endpoints!=item['endpoints'] or imports!=item['imports']:raise SystemExit('Reviewed endpoint/import inventory differs')
    dest=HERE/'sources/P196/K1WindowRetention'/(short+'.lean.txt')
    dest.parent.mkdir(parents=True,exist_ok=True)
    if source.resolve()!=dest.resolve():shutil.copyfile(source,dest)
    targets.append({'module':m,'source_path':str(dest.relative_to(HERE)),'sha256':sha(dest),
                    'bytes':dest.stat().st_size,'imports':imports,'endpoints':endpoints})
    matches[m]=sha(dest)==item['source_sha256']
if [t['module'] for t in targets]!=TARGETS:raise SystemExit('Unexpected window targets')
endpoints=[e for t in targets for e in t['endpoints']]
if endpoints!=review['endpoints'] or len(set(endpoints))!=12:raise SystemExit('Expected exact reviewed twelve endpoints')
controls=['gate.py','base_gate.py','runtime_inputs.py','composition_inputs.py','prior_reuse.py',
          'accepted_inputs.py','window_dependencies.py','window_reuse.py','handoff.json','reviewed-endpoints.json']
config={'schema':'p196-r75-window-retention-gate-v1','ready':True,'source_owner':88,'verification_owner':75,
 'ownership_authorization_event':2382,'repository':'taco-jpg/p196-algorithm',
 'original_cpp_blob':old['original_cpp_blob'],'controls':{name:sha(HERE/name) for name in controls},
 'targets':targets,'endpoints':endpoints,'project_dependencies':DEPENDENCIES,
 'own_dependency_targets':old['targets'][:2],'own_dependency_policy':old['policy'],
 'accepted_dependencies':{'root7':root7,'own':own},'policy':old['policy'],'runtime':old['runtime'],
 'reuse_window':None,'archives':{'runtime':old['archives']['runtime'],
 'root7':{'kind':'carrier_base64','format':'tar.gz',
   'path':PREFIX+'/composition-dependencies/accepted_norm_bounds_word64.tar.gz.b64',
   'sha256':root7['archive_sha256'],'download_limit_bytes':1<<20,'decoded_bytes':306559,'encoded_limit_bytes':1<<20},
 'own':{'kind':'artifact','format':'zip','artifact_id':own['artifact_id'],'run_id':own['run_id'],
   'source_commit':own['carrier_commit'],'sha256':own['artifact_sha256'],'download_limit_bytes':2<<20}}}
dependencies=inspect_dependencies(a.root7_archive,a.own_artifact,config)
reused=[]
if a.reuse_spec:
    spec=json.loads(a.reuse_spec.read_text());config['reuse_window']=spec
    config['archives'][spec['archive']]={'kind':'artifact','format':'zip','artifact_id':spec['artifact_id'],
       'run_id':spec['run_id'],'source_commit':spec['carrier_commit'],'sha256':spec['artifact_sha256'],
       'download_limit_bytes':64<<20}
    original=inspect_window_prior(a.reuse_artifact,spec,config,dependencies)
    reused=[r['module'] for r in original['modules']]
(HERE/'manifest.json').write_text(json.dumps(config,indent=2,sort_keys=True)+'\n')
msha=sha(HERE/'manifest.json')
(HERE/'workflow.yml.txt').write_text((HERE/'workflow-template.yml.txt').read_text().replace('MANIFEST_SHA',msha))
receipt={'status':'FROZEN_WINDOW_TARGETS_NOT_EXECUTED','native_processes_started':0,
 'source_owner':88,'verification_owner':75,'source_matches_reviewed_initial':matches,
 'project_dependencies':DEPENDENCIES,'dependency_objects':dependencies['objects'],
 'target_count':3,'endpoint_count':12,'reused_window_targets':reused,'new_native_stages_planned':3*(3-len(reused))+1,
 'dependency_compilations_planned':0,'dependency_replays_planned':0,
 'manifest_sha256':msha,'workflow_sha256':sha(HERE/'workflow.yml.txt')}
(HERE/'freeze-review.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,indent=2))
