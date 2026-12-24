"""Freeze one new composition target after validating all six existing dependencies.
No native invocation or remote action occurs here.
"""
from pathlib import Path
import argparse,hashlib,json,re,shutil,zipfile
from dependencies import inspect_root7,inspect_own

HERE=Path(__file__).resolve().parent
PREFIX='research/checkpoints/serotine75-k1-pairsum-20261224'
PACKET=PREFIX+'/composition-gate'
MODULE='P196.K1MaskNormalization.PairSumComposition'

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

p=argparse.ArgumentParser()
p.add_argument('--source',type=Path,required=True)
p.add_argument('--root7-archive',type=Path,required=True)
p.add_argument('--own-artifact',type=Path,required=True)
p.add_argument('--own-spec',type=Path,required=True)
a=p.parse_args()
own=json.loads(a.own_spec.read_text())
with zipfile.ZipFile(a.own_artifact) as z:old=json.loads(z.read('manifest.json'))
root7={'archive':'root7','archive_bytes':306559,
 'archive_sha256':'b673a5f674d6c1f331a07abbfbd49535eb0716317d534917070001d12165eb8c',
 'manifest_sha256':'46475b187e53c479ed7ad0ccc9588ccb0776bebf0e6613b00765ca10b343460f',
 'checkpoint_commit':'ffbe1ade06e1180f9224126783320072bd4fb139',
 'modules':['P196.K1MaskNormalization.Norm','P196.K1MaskNormalization.Bounds','P196.K1MaskNormalization.Word64']}
root7_report=inspect_root7(a.root7_archive,root7,old['runtime'])
own_report=inspect_own(a.own_artifact,own,old['targets'],old['runtime'],old['archives']['runtime'],old['policy'])
raw=a.source.read_text();namespace=re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
if len(namespace)!=1:raise SystemExit('Expected the exact composition namespace')
endpoints=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)
endpoints=[e if e.startswith(namespace[0]+'.') else namespace[0]+'.'+e for e in endpoints]
if len(endpoints)!=3 or len(set(endpoints))!=3:raise SystemExit('Expected exactly three composition endpoints')
dest=HERE/'sources/P196/K1MaskNormalization/PairSumComposition.lean.txt'
dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(a.source,dest)
target={'module':MODULE,'source_path':str(dest.relative_to(HERE)),'sha256':sha(dest),
        'bytes':dest.stat().st_size,'imports':re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw),'endpoints':endpoints}
controls=['gate.py','base_gate.py','runtime_inputs.py','composition_inputs.py','prior_reuse.py','dependencies.py']
config={'schema':'p196-r75-composition-only-gate-v1','ready':True,
 'repository':'taco-jpg/p196-algorithm','original_cpp_blob':old['original_cpp_blob'],
 'controls':{name:sha(HERE/name) for name in controls},'targets':[target],'endpoints':endpoints,
 'own_dependency_targets':old['targets'],'accepted_dependencies':{'root7':root7,'own':own},
 'policy':old['policy'],'runtime':old['runtime'],'archives':{'runtime':old['archives']['runtime'],
 'root7':{'kind':'carrier_base64','format':'tar.gz',
    'path':PREFIX+'/composition-dependencies/accepted_norm_bounds_word64.tar.gz.b64',
    'sha256':root7['archive_sha256'],'download_limit_bytes':1<<20,
    'decoded_bytes':root7['archive_bytes'],'encoded_limit_bytes':1<<20},
 'own':{'kind':'artifact','format':'zip','artifact_id':own['artifact_id'],'run_id':own['run_id'],
    'source_commit':own['carrier_commit'],'sha256':own['artifact_sha256'],'download_limit_bytes':4<<20}}}
(HERE/'manifest.json').write_text(json.dumps(config,indent=2,sort_keys=True)+'\n')
msha=sha(HERE/'manifest.json')
workflow=(HERE/'workflow-template.yml.txt').read_text().replace('MANIFEST_SHA',msha)
(HERE/'workflow.yml.txt').write_text(workflow)
review={'status':'FROZEN_COMPOSITION_TARGET_NOT_EXECUTED','source_sha256':target['sha256'],
 'source_bytes':target['bytes'],'target_count':1,'target_endpoint_count':3,'accepted_dependency_modules':6,
 'accepted_original_dependency_endpoints':32,'new_native_processes_started':0,'new_native_stages_planned':3,
 'manifest_sha256':msha,'workflow_sha256':sha(HERE/'workflow.yml.txt'),
 'root7_validation_status':root7_report['status'],'own_validation_status':own_report['status'],
 'original_Norm_warningAsError':False,'dependency_compilations_planned':0,'dependency_replays_planned':0}
(HERE/'freeze-review.json').write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps(review,indent=2))
