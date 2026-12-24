#!/usr/bin/env python3
"""Finalize actual parent-selected compile_once profile; local files only."""
import ast
import json
from pathlib import Path
from types import SimpleNamespace
from portable_common import LIMITS, file_sha, pin, require, save_json, verify

root=Path(__file__).resolve().parent
p=json.loads((root/'pins.json').read_text())
require(p['preparation_hold'] is True,'candidate already released')
review=json.loads((root/'independent_review.json').read_text())
require(review['status']=='PASS_STATIC_REVIEW_NO_NATIVE','independent review required')
for name in ['runner.py','portable_common.py','runtime_reuse.py']:
    require(review['code_sha256'][name]==file_sha(root/name),'reviewed code identity')
for row in p['targets']:
    verify(root/row['source_file'],row['source'])
    verify(root.parent/'lean'/Path(row['module'].replace('.','/')).with_suffix('.lean'),row['source'])
history=root/'history'; history.mkdir(exist_ok=True)
old=history/('pins.before_release.'+file_sha(root/'pins.json')+'.json')
if not old.exists(): old.write_bytes((root/'pins.json').read_bytes())
p.update(mode19963='compile_once',accepted19963=None,
    local022_disposition='WITHDRAWN_BEFORE_HOSTED_EXECUTION',preparation_hold=False,
    coordination_reference='Serotine event1311 at2026-12-24T19:30:13Z; requestId r60-withdraw-unclaimed-native022-for-hosted-first10-20261224; source checkpoints18614f7d/3ae1851a',
    resource_limits=LIMITS,independent_review={'file':'independent_review.json',**pin(root/'independent_review.json')})
names=list(p['prepared_files'])+['independent_review.json','finalize_selected_profile.py','research-r60-native22-first10.yml.example']
p['prepared_files']={name:pin(root/name) for name in dict.fromkeys(names)}
save_json(root/'pins.json',p)
sha=file_sha(root/'pins.json'); (root/'pins.json.sha256').write_text(sha+'\n')
text=(root/'research-r60-native22-first10.yml.example').read_text()
require(text.count('REVIEW_REQUIRED_FINAL_PINS_SHA256')==2,'workflow placeholders')
text=text.replace('REVIEWED_PINS_SHA256: REVIEW_REQUIRED_FINAL_PINS_SHA256','REVIEWED_PINS_SHA256: '+sha)
workflow=root/'research-r60-native22-first10.yml'; workflow.write_text(text)
for name in p['prepared_files']:
    if name.endswith('.py'): ast.parse((root/name).read_text(),filename=name)
import runner
calls=[]
def blocked(*args,**kwargs):
    calls.append(True); raise AssertionError('native/network forbidden during preparation')
runner.subprocess.Popen=blocked
runner.urllib.request.OpenerDirector.open=blocked
args=SimpleNamespace(pins=str(root/'pins.json'),work=str(root/'unused_work'),output=str(root/'unused_output'),execute=True,pins_sha256=sha)
gate=runner.Gate(args); gate.preflight(); require(not calls,'zero native/network attempts')
save_json(root/'candidate_validation.json',{'status':'PASS_SOURCE_AND_CONTROL_PREFLIGHT_NO_NATIVE',
    'source_count':10,'endpoint_count':190,'mode19963':'compile_once','pins':pin(root/'pins.json'),
    'independent_review':pin(root/'independent_review.json'),'actual_subset_restore':pin(root/'archive_restore_check.json'),
    'source_hashes_unchanged':True,'native_or_network_attempts':0,'new_Lean_results_verified':False})
files=['pins.json','pins.json.sha256','README.md','first10-accepted-dependencies.tar.gz','first10_dependency_manifest.json',
       'candidate_validation.json','archive_restore_check.json']+list(p['prepared_files'])
save_json(root/'publication_files.json',{'branch':'research/serotine60-native22-first10-20261224',
    'checkpoint_prefix':'research/checkpoints/serotine60-native22-19912-19975/hosted_first10',
    'checkpoint_files':[{'local':name,**pin(root/name)} for name in dict.fromkeys(files)],
    'workflow':{'local':workflow.name,'remote':'.github/workflows/research-r60-native22-first10.yml',**pin(workflow)},
    'pins':pin(root/'pins.json'),'full_dependency_archive_excluded':True,'remote_mutations':0,'native_runs':0})
print(json.dumps({'pins':pin(root/'pins.json'),'workflow':pin(workflow),'publication_manifest':pin(root/'publication_files.json'),
                  'native_runs':0,'remote_mutations':0},indent=2))
