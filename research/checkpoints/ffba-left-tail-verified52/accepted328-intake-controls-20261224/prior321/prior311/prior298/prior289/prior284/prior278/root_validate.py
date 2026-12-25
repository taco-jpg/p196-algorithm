from pathlib import Path
import ast,hashlib,json,zipfile
p=Path('/dev/shm/p196_ffba278_recovery/accepted278_intake_preparation')
w=Path('/workspace/scratch/ffba608bf883')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((p/'intake_reuse278.py').read_bytes())=='5c37a2ce2e4bd0a6dacc65d9d92f58de5184528a6568e5bac357e125a14c503c'
control=json.loads((p/'control_manifest.json').read_text())
for name,row in control['files'].items():
 raw=(p/name).read_bytes()
 assert sha(raw)==row['sha256'] and len(raw)==row['bytes'],name
 if name.endswith('.py'):ast.parse(raw)
assert len(control['files'])==50
core=json.loads((p/'accepted278_core.json').read_text())
old=json.loads((w/'remote_validation/accepted270_intake_preparation/accepted270_core.json').read_text())['pairs']
manifest=json.loads((w/'remote_validation/completion12_source/manifest.json').read_text())
source={r['module']:r for r in manifest['targets']}
gate=json.loads((w/'provenance/completion12_terminal_51655579941/gate.json').read_text())
passed=[r for r in gate['targets'] if r['status']=='PASSED']
expected=old+[{'module':r['module'],'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'imports':source[r['module']]['imports']} for r in passed]
assert core['pairs']==expected and len(expected)==278
assert core['whole_original_gate_passed'] is False
assert len(passed)==8 and sum(len(r['endpoints']) for r in passed)==17
oldfiles={r['path'].split('accepted270-intake-controls-20261224/',1)[1]:r['content'].encode() for r in json.loads((w/'remote_validation/accepted270_tree_elements.json').read_text())['tree']}
for a,b in [('review.json','root_independent_review.json'),('validation.json','root_independent_validation.json')]:
 oldfiles[b]=(w/'provenance/accepted270_intake_root_review'/a).read_bytes()
assert len(oldfiles)==42
for name,raw in oldfiles.items():assert (p/'prior270'/name).read_bytes()==raw,name
z=p.parent/'P196_Completion12_Accepted8_51655579941.zip'
assert sha(z.read_bytes())=='34c0516a4e329220ba35b90e6e36cca4b2261d15301f354bfe915d1be4a768f5'
cfg=json.loads((p/'cohort_binding.json').read_text())
with zipfile.ZipFile(z) as archive:
 assert json.loads(archive.read('original_artifact/new_target_gate/receipt.json'))==gate
 for name,pin in cfg['cohort']['files'].items():
  raw=archive.read('original_artifact/'+pin['member'])
  assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes'],name
 for name,pin in cfg['prior_history_members'].items():
  raw=archive.read('original_artifact/'+name)
  assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes'],name
 for row in expected:
  raw=archive.read('original_artifact/lean/'+row['module'].replace('.','/')+'.lean')
  assert sha(raw)==row['source_sha256'],row['module']
 for row in passed:
  raw=archive.read('original_artifact/lean/'+row['module'].replace('.','/')+'.olean')
  assert sha(raw)==row['object_sha256'],row['module']
seen=set()
for r in expected:
 assert r['module'] not in seen
 assert all(not d.startswith('P196.') or d in seen for d in r['imports'])
 seen.add(r['module'])
report={'schema':'p196-exact278-root-source-and-data-review/v1','status':'PASS_STATIC_CODE_AND_ORIGINAL_BYTE_BINDING_ONLY','frozen_control_files':51,'unchanged_prior270_files':42,'prior_history_members':375,'independently_rederived_pairs':278,'original_accepted_additions':8,'original_endpoint_audits':17,'actual_original_gate_binding':True,'all278_source_bytes_checked':True,'new8_object_bytes_checked':True,'imports_ordered':True,'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'new_queries':0,'p196_decided':False}
out=Path(__file__).parent/'validation.json';out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
