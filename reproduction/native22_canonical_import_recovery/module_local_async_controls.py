import ast,hashlib,importlib.util,json,shutil,subprocess,zipfile
from pathlib import Path
base=Path('/workspace/scratch/41adaf5a294f/publication_common_repair')
new=base/'attempt5'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
p=module('repair_module_context',new/'repair_imports.py')
h=module('accepted_transfer_reviewed',base/'attempt4/transport_control/accepted_object_transfer.py')
plan=json.loads((new/'plan.json').read_text())
inv=json.loads((base/'attempt4/transport_control/inventory.json').read_text())
records={x['module']:x for x in inv['modules']}
test=new/'transport_control';test.mkdir()
download=test/'downloads';download.mkdir()
previous=download/'prior-common-repair'
archive=base/'archives/P196_Canonical_Import_Recovery_Attempt4_51633927644.zip'
assert sha(archive)==plan['resume_from']['artifact_sha256']
with zipfile.ZipFile(archive) as z:
    for info in z.infolist():
        if info.filename.startswith('common-import-recovery/'):
            target=previous/info.filename
            target.parent.mkdir(parents=True,exist_ok=True)
            if not info.is_dir():target.write_bytes(z.read(info))
previous=previous/'common-import-recovery'
prior=json.loads((previous/'repair_receipt.json').read_text())
root=test/'root';root.mkdir()
(root/'lean').mkdir()
shutil.copyfile(base/'attempt4/transport_control/root/lean/lean-toolchain',root/'lean/lean-toolchain')
originals={}
for row in prior['completed']:
    for f in row['files']:
        dst=root/f['cache_path'];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(previous/f['artifact_member'],dst)
    old=row['prior_acceptance']
    if old:
        mod=row['module'];files={'.olean':previous/next(f['artifact_member'] for f in row['files'] if f['cache_path'].endswith('.olean')),'.trace':previous/old['historical_trace_artifact_member']}
        identities={'module'+k:{'bytes':v.stat().st_size,'sha256':sha(v)} for k,v in files.items()}
        originals[mod]={'expected':{'accepted_key':old['accepted_key']},'report_sha256':old['primary_report_sha256'],'identities':identities,'files':{'module'+k:v for k,v in files.items()}}
out=test/'restored';out.mkdir()
record={}
p.restore_completed_prefix(root,out,plan,inv,records,h,originals,record,download)
assert len(record['completed'])==11
assert [x['module'] for x in record['completed']]==plan['recovery_order'][:11]
invalidated=plan['invalidate_prior_build_context']['modules']
assert [x['module'] for x in record['restored_cache_prefix']['invalidated_build_context']]==invalidated
for row in record['completed']:p.check_files(root,row['files'])
for mod in invalidated:
    mandatory,optional=p.paths_for(mod,False)
    for path in mandatory+optional:
        target=root/path
        if mod in originals and target.suffix in ('.olean','.trace'):
            assert target.exists()
        else:assert not target.exists(),str(target)
    if mod in originals:
        q=h.object_paths(root,mod)
        assert h.replay_key((root/'lean/lean-toolchain').read_bytes(),q['.olean'],q['.trace'])==originals[mod]['expected']['accepted_key']
old=(base/'attempt4/repair_imports.py').read_text();s=(new/'repair_imports.py').read_text()
for e in reversed(json.loads((new/'producer_inverse_edits.json').read_text())):
    assert s.count(e['after'])==1
    s=s.replace(e['after'],e['before'])
assert s==old
ast.parse((new/'repair_imports.py').read_text())
import yaml
w=yaml.safe_load((new/'workflow.yml').read_text())
for job in w['jobs'].values():
    for step in job['steps']:
        assert not ('uses' in step and 'run' in step)
        if 'run' in step:subprocess.run(['bash','-n'],input=step['run'],text=True,check=True)
calls=[s for job in w['jobs'].values() for s in job['steps'] if 'run' in s and 'repair_imports.py' in s['run']]
assert len(calls)==2
# Both overlays preserve every canonical TOML field.
old_overlay=(previous/'single_worker_lakefile.toml').read_bytes()
canonical=old_overlay.split(b'\n',1)[1]
(root/'lean/lakefile.toml').write_bytes(canonical)
default=p.scheduling_overlay(root,out,False);sync=p.scheduling_overlay(root,out,True)
import tomllib
assert tomllib.loads(default.read_text())['weakLeanArgs']==['-j1']
assert tomllib.loads(sync.read_text())['weakLeanArgs']==['-j1','-DElab.async=false']
result={'schema':'p196-module-local-async-resume-controls-v1','status':'PASS_EXACT_INVALIDATION_AND_SOURCE_WORKFLOW_CONTROLS','producer_sha256':sha(new/'repair_imports.py'),'plan_sha256':sha(new/'plan.json'),'workflow_sha256':sha(new/'workflow.yml'),'prior_receipt_sha256':sha(previous/'repair_receipt.json'),'reused_products':11,'invalidated_modules':invalidated,'exact_prior_descendant_closure':True,'original_accepted_object_restored_for_invalidated_target':True,'old_products_losslessly_retained':True,'inverse_source_reconstruction':True,'python_ast':True,'yaml_and_shell_blocks':True,'both_phase_invocations_pinned':True,'two_overlay_meaning_checks':True,'P196_compilations':0,'official_replays':0,'ledger_writes':0,'new_acceptance':False}
(new/'controls.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
