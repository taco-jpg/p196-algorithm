"""File-only immutable fixture preparation. No subprocess or native operation."""
from pathlib import Path
import hashlib
import json
import os
import stat
import time

root=Path(__file__).resolve().parent
data=json.loads((root/'INPUT.json').read_text())
assert data['state']=='DISABLED_FIXTURES_ONLY'
assert all(data[k] is None for k in ['generic_runner','generic_plan','manager_allocation','root_activation'])


def digest(path):
    path=Path(path)
    size=path.stat().st_size
    sha=hashlib.sha256()
    git=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with path.open('rb') as inp:
        while True:
            block=inp.read(1024*1024)
            if not block:break
            sha.update(block);git.update(block)
    return {'bytes':size,'sha256':sha.hexdigest(),'git_blob':git.hexdigest()}


verified={}
links=[]
def link_exact(record,destination,role):
    source=Path(record['path'])
    before=source.stat()
    if str(source) not in verified:
        observed=digest(source)
        for key in ['bytes','sha256','git_blob']:
            assert observed[key]==record[key],(str(source),key,observed[key],record[key])
        verified[str(source)]=observed
    destination.parent.mkdir(parents=True,exist_ok=True)
    os.link(source,destination)
    after=source.stat();target=destination.stat()
    assert (before.st_dev,before.st_ino,before.st_size)==(target.st_dev,target.st_ino,target.st_size)
    assert before.st_mode==after.st_mode
    item={'role':role,'path':str(destination),'from':str(source),**verified[str(source)],
          'materialization':'HARD_LINK','same_device_inode':True,
          'input_mode_retained':oct(stat.S_IMODE(after.st_mode)),
          'file_write_policy':'READ_ONLY_INPUT; no source/provider compilation or file mutation authorized',
          'filesystem_file_mode_changed':False}
    links.append(item)
    return item


providers={p['module']:p for p in data['accepted_providers']}
slots=[]
for target in data['targets']:
    base=root/target['slot']
    base.mkdir(exist_ok=False)
    rel=Path(*target['module'].split('.'))
    source=link_exact(target['source'],base/'sources'/rel.with_suffix('.lean'),'selected_source')
    audit=link_exact(target['audit'],base/'audit/ImportedAudit.lean','selected_full_audit')
    closure=[]
    for module in target['providers']:
        p=providers[module];p_rel=Path(*module.split('.'))
        ps=link_exact(p['source'],base/'sources'/p_rel.with_suffix('.lean'),'accepted_provider_source')
        po=link_exact(p['object'],base/'fixtures/objects'/p_rel.with_suffix('.olean'),'accepted_provider_object')
        closure.append({'module':module,'source':ps,'object':po,'acceptance':p['acceptance']})
    pending=None
    if 'pending_provider' in target:
        p=target['pending_provider'];p_rel=Path(*p['module'].split('.'))
        ps=link_exact(p['source'],base/'sources'/p_rel.with_suffix('.lean'),'pending_verified_provider_source')
        pending_path=base/'fixtures/objects'/p_rel.with_suffix('.olean')
        pending_path.parent.mkdir(parents=True,exist_ok=True)
        assert not pending_path.exists()
        pending={'module':p['module'],'source':ps,'object':None,
                 'intended_object_path':str(pending_path),'verification_result':None,
                 'state':'MISSING_UNTIL_EXACT_BOUND_THREE_STAGE_VERIFICATION',
                 'required':p['required']}
    output=base/'outputs'/rel.with_suffix('.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    assert not output.exists()
    # Protect newly created fixture directories without changing shared input inodes.
    for tree in [base/'sources',base/'audit',base/'fixtures']:
        for path in sorted(tree.rglob('*'),reverse=True):
            if path.is_dir():path.chmod(0o555)
        tree.chmod(0o555)
    descriptor={'schema':'direct386-disabled-native-fixture-slot-v1','state':'DISABLED',
                'module':target['module'],'source':source,'audit':audit,
                'accepted_closure':closure,'pending_provider':pending,
                'output_object':{'path':str(output),'identity':None,'exists':False},
                'endpoints':target['endpoints'],'full_arities':target['full_arities'],
                'runtime_reference':data['runtime_reference'],
                'proposed_environment':{'LEAN_SYSROOT':data['runtime_reference']['sysroot'],
                    'LEAN_PATH':str(base/'outputs')+':'+str(base/'fixtures/objects')},
                'proposed_cwd':{'compile_and_default_checker':str(base/'sources'),'full_audit':str(base/'audit')},
                'generic_runner':None,'generic_plan':None,'manager_allocation':None,'root_activation':None,
                'independent_review':None,'native_operator':370,
                'current_preparation_native_invocations':0,'accepted_provider_replays':0,
                'readonly_qualification':'Input role is read-only; shared file modes are preserved. Own fixture directories are mode0555. Existing644 file modes are disclosed, not claimed immutable against privileged writes.'}
    with (base/'FIXTURE.json').open('x') as out:out.write(json.dumps(descriptor,indent=2)+'\n')
    slots.append({'slot':target['slot'],'path':str(base/'FIXTURE.json'),**digest(base/'FIXTURE.json')})
receipt={'schema':'direct386-two-target-fixture-materialization-v1','status':'DISABLED_FIXTURES_MATERIALIZED',
         'timestamp_unix_ns':time.time_ns(),'input':{'path':str(root/'INPUT.json'),**digest(root/'INPUT.json')},
         'materializer':{'path':str(Path(__file__)),**digest(Path(__file__))},
         'slots':slots,'links':links,'unique_input_files_hashed':len(verified),
         'native_processes':0,'controller_calls':0,'accepted_provider_replays':0,'source_review_replays':0,
         'allocation':None,'activation':None,'source_or_object_changes':0,
         'binary_uploads':0,'binary_custody':'Existing accepted local/portable custody reused; this record creates no new remote binary identity.'}
with (root/'MATERIALIZATION.json').open('x') as out:out.write(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'slots':slots,'hard_links':len(links),
                  'unique_input_files_hashed':len(verified),'native_processes':0}))
