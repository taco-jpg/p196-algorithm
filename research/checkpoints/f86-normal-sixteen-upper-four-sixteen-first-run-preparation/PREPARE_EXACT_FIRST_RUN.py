from pathlib import Path
import os, json, hashlib, shutil, ast

root = Path(__file__).resolve().parent
oldroot = Path('/workspace/scratch/cap-normal-sixteen-upper-four-ten-exclusion-0002')
module = 'NormalSixteenUpperFourSixteenExclusion'

def pin(p):
    p = Path(p)
    n = p.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(n).encode() + b'\0')
    seen = 0
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            seen += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    assert seen == n
    return {'bytes':n,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}

objects = root/'objects'
source = root/'source'
attempt = root/'attempt_01'
assert not objects.exists() and not source.exists() and not attempt.exists()
objects.mkdir()
source.mkdir()
attempt.mkdir()
old = json.loads((oldroot/'EXACT_OBJECT_OVERLAY.json').read_text())
native = json.loads((oldroot/'attempt_01/LEAN_VERIFICATION.json').read_text())
source_bindings = json.loads((root/'PARENT_AND_INTERFACE_BINDINGS.json').read_text())
assert native['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert old['total_objects'] == 51 and old['pinned_project_input_count'] == 50
rows = []
for item in old['module_path_and_whole_byte_bindings']:
    src = Path(item['overlay_path'])
    dst = objects/item['relative_path']
    dst.parent.mkdir(parents=True,exist_ok=True)
    assert pin(src) == item['expected_binding']
    os.link(src,dst)
    assert pin(dst) == item['expected_binding']
    rows.append({**item,'original_path':str(src),'overlay_path':str(dst),
                 'binding':pin(dst),'transfer':'same_filesystem_hardlink',
                 'original_device':src.stat().st_dev,'overlay_device':dst.stat().st_dev,
                 'original_inode':src.stat().st_ino,'overlay_inode':dst.stat().st_ino})
p = oldroot/'objects/NormalSixteenUpperFourTenExclusion.olean'
q = objects/p.name
assert pin(p) == native['object']
os.link(p,q)
assert pin(q) == native['object']
rows.append({'module':'NormalSixteenUpperFourTenExclusion','relative_path':p.name,
             'original_path':str(p),'expected_binding':native['object'],'role':'pinned_input',
             'overlay_path':str(q),'binding':pin(q),'transfer':'same_filesystem_hardlink',
             'original_device':p.stat().st_dev,'overlay_device':q.stat().st_dev,
             'original_inode':p.stat().st_ino,'overlay_inode':q.stat().st_ino,
             'authority':{'commit':'2abdd342611d1cb378f8a813fa6f319811132a7b',
                          'readback':'bc813d291d083a0e7008d5a7218e328acc6d61cc'}})
assert len(rows) == 52 and sum(r['role']=='pinned_input' for r in rows) == 51
assert len({r['relative_path'] for r in rows}) == 52
sources = []
for filename,expected in [(module+'.lean',source_bindings['source']),
                          (module+'Audit.lean',source_bindings['audit'])]:
    p = root/filename
    q = source/filename
    assert pin(p) == expected
    shutil.copyfile(p,q)
    assert pin(q) == expected
    sources.append({'original_path':str(p),'overlay_path':str(q),'binding':expected})
receipt = {'schema':1,'status':'DATA_ONLY_EXACT52_OBJECT_OVERLAY_NO_NATIVE',
           'source_commit':'6d8fd0b465d057c52a3a2d124c6ab67fa10af6cf',
           'source_readback':'f6d14c81aba8847f618a6f0a927cc4fcca12442f',
           'parent_checked_commit':'2abdd342611d1cb378f8a813fa6f319811132a7b',
           'parent_checked_readback':'bc813d291d083a0e7008d5a7218e328acc6d61cc',
           'parent_native_report':pin(oldroot/'attempt_01/LEAN_VERIFICATION.json'),
           'parent_overlay':pin(oldroot/'EXACT_OBJECT_OVERLAY.json'),
           'module_path_and_whole_byte_bindings':rows,'source_and_audit_copies':sources,
           'planned_lean_path':[str(objects),'/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'],
           'planned_output_object':str(objects/(module+'.olean')),
           'pinned_project_input_count':51,'separate_foundation_count':1,'total_objects':52,
           'result_object_in_addition_to_inputs':1,'source_only_pending_native':True,
           'stream_chunk_bytes':1048576,'parent_stages_rerun':0,'native_processes':0,
           'whole5145_runtime_equivalence':False,'current_prior_attempts':0,
           'current_prior_seconds':0,'parent_cumulative_seconds':31.228718316,
           'earlier_row39_cumulative_seconds_separate':230.117341400}
with (root/'EXACT_OBJECT_OVERLAY.json').open('x') as f:
    f.write(json.dumps(receipt,indent=2)+'\n')

original = (oldroot/'attempt_01/verify_three_stages.py').read_text()
s = original
ops = []
def rep(before,after):
    global s
    assert s.count(before) == 1, (before[:100],s.count(before))
    ops.append({'before':before,'after':after})
    s = s.replace(before,after,1)

rep("module='NormalSixteenUpperFourTenExclusion'", "module='"+module+"'")
rep("endpoints=['same_zero_predecessor_double_high_impossible','same_u26_nine_one_nine_upper_four_excludes_ten']",
    "endpoints=['same_one_predecessor_reflected_one_zero_one_impossible','same_u26_nine_one_nine_upper_four_excludes_sixteen']")
rep("'d9bdd601f9de396c7c79ed39761d5a661a4cbb34b65932541d079f18087ba050'",
    repr(pin(root/'EXACT_OBJECT_OVERLAY.json')['sha256']))
rep('assert len(rows)==51','assert len(rows)==52')
rep('assert len(deps)==50','assert len(deps)==51')
start = s.index("report.update({'current_source_commit':")
end = s.index('\n',start)
rep(s[start:end],
    "report.update({'current_source_commit':'6d8fd0b465d057c52a3a2d124c6ab67fa10af6cf','current_source_readback':'f6d14c81aba8847f618a6f0a927cc4fcca12442f','source_status_before_launch':'SOURCE_ONLY_FIRST_ATTEMPT_PENDING','parent_checked_commit':'2abdd342611d1cb378f8a813fa6f319811132a7b','parent_checked_readback':'bc813d291d083a0e7008d5a7218e328acc6d61cc','prior_native_processes':0,'prior_combined_seconds':0,'parent_consumed_combined_seconds':31.228718316,'earlier_row39_consumed_combined_seconds_separate':230.117341400,'accepted_parent_stages_rerun':0,'pinned_project_input_count':len(deps),'separate_foundation_count':1,'total_input_object_count':len(rows),'result_object_in_addition_to_inputs':1,'new_result':'Exclude Q39=16 through SAME P_i=1 and reflected101 continuation; retain full actual51 parent and six correlated rows.'})")
rep("'prior_failure_cause':'UNESTABLISHED'", "'prior_failure_cause':None")
ast.parse(s)
with (attempt/'verify_three_stages.py').open('x') as f:f.write(s)
with (attempt/'PRIOR_CHECKED_WRAPPER.py.txt').open('x') as f:f.write(original)
back = s
for op in reversed(ops):
    assert back.count(op['after']) == 1
    back = back.replace(op['after'],op['before'],1)
assert back == original
delta = {'schema':1,'status':'PREPARED_UNEXECUTED_CURRENT_BINDINGS_ONLY',
         'baseline':pin(oldroot/'attempt_01/verify_three_stages.py'),
         'current':pin(attempt/'verify_three_stages.py'),'operations':ops,
         'whole_inverse_exact':True,'native_commands_and_limits_unchanged':True,
         'native_processes':0,'first_attempt_only':True,'prior_current_failures':0}
with (attempt/'WRAPPER_DELTA.json').open('x') as f:f.write(json.dumps(delta,indent=2)+'\n')
authority = {'schema':1,'authorized':False,'cpu':2,'one_attempt_only':True,
             'status':'WAITING_ROOT_EXACT_CLAIM_AND_SEQUENTIAL_SLOT',
             'task':None,'source_commit':receipt['source_commit'],
             'source_readback':receipt['source_readback'],'source':sources[0]['binding'],
             'audit':sources[1]['binding'],'overlay':pin(root/'EXACT_OBJECT_OVERLAY.json'),
             'project_inputs':51,'separate_foundation':1,'total_inputs':52,
             'no_native_launched':True,'Root_queue':'Audit two attempts, then Uniform following-lower-nine, then this candidate.'}
with (attempt/'NATIVE_SLOT_AUTHORITY.json').open('x') as f:f.write(json.dumps(authority,indent=2)+'\n')
print(json.dumps({'source':sources[0]['binding'],'audit':sources[1]['binding'],
                  'overlay':pin(root/'EXACT_OBJECT_OVERLAY.json'),
                  'wrapper':pin(attempt/'verify_three_stages.py'),
                  'inverse_groups':len(ops),'project_inputs':51,'foundation':1,
                  'total_inputs':52,'native':0,'authority':False}))
