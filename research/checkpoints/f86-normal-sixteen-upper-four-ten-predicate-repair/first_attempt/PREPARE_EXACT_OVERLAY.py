from pathlib import Path
import os,json,hashlib,shutil,ast
root=Path(__file__).resolve().parent
oldroot=Path('/workspace/scratch/cap-row39-object-overlay-0001')
module='NormalSixteenUpperFourTenExclusion'
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0');z=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):z+=len(b);s.update(b);g.update(b)
 assert z==n
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
objects=root/'objects';source=root/'source';attempt=root/'attempt_01'
assert not objects.exists() and not source.exists() and not attempt.exists()
objects.mkdir();source.mkdir();attempt.mkdir()
old=json.loads((oldroot/'EXACT_OBJECT_OVERLAY.json').read_text());native=json.loads((oldroot/'attempt_01/LEAN_VERIFICATION.json').read_text())
rows=[]
for item in old['module_path_and_whole_byte_bindings']:
 src=Path(item['overlay_path']);dst=objects/item['relative_path'];dst.parent.mkdir(parents=True,exist_ok=True)
 assert pin(src)==item['expected_binding'];os.link(src,dst);assert pin(dst)==item['expected_binding']
 rows.append({**item,'original_path':str(src),'overlay_path':str(dst),'binding':pin(dst),'transfer':'same_filesystem_hardlink','original_device':src.stat().st_dev,'overlay_device':dst.stat().st_dev,'original_inode':src.stat().st_ino,'overlay_inode':dst.stat().st_ino})
p=oldroot/'objects/NormalSixteenUpperFourSuccessor.olean';q=objects/p.name
assert pin(p)==native['object'];os.link(p,q)
rows.append({'module':'NormalSixteenUpperFourSuccessor','relative_path':p.name,'original_path':str(p),'expected_binding':native['object'],'role':'pinned_input','overlay_path':str(q),'binding':pin(q),'transfer':'same_filesystem_hardlink','original_device':p.stat().st_dev,'overlay_device':q.stat().st_dev,'original_inode':p.stat().st_ino,'overlay_inode':q.stat().st_ino,'authority':{'commit':'379b79a466697d45aa1c802cdaf6daf07e935d08','readback':'b224ccb6275abeeff368dacbdd9eedd6f3b5cb75'}})
sources=[]
for n in [module+'.lean',module+'Audit.lean']:
 p=root/n;q=source/n;shutil.copyfile(p,q);assert pin(p)==pin(q);sources.append({'original_path':str(p),'overlay_path':str(q),'binding':pin(p)})
receipt={'schema':1,'status':'DATA_ONLY_EXACT51_OBJECT_OVERLAY_PREPARED_NO_NATIVE','parent_checked_commit':'379b79a466697d45aa1c802cdaf6daf07e935d08','parent_checked_readback':'b224ccb6275abeeff368dacbdd9eedd6f3b5cb75','module_path_and_whole_byte_bindings':rows,'source_and_audit_copies':sources,'planned_lean_path':[str(objects),str(Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'))],'planned_output_object':str(objects/(module+'.olean')),'pinned_project_input_count':50,'separate_foundation_count':1,'total_objects':51,'source_only_pending_native':True,'stream_chunk_bytes':1048576,'parent_stages_rerun':0,'native_processes':0,'whole5145_runtime_equivalence':False}
(root/'EXACT_OBJECT_OVERLAY.json').write_text(json.dumps(receipt,indent=2)+'\n')
s=(oldroot/'attempt_01/verify_three_stages.py').read_text();original=s;ops=[]
def rep(a,b):
 global s
 assert s.count(a)==1,(a[:80],s.count(a));ops.append({'before':a,'after':b});s=s.replace(a,b,1)
rep("module='NormalSixteenUpperFourSuccessor'","module='"+module+"'")
rep("endpoint='same_u26_nine_one_nine_upper_four_successor'","endpoints=['same_zero_predecessor_double_high_impossible','same_u26_nine_one_nine_upper_four_excludes_ten']")
rep("'7883a292cb56c085320ea6b360d3a88efafe602b7e819b425532b66d0b7bc60b'",repr(pin(root/'EXACT_OBJECT_OVERLAY.json')['sha256']))
rep('assert len(rows)==50','assert len(rows)==51')
rep('assert len(deps)==49','assert len(deps)==50')
rep('assert 3 in allowed_affinity;cpu=3','assert 2 in allowed_affinity;cpu=2')
rep("'preferred':3,'allowed_before':allowed_affinity,'selected':cpu,'policy':'root_current_slot_cpu3'","'preferred':2,'allowed_before':allowed_affinity,'selected':cpu,'policy':'preferred_cpu2_if_allowed'")
oldupdate="report.update({'current_source_commit':'30836beab02d3c76a213e5a21a33f4a7fd2b865a','current_source_readback':'222211517a66ec62216b774851ca7fa5105d5473','prior_native_processes':4,'prior_combined_seconds':205.426634469,'source_proof_change':'four explicit Or injections only','root_current_sequential_slot_cpu':3,'accepted_parent_stages_rerun':0})"
rep(oldupdate,"report.update({'current_source_commit':None,'source_status_before_launch':'NEW_FIRST_COMPONENT_SOURCE','parent_checked_commit':'379b79a466697d45aa1c802cdaf6daf07e935d08','parent_checked_readback':'b224ccb6275abeeff368dacbdd9eedd6f3b5cb75','prior_native_processes':0,'prior_combined_seconds':0,'parent_consumed_combined_seconds':230.117341400,'accepted_parent_stages_rerun':0,'new_result':'Exclude U39=10/P39=0/Q39=10 through SAME-growing predecessor and exact double reflected cut contradiction.'})")
rep("def save():report_path.write_text(json.dumps(report,indent=2)+'\\n')","authority=json.loads((root/'NATIVE_SLOT_AUTHORITY.json').read_text());assert authority['authorized'] is True and authority['cpu']==cpu and authority['one_attempt_only'] is True\ndef save():report_path.write_text(json.dumps(report,indent=2)+'\\n')")
rep('for name in [endpoint]:','for name in endpoints:')
ast.parse(s);(attempt/'verify_three_stages.py').write_text(s);(attempt/'PRIOR_OVERLAY_WRAPPER.py.txt').write_text(original)
back=s
for op in reversed(ops):assert back.count(op['after'])==1;back=back.replace(op['after'],op['before'],1)
assert back==original
(attempt/'WRAPPER_DELTA.json').write_text(json.dumps({'schema':1,'baseline':pin(oldroot/'attempt_01/verify_three_stages.py'),'current':pin(attempt/'verify_three_stages.py'),'operations':ops,'whole_inverse_exact':True,'native_limits_unchanged':True,'status':'PREPARED_WAITING_ROOT_SEQUENTIAL_SLOT'},indent=2)+'\n')
(attempt/'NATIVE_SLOT_AUTHORITY.json').write_text(json.dumps({'schema':1,'authorized':False,'cpu':2,'one_attempt_only':True,'status':'PREPARED_WAITING_ROOT_SEQUENTIAL_SLOT','source':sources[0]['binding'],'audit':sources[1]['binding'],'no_native_launched':True},indent=2)+'\n')
print(json.dumps({'input_objects':len(rows),'source':sources[0]['binding'],'audit':sources[1]['binding'],'wrapper':pin(attempt/'verify_three_stages.py'),'overlay':pin(root/'EXACT_OBJECT_OVERLAY.json'),'inverse_groups':len(ops),'native':0}))
