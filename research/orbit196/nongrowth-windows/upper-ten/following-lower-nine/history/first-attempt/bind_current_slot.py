from pathlib import Path
import json,hashlib,shutil,os,time

r=Path(__file__).resolve().parent
def fp(path):
    path=Path(path);n=path.stat().st_size;a=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb')as f:
        for b in iter(lambda:f.read(1048576),b''):a.update(b);g.update(b)
    return {'bytes':n,'sha256':a.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def save(n,x):(r/n).write_text(json.dumps(x,indent=2)+'\n')
assert 3 in os.sched_getaffinity(0)
assert not (r/'LEAN_VERIFICATION.json').exists() and not (r/'ROOT_FIRST_RUN_AUTHORIZATION.json').exists()
authority=Path('/workspace/scratch/root468-upperten-following-lower-authority153.json')
a=json.loads(authority.read_text())
assert a['source_commit']=='b06c992312ba606c7a91611d08afa89a05fa65a5'
assert a['readback_commit']=='73ef5d2c888a1db08a2b40bc8175ed17376f142d'
assert a['claim']['taskId']=='p196-f86-upperten-following-lower-nine-full51' and a['claim']['agentNumber']==468 and a['claim']['fence']==1
assert a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
shutil.copyfile(authority,r/'ROOT_SCOPE_AUTHORITY.json')
hist=r/'history/prelaunch_CPU8';hist.mkdir(parents=True,exist_ok=True)
for n in ['verify_three_stages_streaming.py','NATIVE_SLOT_STATUS.json']:
    assert not(hist/n).exists();shutil.copyfile(r/n,hist/n)
f=r/'verify_three_stages_streaming.py';before=f.read_text()
old='cpu = 8 if 8 in os.sched_getaffinity(0) else min(os.sched_getaffinity(0))'
new='cpu = 3\nassert cpu in os.sched_getaffinity(0)'
assert before.count(old)==1
f.write_text(before.replace(old,new));assert f.read_text().replace(new,old)==before
source=fp(r/'UpperTenLowerNineSuccessor.lean');audit=fp(r/'UpperTenLowerNineSuccessorAudit.lean')
assert source['sha256']=='d476126b2e60caa75fcb72bc019773631724adf5aa5e8a4129ace56414144245'
assert audit['sha256']=='18006ffa169f43f0b4ecfc22e645b501d76cfcb5ced92d3e144a8a6f5491646a'
save('CURRENT_CPU3_EXECUTION_DELTA.json',{'schema':1,'authority':fp(r/'ROOT_SCOPE_AUTHORITY.json'),'root_message_authority':'Root468 released exactly one first three-stage attempt after both Audit attempts closed, with CPU3 explicitly selected.','before':fp(hist/f.name),'after':fp(f),'operations':[{'before':old,'after':new}],'whole_inverse':True,'selected_cpu':3,'available_cpus':sorted(os.sched_getaffinity(0)),'no_fallback_cpu':True,'resource_caps_unchanged':a['limits'],'source':source,'audit':audit,'source_audit_changed':False,'prior_same_component_native_processes':0,'native_launches_during_binding':0})
release={'schema':1,'native_attempts_authorized':1,'consumed':False,'source_sha256':source['sha256'],'audit_sha256':audit['sha256'],'source_commit':a['source_commit'],'readback_commit':a['readback_commit'],'actual_root_authority':a,'authority_binding':fp(r/'ROOT_SCOPE_AUTHORITY.json'),'current_runner':fp(f),'selected_cpu':3,'resource_limits':a['limits'],'old_stage_reruns':0,'prepared_unix_ns':time.time_ns()}
save('ROOT_FIRST_RUN_AUTHORIZATION.json',release)
save('NATIVE_SLOT_STATUS.json',{'schema':1,'status':'ROOT_CURRENT_ONE_FIRST_ATTEMPT_AUTHORIZED','native_processes':0,'selected_cpu':3,'authority_file':'ROOT_SCOPE_AUTHORITY.json','authorization_file':'ROOT_FIRST_RUN_AUTHORIZATION.json','source':source,'audit':audit,'retained_history':'history/prelaunch_CPU8','review_gate_complete':{'main':'1521daaf1e5ff6af6ae3b03ce9ae8e819166bcc5','readback':'5945a1c7b2ad5e7e1eafd809bbd92ba46f7efe47'},'no_accepted_parent_stage_repeated':True})
print(json.dumps({'status':'BOUND_CURRENT_CPU3_ONE_FIRST_ATTEMPT','runner':fp(f),'source':source,'audit':audit,'native_processes':0}))
