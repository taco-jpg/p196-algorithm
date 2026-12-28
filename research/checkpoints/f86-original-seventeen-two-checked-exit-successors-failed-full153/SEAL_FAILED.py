from pathlib import Path
from decimal import Decimal
import hashlib, json, os

B=Path(__file__).resolve().parent
P=B/'failed_packet'
def read(p): return json.loads(Path(p).read_text())
def fp(p):
    b=Path(p).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
run=read(B/'target_12/RUN.json')
assert run['status']=='FAILED_COMPILE'
assert len(run['stages'])==1
stage=run['stages'][0]
assert stage['stage']=='compile' and stage['returncode']==-9 and stage['timed_out'] is False
assert stage['timing']['timeout_cleanup_entered'] is False
assert stage['timing']['phases']['cleanup_start_ns'] is None
assert stage['timing']['phases']['cleanup_end_ns'] is None
assert Decimal(run['same_theorem_cumulative_recorded_wall_seconds'])==Decimal('597.446246239997')
assert Decimal(run['same_theorem_remaining_recorded_wall_seconds'])==Decimal('602.553753760003')
assert stage['effective_limits']['wall_seconds']==1198.0
assert fp(B/'target_12/compile.log')==stage['log'] and stage['log']['bytes']==0
assert fp(B/'target_12/compile.resource.json')==stage['resource']
assert fp(B/'RUN_TARGET_LOCAL.py')==run['wrapper']
assert fp(B/'FIVE_LOCAL_AUTHORITY.json')==run['authority']
assert fp(B/'CURRENT_TARGET_SOURCE.lean.txt')==run['source']
assert fp(B/'CURRENT_TARGET_AUDIT.lean.txt')==run['audit']
assert stage['postcheck']==run['input_scope']
assert run['input_scope']['total_input_objects']==226
assert run['input_scope']['standard_objects']==1471
assert run['input_scope']['runtime_components']==5
obj=B/'objects'/(run['module'].replace('.','/')+'.olean')
assert not obj.exists() and not run.get('object')
assert not P.exists(),'Failure packet already exists; inspect saved result instead of resealing.'
selected=[p for p in B.rglob('*') if p.is_file() and B/'objects' not in p.parents and P not in p.parents and B/'packet' not in p.parents]
P.mkdir()
for src in selected:
    dst=P/src.relative_to(B);dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
summary={
 'schema':1,'status':'FAILED_ORIGINAL153_COMPILE_SIGKILL_EMPTY_LOG',
 'selected_source_commit':'3629bea6544b29515a2b8036f68a59fbde30c65d',
 'verified_prelaunch':'12fe7d933362bf785c3cfb347879ba97453aaf74',
 'genuine_source_review':'1521daaf1e5ff6af6ae3b03ce9ae8e819166bcc5',
 'genuine_readback':'5945a1c7b2ad5e7e1eafd809bbd92ba46f7efe47',
 'session':84986,'session_state':'CLOSED','wrapper_exit_code':1,
 'native_processes':1,'compile_returncode':-9,'wrapper_timeout':False,
 'elapsed_seconds':stage['seconds'],'child_cpu_seconds':stage['timing']['child_total_cpu_seconds'],
 'child_maxrss_kib_cumulative':stage['child_maxrss_kib_cumulative'],
 'effective_limits':stage['effective_limits'],
 'cumulative_seconds':run['same_theorem_cumulative_recorded_wall_seconds'],
 'remaining_seconds':run['same_theorem_remaining_recorded_wall_seconds'],
 'cause':'UNESTABLISHED; signal9 is recorded, but no OOM, external deadline or mathematical cause is inferred.',
 'compiler_log_empty':True,'compiled_object':None,'official_replay_executed':False,'literal_audit_executed':False,
 'source':run['source'],'audit':run['audit'],'module':run['module'],
 'inputs_postchecked_unchanged':stage['postcheck'],
 'accepted_supplier_reruns':0,'full_consumer_accepted':False,'canonical_pool_admission':False,
 'source_genuine_review_is_not_native_acceptance':True,
 'intended_success_sealer_and_spec_preserved_unexecuted':True,
 'P196':'UNDECIDED','coarse_obligations_open':7,
 'recovery_scope':'Localize unchanged3629 and prepare an exact compact per-witness interface from checked151. Preserve the entire original17/14/five statement and SAME witnesses. Carry all failed costs forward; no blind repeat of this whole compile.'}
(P/'FULL_FAILURE.json').write_text(json.dumps(summary,indent=2)+'\n')
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()}
(B/'FAILED_PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':summary['status'],'files':len(manifest),'bytes':sum(x['bytes'] for x in manifest.values()),'failure':fp(P/'FULL_FAILURE.json'),'new_native_processes':0}))
