"""Exact original83 projection and current-host DATA admission; no native or network calls."""
import copy,hashlib,json,os,re
from pathlib import Path
import intake as io
need,read,sha=io.need,io.read,io.sha
RUNTIME_SHA='0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f'
RUNTIME_ROOT='/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime'
METADATA_SHA='b5eacb0b2abfd6260d58f51c85e1c68d94c49acf99cfe9c68026ae25cfe59ed3'
DELTA_MODULES=(
 'P196.Direct196Overflow.ZeroGapAActual','P196.Direct196Overflow.ZeroGapAWhole',
 'P196.Direct196Overflow.ZeroGapAImageWidth','P196.Direct196Overflow.ZeroGap196Strong',
 'P196.Direct196Overflow.ZeroGapASecond','P196.Direct196Overflow.ZeroGapASecondActual')
def canonical(value):
    return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def file_json(root,record):
    need(isinstance(record,dict) and set(record)>={'path','bytes','sha256'},'Missing exact packet record')
    data=read(io.member(root,record['path']))
    need(len(data)==record['bytes'] and sha(data)==record['sha256'],'Packet evidence bytes changed')
    return json.loads(data)
def external(record):
    need(isinstance(record,dict) and set(record)>={'path','bytes','sha256'}
         and isinstance(record['path'],str) and Path(record['path']).is_absolute(),
         'Missing absolute original evidence record')
    data=read(Path(record['path']))
    need(len(data)==record['bytes'] and sha(data)==record['sha256'],'External evidence changed')
    return json.loads(data)
def host_identity():
    with open('/proc/sys/kernel/random/boot_id','rb') as f:
        boot=f.read(1025)
    need(0<len(boot)<=1024,'Missing bounded host boot identity')
    return {'nodename':os.uname().nodename,
            'boot_id_sha256':sha(boot),
            'pid_namespace':os.readlink('/proc/self/ns/pid')}
def projected_rows(metadata):
    records=metadata['records']
    need(len(records)==83,'Original83 metadata count changed')
    rows=[]
    for module,r in records.items():
        need(r['module']==module,'Original83 module key changed')
        origin=r.get('original_record',{})
        prior=origin.get('accepted_row',{})
        key=r.get('accepted_kernel_key',origin.get('accepted_kernel_key',
            origin.get('original_row',{}).get('accepted_kernel_key',prior.get('accepted_kernel_key_provenance'))))
        stem='lean/'+module.replace('.','/')
        rows.append({'module':module,'imports':copy.deepcopy(r['imports']),
            'source_path':stem+'.lean','source_bytes':r['source']['bytes'],
            'source_sha256':r['source']['sha256'],'object_path':stem+'.olean',
            'object_bytes':r['object']['bytes'],'object_sha256':r['object']['sha256'],
            'accepted_kernel_key_provenance':key,
            'original_metadata_record_sha256':sha(canonical(r)),
            'original_metadata_sha256':METADATA_SHA,
            'acceptance_kind':'EXISTING_ORIGINAL_PAIR_NOT_REPROVED'})
    need(len({r['module'] for r in rows})==83,'Duplicate original83 module')
    return rows
def validate_receipt(h,c):
    need(h['schema']=='manager181-c3-prefix83-current-host-admission-v1'
         and h['status']=='EXACT83_PAIRS_AND_DELTA6_TRACES_READY_NO_NATIVE'
         and h['native_calls']==h['old_compilations']==h['old_replays']==0
         and h['new_proof_acceptance'] is False and h['canonical_keys_created'] is False,
         'Current host input admission is absent or is not DATA-only')
    inactive=copy.deepcopy(c);inactive['activation_enabled']=False
    need(h['inactive_manifest_sha256']==sha(canonical(inactive))
         and h['controller_sha256']==next(r['sha256'] for r in c['files'] if r['path']=='gate.py')
         and h['native_scope_sha256']==c['native_scope_sha256']
         and h['original83_metadata_sha256']==METADATA_SHA
         and h['accepted_imports']==c['accepted_imports'] and h['accepted_input_count']==83
         and h['original95_selected_count']==77 and h['delta6_selected_count']==6,
         'Current host admission does not bind the exact83/2/9 packet')
    need(h['host_identity']==host_identity(),'Input admission belongs to another host or namespace')
    root=Path(h['inputs_root'])
    need(root.is_absolute() and root.is_dir() and not root.is_symlink(),
         'Current83 donor root is unavailable')
    expected=[{'path':r[k+'_path'],'bytes':r[k+'_bytes'],'sha256':r[k+'_sha256']}
              for r in c['accepted_imports'] for k in ('source','object')]
    need(h['source_object_files']==sorted(expected,key=lambda r:r['path'])
         and len(h['source_object_files'])==166,'Exact83 source/object map changed')
    need(h['runtime_root']==RUNTIME_ROOT and h['runtime_receipt_sha256']==RUNTIME_SHA
         and h['runtime_validation']=={'status':'PASS_EXACT_READ_ONLY_RUNTIME',
              'regular_file_count':1492,'symlink_count':12,
              'receipt_sha256':RUNTIME_SHA,'shared_runtime_writes':0},
         'Current exact runtime admission is missing')
    need(h['selected_targets']==c['targets'],'Target source/audit context changed during host admission')
    traces=c['delta6_trace_records']
    need(h['delta6_original_traces']==traces and len(traces)==6
         and h['traces_inside_native_project'] is False,
         'Six original trace/key bindings must remain separate evidence')
    data=external(h['original_data_result'])
    need(data['status']=='PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF'
         and data['Lean_checker_invocations']==0 and data['native_authorization'] is False,
         'The existing DATA recovery has not actually completed on this host')
    old=external(h['original95_receipt'])
    need(old['status']=='COMPLETE' and old['native_calls']==0
         and old['scopes']['accepted95']['byte_complete'] is True
         and old['scopes']['accepted95']['present_files']==190,
         'Original95 DATA receipt is incomplete')
    need(h['original95_root']==old['scopes']['accepted95']['destination'],
         'Current77 donor root differs from the actual95 recovery')
    return h
def validate(a,c,require_bound=True):
    absent=a is None or a.get('host_admission_path') is None or a.get('host_admission_sha256') is None
    if absent:
        if require_bound:need(False,'Actual83 current-host admission remains unbound')
        return None
    raw=read(Path(a['host_admission_path']))
    need(sha(raw)==a['host_admission_sha256'],'Actual83 admission receipt changed')
    return validate_receipt(json.loads(raw),c)
