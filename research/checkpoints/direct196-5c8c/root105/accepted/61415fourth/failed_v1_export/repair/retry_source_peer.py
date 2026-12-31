"""Original whole peer plus completed Root review of the exact48-byte repair."""
from types import ModuleType
import copy,json

def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verify_source_peers(C,W,exact,need):
    repair=C['source_repair']
    def raw(key):
        f=repair[key];b=(W/f['relative_path']).read_bytes();exact(b,f);return b
    old=raw('old_source');new=raw('selected_source');audit=raw('unchanged_audit')
    r=json.loads(raw('repair_record'));root=json.loads(raw('root_narrow_review'))
    need(root['schema']=='p196.root103.fourth-repair.root-narrow-review.v1'
         and root['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING'
         and root['reviewer']=='/root' and root['source_author']=='/root/issue_frontier',
         'completed independent Root delta review missing')
    need(root['old_source']=='bdf922068a9a92f43fce354e9b03fa05fa4857c3'
         and root['new_source']=='d3e531390061181cdfee9404608ae94a219caa8f'
         and root['unchanged_audit']=='bec184e2fbdaf9b1c13cc4e71a1fa55701c049ce',
         'Root delta selected identities differ')
    need(all(root[k]==0 for k in ('public_type_changes','predicate_body_changes','imports_changes','native_actions'))
         and root['original_failure_preserved'] is True,'Root delta qualification changed')
    before=r['old_block'].encode();after=r['new_block'].encode()
    need(old.count(before)==new.count(after)==1 and old.replace(before,after,1)==new
         and new.replace(after,before,1)==old,'whole exact source forward/inverse differs')
    need(root['removed_bytes']==r['deleted_bytes']==48 and len(old)-len(new)==48
         and before.replace(root['exact_deleted_line'].encode(),b'')==after,
         'repair is not the exact redundant simplifier deletion')
    t=C['targets'][0]
    need(normal(t['source'])==normal(repair['selected_source'])
         and normal(t['audit'])==normal(repair['unchanged_audit']),
         'current target differs from reviewed repair')
    need((W/t['source_path']).read_bytes()==new and (W/t['audit_path']).read_bytes()==audit,
         'current complete selected source/audit changed')
    failed=json.loads(raw('failed_outcome'));strict=json.loads(raw('failed_record'))
    log=raw('failed_log')
    need(failed['status']=='FAILED_PRESERVED' and failed['actions']==[strict]
         and strict['status']=='failed' and strict['exit_code']==1
         and strict['wall_timeout'] is False,'actual original failed attempt changed')
    need(strict['log_sha256']==repair['failed_log']['sha256']
         and b'error: simp made no progress' in log,'original measured failure binding changed')
    # The old whole-source peer is evaluated against its own old source identity.
    # Only the exact completed narrow delta above connects it to the selected bytes.
    historical=copy.deepcopy(C)
    historical['targets'][0]['source']=repair['old_source']
    peer_bytes=raw('original_peer_binding')
    peer=ModuleType('_literal_original61415fourth_peer')
    peer.__file__=str(W/repair['original_peer_binding']['relative_path'])
    exec(compile(peer_bytes,peer.__file__,'exec'),peer.__dict__)
    peer.verify_source_peers(historical,W,exact,need)
