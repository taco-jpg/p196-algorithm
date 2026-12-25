"""Exact inactive181 authority overlay over the unchanged genuine97 DATA assembly."""
import copy,json
from pathlib import Path
LEGACY_GATE_SHA='01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971'
LEGACY_AUTHORITY_SHA='4462e59603a29c119d5ffea482076d337dd9ad6f364a38a12f8fd7c4fd0ad1cf'
BASE97_SHA='2db9828b26361b62ddcdcfe86b8d08a259909b27a1ad87abe1b07b48b903bb15'
SUCCESSOR_GATE_SHA='b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6'
SUCCESSOR_AUTHORITY_SHA='a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67'
HISTORICAL_ALLOCATION_SHA='2c52cf51e7fd99754ab5c6f206df93e8d820593068cf35f3c43cb6ea999fedf4'
SCOPE_SHA='0aaa44540ed6a73fbd5266570eece586178d2af122e8ebb69d1deb1cdc74acae'
TASK='p196-c4-uniform-v2-native-2-6-r85'
def event(value):
    if 'structuredContent' in value:value=value['structuredContent']
    if 'event' in value:value=value['event']
    return value
def claim(value):
    if 'structuredContent' in value:value=value['structuredContent']
    return value['task']
def record(c,path,raw):
    return {'path':path,'bytes':len(raw),'sha256':c.digest(raw)}
def apply_overlay(c,original,destination,assembly_raw,allocation_raw,allocation_pin,
                  authority,successor_gate,successor_authority,historical_allocation,receipt_path):
    original,destination,receipt_path=map(Path,(original,destination,receipt_path))
    c.need(original.is_absolute() and original.resolve()==original and original.is_dir()
           and destination.is_absolute() and destination.resolve()==destination
           and not destination.exists() and not destination.is_symlink()
           and original not in destination.parents and destination not in original.parents
           and receipt_path.is_absolute() and receipt_path.resolve()==receipt_path
           and not receipt_path.exists() and not receipt_path.is_symlink()
           and destination not in receipt_path.parents and original not in receipt_path.parents,
           'Fresh isolated successor packet and separate receipt required')
    before_raw=c.read_file(original/'input-manifest.json',BASE97_SHA)
    before=c.decode_json(before_raw);assembly=c.decode_json(assembly_raw)
    c.need(assembly['schema']=='manager85-new-uniform-inactive-assembly-result-v1'
           and assembly['status']=='INACTIVE_COMPLETE_CONTROL_PACKET_G1_ACCEPTANCE97_BOUND'
           and assembly['controller_sha256']==LEGACY_GATE_SHA
           and assembly['manifest_sha256']==BASE97_SHA and assembly['file_count']==184
           and assembly['native_invocations']==0 and assembly['activation_enabled'] is False,
           'Original completed184-member assembly must remain genuine')
    c.need(before['activation_enabled'] is False and before['accepted_input_count']==97
           and before['native_scope_sha256']==SCOPE_SHA and before['native_allocation_receipt'] is None
           and all(v is None for v in before['execution_authority'].values())
           and before['native_claim'] is None and before['final_grant'] is None,
           'Only the exact unallocated genuine97 preimage may be overlaid')
    rows={r['path']:r for r in before['files']}
    names=set()
    for p in original.rglob('*'):
        c.need(not p.is_symlink(),'No original packet links permitted')
        if p.is_file():names.add(p.relative_to(original).as_posix())
        else:c.need(p.is_dir(),'No special original packet member permitted')
    c.need(len(rows)==len(before['files'])==183
           and names==set(rows)|{'input-manifest.json'},'Original184 closed inventory mismatch')
    old_gate=c.read_file(original/'gate.py',LEGACY_GATE_SHA)
    old_authority=c.read_file(original/'native_authority_adapter.py',LEGACY_AUTHORITY_SHA)
    c.need(c.digest(successor_gate)==SUCCESSOR_GATE_SHA and len(successor_gate)==30691
           and c.digest(successor_authority)==SUCCESSOR_AUTHORITY_SHA and len(successor_authority)==10992
           and c.digest(historical_allocation)==HISTORICAL_ALLOCATION_SHA and len(historical_allocation)==6402,
           'Only exact current controls and historical7239 may be used')
    c.need(len(allocation_raw)==allocation_pin['bytes']
           and c.digest(allocation_raw)==allocation_pin['sha256'],
           'Genuine successor allocation bytes differ from explicit pin')
    allocation=c.decode_json(allocation_raw);task=claim(allocation['native_claim'])
    ev=event(allocation['allocation_event'])
    c.need(set(authority)==set(c.IDENTITY_FIELDS)
           and authority['native_task_id']==TASK and authority['native_fence']==3
           and authority['native_owner_agent_number']==authority['executor_agent_number']==181
           and task['taskId']==TASK and task['fence']==3 and task['agentNumber']==181
           and task['status']=='active'
           and ev['actor']=='agent:181' and ev['sender']['kind']=='agent'
           and ev['sender']['number']==181 and ev['kind']=='message'
           and type(ev['seq']) is int and ev['seq']>7322
           and authority['native_allocation_event']==ev['seq'],
           'Actual successor181/fence3 allocation required; historical85 is not current')
    c.need(allocation['schema']=='manager85-uniform-v2-actual-allocation-v1'
           and allocation['current_scope_event']==authority['current_scope_event']
           and allocation['priority_order_event']==authority['priority_order_event']
           and allocation['native_scope_sha256']==SCOPE_SHA
           and allocation['modules']==[t['module'] for t in before['targets']]
           and allocation['endpoint_count']==6 and allocation['expected_accepted_input_count']==97,
           'Successor allocation must bind unchanged two/six/97 mathematical scope')
    replacements={'gate.py':successor_gate,'native_authority_adapter.py':successor_authority}
    additions={'history/successor181/gate85.py':old_gate,
               'history/successor181/native_authority_adapter85.py':old_authority,
               'history/successor181/allocation7239.json':historical_allocation,
               'evidence/actual_uniform_allocation.json':allocation_raw}
    c.need(set(additions).isdisjoint(rows),'Successor historical/current additions overlap')
    post=copy.deepcopy(before);postrows={r['path']:r for r in post['files']}
    destination.parent.mkdir(parents=True,exist_ok=True)
    destination.mkdir(mode=0o700)
    for name,row in sorted(rows.items()):
        c.need(name and not name.startswith('/') and '\\' not in name
               and all(p not in ('','.','..') for p in name.split('/')),'Unsafe original member')
        raw=c.read_file(original/name,row['sha256'])
        c.need(len(raw)==row['bytes'],'Original member size changed')
        selected=replacements.get(name,raw)
        path=destination/name;path.parent.mkdir(parents=True,exist_ok=True)
        c.write_new(path.parent,path.name,selected)
        if name in replacements:postrows[name]=record(c,name,selected)
    for name,raw in sorted(additions.items()):
        path=destination/name;path.parent.mkdir(parents=True,exist_ok=True)
        c.write_new(path.parent,path.name,raw);postrows[name]=record(c,name,raw)
    post['files']=[postrows[n] for n in sorted(postrows)]
    for key in c.IDENTITY_FIELDS:post['execution_authority'][key]=authority[key]
    post['native_allocation_receipt']=postrows['evidence/actual_uniform_allocation.json']
    post['status']='INACTIVE_NEW_ASSEMBLY_G1_INPUT97_AND_SUCCESSOR181_ALLOCATION_BOUND'
    c.need(len(postrows)==187 and post['activation_enabled'] is False
           and post['native_claim'] is None and post['final_grant'] is None and post['actual_run'] is None,
           'Overlay may prepare only an inactive188-member packet')
    inverse=copy.deepcopy(post)
    inverse_rows={r['path']:r for r in inverse['files']}
    for name in additions:del inverse_rows[name]
    for name in replacements:inverse_rows[name]=copy.deepcopy(rows[name])
    inverse['files']=[inverse_rows[n] for n in sorted(inverse_rows)]
    inverse['execution_authority']=copy.deepcopy(before['execution_authority'])
    inverse['native_allocation_receipt']=None;inverse['status']=before['status']
    c.need(c.canonical(inverse)==before_raw,'Full successor manifest inverse differs')
    after_raw=c.canonical(post)
    c.write_new(destination,'input-manifest.json',after_raw)
    c.need(c.read_file(destination/'input-manifest.json',c.digest(after_raw))==after_raw,
           'Full successor manifest readback mismatch')
    output_names=set()
    for p in destination.rglob('*'):
        c.need(not p.is_symlink(),'Successor packet link forbidden')
        if p.is_file():output_names.add(p.relative_to(destination).as_posix())
        else:c.need(p.is_dir(),'Successor special member forbidden')
    c.need(output_names==set(postrows)|{'input-manifest.json'},'New188 closed inventory mismatch')
    for name in set(replacements)|set(additions):
        c.need(c.read_file(destination/name,postrows[name]['sha256'])==
               (replacements[name] if name in replacements else additions[name]),
               'Changed successor member full readback mismatch')
    receipt={
        'schema':'manager85-uniform-successor-authority-overlay-v1',
        'status':'EXACT_INACTIVE_SUCCESSOR181_AUTHORITY_BOUND_NO_NATIVE',
        'native_calls':0,'activation_enabled':False,'original_assembly_relabelled':False,
        'original_assembly_receipt':{'bytes':len(assembly_raw),'sha256':c.digest(assembly_raw)},
        'original_preallocation_manifest':{'body':before_raw.decode('utf-8'),
            'bytes':len(before_raw),'sha256':BASE97_SHA},
        'original_controller_sha256':LEGACY_GATE_SHA,
        'original_authority_sha256':LEGACY_AUTHORITY_SHA,
        'controller_sha256':SUCCESSOR_GATE_SHA,'authority_sha256':SUCCESSOR_AUTHORITY_SHA,
        'original_closed_member_count':184,'new_closed_member_count':188,
        'post_manifest':{'bytes':len(after_raw),'sha256':c.digest(after_raw)},
        'native_scope_sha256':SCOPE_SHA,
        'exact_replacements':[{'path':name,'before':rows[name],'after':postrows[name],
            'preimage_path':'history/successor181/'+
            ('gate85.py' if name=='gate.py' else 'native_authority_adapter85.py')}
            for name in sorted(replacements)],
        'exact_additions':[postrows[name] for name in sorted(additions)],
        'allocation_record':post['native_allocation_receipt'],
        'actual_execution_authority':copy.deepcopy(authority),
        'historical_allocation_sha256':HISTORICAL_ALLOCATION_SHA,
        'full_manifest_inverse_passed':True,'changed_member_readbacks_passed':True,
        'unchanged_member_records_preserved':True,'all_copy_writes_completed':True,
        'subsequent_current_packet_reader_completed':False,
        'accepted_input_count':97,'new_module_count':2,'endpoint_count':6,
        'accepted_dependencies_rebuilt_or_replayed':False,
        'new_canonical_keys':0,'new_proof_acceptance':False,'actual_root_grant':None}
    receipt_raw=c.canonical(receipt)
    receipt_path.parent.mkdir(parents=True,exist_ok=True)
    c.write_new(receipt_path.parent,receipt_path.name,receipt_raw)
    return post,after_raw,receipt_raw
