from pathlib import Path
from decimal import Decimal
import gzip,hashlib,json,os

root=Path(__file__).resolve().parent
def pin(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def write(name,data):
    p=root/name;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),str(p)
    p.write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n');return p
report=json.loads((root/'LEAN_VERIFICATION.json').read_text())
prelaunch=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert report['native_processes_started']==6 and len(report['stages'])==6
assert [s['stage'] for s in report['stages']]==['compile','official_replay','literal_audit']*2
assert report['accepted_parent_stages_rerun']==0
assert all(s['returncode']==0 and not s['timed_out'] for s in report['stages'])
assert report['current_charge_seconds']=='76.058429774'
assert report['prior_consumed_seconds']=='797.1953806639926'
assert report['all_column50_seconds']=='873.2538104379926'
assert sum(Decimal(s['seconds']) for s in report['stages'])==Decimal(report['current_charge_seconds'])
assert Decimal(report['prior_consumed_seconds'])+Decimal(report['current_charge_seconds'])==Decimal(report['all_column50_seconds'])
for stage in report['stages']:
    assert pin(root/stage['log'])==stage['log_binding']
    assert pin(root/stage['resource_file'])==stage['resource_binding']
    assert json.loads((root/stage['resource_file']).read_text())==stage['resources']
    assert stage['input_postcheck']==dict(input_objects=97,standard_objects=1471,runtime_components=5,source_files=4,exact=True)
    if stage['stage']=='official_replay':assert (root/stage['log']).read_bytes()==b''
    for q in stage['query_reports']:assert set(q['axioms'])<={'propext','Classical.choice','Quot.sound'}
closed=dict(schema=1,status='CLOSED_SIX_STAGES_PASS',exec_session_id=59785,wrapper_exit_code=0,source_commit=report['source_commit'],prelaunch=prelaunch,stage_count=6,native_processes=6,accepted_supplier_reruns=0,prior_consumed_seconds=report['prior_consumed_seconds'],current_charge_seconds=report['current_charge_seconds'],all_column50_seconds=report['all_column50_seconds'],cost_reset=False,canonical_admission=False,P196='UNDECIDED')
write('CLOSED_SESSION.json',closed)
carriers=[]
for name,expected in report['generated_objects'].items():
    raw=root/'objects'/(name+'.olean');assert pin(raw)==expected
    target=root/'object_carriers'/(name+'.olean.gz');target.parent.mkdir(exist_ok=True)
    assert not target.exists()
    target.write_bytes(gzip.compress(raw.read_bytes(),compresslevel=9,mtime=0))
    assert gzip.decompress(target.read_bytes())==raw.read_bytes()
    carriers.append(dict(module=name,raw_path=str(raw),raw_binding=expected,carrier_file=target.relative_to(root).as_posix(),carrier_binding=pin(target),encoding='gzip',mtime=0,complete_decompression_roundtrip=True,raw_git_blob_sha1_is_computed_byte_identity=True))
write('OBJECT_ENCODING.json',dict(schema=1,objects=carriers,raw_objects_are_complete=True,raw_binary_git_blob_publication_claimed=False,whole_gzip_carriers_are_the_publication_storage=True))
scope=dict(schema=1,status='PASS_TWO_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT',source_commit=report['source_commit'],source_readback=report['source_readback'],prelaunch=prelaunch,components=report['components'],stages=[{k:s[k] for k in ['label','module','stage','seconds','wait_seconds','child_cpu_delta','query_reports','object','log_binding','resource_binding','input_postcheck']} for s in report['stages']],physical_inputs=97,runtime_entries=1476,source_files=4,prior_consumed_seconds=report['prior_consumed_seconds'],current_charge_seconds=report['current_charge_seconds'],all_column50_seconds=report['all_column50_seconds'],cost_reset=False,accepted_supplier_reruns=0,canonical_pool_admission=False,full_original196_endpoint_compiled=False,uniform_invariant=False,branch_exclusion=False,following_future_ports_source={'commit':'1e9d1faba728a979a66094a78b37324ae7a0cd68','readback':'260f8d9c8cc09ad8d9b7c2b2a3d3b138d3fb0c0b','status':'SOURCE_ONLY_NOT_EXECUTED'},qualifications=['The generic25 and actual50 interfaces, entire parent conclusions, SAME witnesses and all returned guards are exact frozen d106 bytes.','All six charged intervals include the recorded static prechecks and postchecks; child wait and user/system CPU measurements are separately preserved.','Preparation-phase source-only and disabled strings are retained unchanged; this actual six-stage result supersedes only their execution status.','The u=9 successor changes the predecessor port to8 or17, so no self-propagating full-state invariant is asserted.','Both earlier TenNine50 failures and the full cumulative history remain preserved.'],P196='UNDECIDED')
write('CHECKED_SCOPE.json',scope)
packet=root/'checked_packet';assert not packet.exists();packet.mkdir()
for p in sorted((root/'prelaunch_packet').rglob('*')):
    if p.is_file():
        q=packet/p.relative_to(root/'prelaunch_packet');q.parent.mkdir(parents=True,exist_ok=True);os.link(p,q)
new_names=['LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','NATIVE_EXEC_SESSION.json','PRELAUNCH_PUBLICATION.json','CLOSED_SESSION.json','OBJECT_ENCODING.json','CHECKED_SCOPE.json','SEAL_CHECKED_OUTPUT.py']
new_names += [s[k] for s in report['stages'] for k in ['log','resource_file']]
new_names += [r['carrier_file'] for r in carriers]
for name in new_names:
    q=packet/name;q.parent.mkdir(parents=True,exist_ok=True);os.link(root/name,q)
rows=[dict(path=p.relative_to(packet).as_posix(),**pin(p)) for p in sorted(packet.rglob('*')) if p.is_file()]
manifest=dict(schema=1,status='COMPLETE_CHECKED_PACKET_EXCLUDING_MANIFEST_SELF',files=rows,prelaunch=prelaunch,object_carriers=carriers,stage_count=6,cumulative_seconds=report['all_column50_seconds'],source_unchanged=True)
write('CHECKED_PACKET_MANIFEST.json',manifest);os.link(root/'CHECKED_PACKET_MANIFEST.json',packet/'CHECKED_PACKET_MANIFEST.json')
new_names.append('CHECKED_PACKET_MANIFEST.json')
print(json.dumps(dict(status='PASS_LOCAL_CLOSED_OUTPUT_SEAL',files=len(rows)+1,new_files=new_names,carriers=carriers,report_binding=pin(root/'LEAN_VERIFICATION.json'),cumulative_seconds=report['all_column50_seconds'],local_packet=str(packet))))
