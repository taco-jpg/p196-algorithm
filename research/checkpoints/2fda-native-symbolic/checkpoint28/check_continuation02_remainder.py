#!/usr/bin/env python3
"""Data-only binding of the nine persisted strict triples, not a gate resume."""
from pathlib import Path
import base64, hashlib, json, os, re, stat, zlib

B=Path('/workspace/scratch/2fda1e9ac317')
D=B/'restored_after_native05/root_checkpoint28'
C=B/'recovered_after_checkpoint16/construction_continuation02'
G=B/'recovered_after_checkpoint16/native_continuation02_remainder_attempt01'
A=Path('/dev/shm/p196_continuation02_interruption/remainder_audit01')

def sha(data):return hashlib.sha256(data).hexdigest()
def bound(p,h,size=None,readonly=False):
    p=Path(p);assert p.is_file() and not p.is_symlink()
    if readonly:assert not p.stat().st_mode&0o222
    d=p.read_bytes();assert sha(d)==h,str(p)
    if size is not None:assert len(d)==size,str(p)
    return d
def unpack(p,h,n):
    v=json.loads(bound(p,h));assert v['file_count']==len(v['files'])==n
    out={}
    for name,r in v['files'].items():
        assert r['encoding']=='zlib-base64'
        d=zlib.decompress(base64.b64decode(r.get('body',r.get('data')),validate=True))
        assert len(d)==r['bytes'] and sha(d)==r['sha256'],name
        out[name]=d
    return v,out

raw,rawfiles=unpack(Path('/dev/shm/p196_continuation02_interruption_raw/ORIGINAL_RAW_PRESERVATION.json'),
    'a69acb45abaae7bd136861db41fe98b76b32e4815413444f2d6866bdff23e13d',108)
portable,pfiles=unpack(A/'ORIGINAL_INTERRUPTION_PORTABLE.json',
    '6c3840c48da53fe4d5769b6b55a899eaa72bd69f7d25931a8724271acbc72f6d',111)
primary=json.loads(bound(A/'PRIMARY_STORAGE_INTERRUPTION_BINDING.json',
    '2ec7b384191d9507047a5f155cdb73d6cabb642a03613619e7aad316c5892510',101314))
assert primary['status']=='PRIMARY_PERSISTED_PREFIX_AND_INTERRUPTION_BINDING_PASS'
for name,data in rawfiles.items():
    if name.startswith('gate/'):p=G/name[5:]
    elif name.startswith('payload/'):p=G/name
    elif name.startswith('controls/'):p=C/name[9:]
    elif name.startswith('root_observation/'):p=D/name.split('/')[-1]
    else:raise AssertionError(name)
    assert p.read_bytes()==data,name
    if name in pfiles:assert pfiles[name]==data
assert pfiles['root_observation/original_record.json']==rawfiles['root_observation/CONTINUATION02_REMAINDER_ORIGINAL_PROCESS.json']
assert pfiles['root_observation/original_stale_master_observation.json']==rawfiles['root_observation/CONTINUATION02_REMAINDER_ORIGINAL_TERMINAL.json']

controls=json.loads((C/'controls_packet.json').read_bytes())
assert len(controls['files'])==147
for name,r in controls['files'].items():
    d=zlib.decompress(base64.b64decode(r['data'],validate=True))
    assert bound(C/name,r['sha256'],r['bytes'],True)==d
plan=json.loads(bound(C/'plans/remainder.json','b882e09e2cbb231d88f77cfdfbff48c1e88c0ddd7c5d9d83af411721a34999e2'))
master=json.loads(bound(G/'strict-object-verification.json','f182f22f862c5b63c0fd7259e6f29b794b67ab33d507480067611626b37779f6'))
process=json.loads(bound(D/'CONTINUATION02_REMAINDER_ORIGINAL_PROCESS.json','88e2142fb85d72910e0d015c4107e51fc1e7b5edeecd1cd4007ba5a1da6c2eac'))
assert process['exit_code']==1 and 'OSError: [Errno 28] No space left on device' in process['output']
assert master['status']=='strict_gate_running' and not (G/'artifact_files.json').exists()
assert master['completed_targets']==plan['target_order'][:9] and len(master['actions'])==27
for n,v in plan['modules'].items():
    for kind in ('source','object'):
        p=G/'payload'/v[kind];origin=Path(v[kind+'_input_path'])
        bound(p,v[kind+'_sha256'],readonly=True);bound(origin,v[kind+'_sha256'],readonly=True)
        assert os.path.samefile(p,origin)
for kind in ('compiler','checker'):bound(plan[kind+'_path'],plan[kind+'_sha256'])

accepted=[];eps=0;standard={'propext','Classical.choice','Quot.sound'}
for i,n in enumerate(master['completed_targets']):
    v=plan['targets'][n];t=json.loads((G/f'target-{i}.json').read_bytes())
    assert t==master['targets'][n] and t['status']=='passed' and t['stage']=='complete'
    assert t['endpoints']==v['endpoints'] and t['completed_predecessors']==plan['target_order'][:i]
    assert t['predecessor_objects']=={a['module']:a['object_sha256'] for a in accepted}
    assert t['source_sha256']==v['source_sha256']
    bound(t['source'],v['source_sha256'],v['source_bytes'],True)
    bound(t['object'],t['object_sha256'],readonly=True)
    for j,(field,prefix) in enumerate([('build','strict-build'),('replay','official-same-object-replay'),('endpoint_audit','audit-imported-endpoints')]):
        s=json.loads((G/f'{prefix}-{i}.json').read_bytes())
        assert s==t[field]==master['actions'][3*i+j]
        assert s['status']=='passed' and s['exit_code']==0 and s['wall_timeout'] is False
        assert s['cpu_affinity']==[0] and s['LEAN_NUM_THREADS']=='1'
        assert s['cpu_limit_seconds']==1200 and s['wall_limit_seconds']==1210 and s['address_space_limit_bytes']==8589934592
        log=bound(s['log'],s['log_sha256']).decode()
        if field!='replay':
            assert '-DwarningAsError=true' in s['command']
            parsed={name:[x.strip() for x in vals.split(',') if x.strip()] for name,vals in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S)}
            assert list(parsed)==v['endpoints'] and parsed==t['axioms']==t['build_axioms']
            assert all(set(xs)<=standard for xs in parsed.values())
    for flag in ('object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'):assert t[flag]
    bound(G/f'AuditTarget{i}.lean',t['audit_source_sha256'])
    accepted.append({'module':n,'source_sha256':v['source_sha256'],'object_sha256':t['object_sha256'],
        'receipt_sha256':sha((G/f'target-{i}.json').read_bytes()),'source_path':t['source'],'object_path':t['object'],
        'receipt_path':str(G/f'target-{i}.json'),'endpoints':t['endpoints']})
    eps+=len(t['endpoints'])
assert eps==25
unknown=G/'payload'/plan['targets'][plan['target_order'][9]]['object']
bound(unknown,'cd27985bf089fb5d04dfe1034bde7a3b853143ecb3d85efa15558390c742e3ae',397312)
assert stat.S_IMODE(unknown.stat().st_mode)==0o644
for rel in ('strict-build-9.log','strict-build-9.json.tmp','target-9.json.tmp','strict-object-verification.json.tmp'):assert (G/rel).read_bytes()==b''
for rel in ('strict-build-9.json','official-same-object-replay-9.json','audit-imported-endpoints-9.json'):assert not (G/rel).exists()
for n in plan['target_order'][10:]:assert not (G/'payload'/plan['targets'][n]['object']).exists()
objects={p.relative_to(G/'payload').as_posix() for p in (G/'payload/lib').rglob('*.olean')}
assert objects=={v['object'] for v in plan['modules'].values()}|{plan['targets'][n]['object'] for n in plan['target_order'][:10]}
assert len(objects)==300
result={'schema':'p196.continuation02.remainder.root-data-checks.v1','status':'PASS_PERSISTED_PREFIX_ONLY',
    'original_process_exit':1,'original_master_status_preserved':master['status'],'original_final_manifest_present':False,
    'raw_records_verified':108,'portable_records_verified':111,'controls_verified':147,'readonly_inputs_verified':580,
    'complete_modules':9,'complete_endpoint_symbols':25,'complete_stages':27,'completed':accepted,
    'unrecorded_compile_exit_object_excluded':{'module':plan['target_order'][9],'sha256':sha(unknown.read_bytes())},
    'physical_objects':300,'proposed_accepted_pair_count':299,'controller_or_helper_invocations':0,
    'compiler_replay_audit_query_invocations':0,'audit_script_sha256':sha(Path(__file__).read_bytes())}
out=D/'CONTINUATION02_REMAINDER_ROOT_DATA_CHECKS.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='completed'},indent=2))
