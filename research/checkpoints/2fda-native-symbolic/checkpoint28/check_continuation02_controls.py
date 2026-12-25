#!/usr/bin/env python3
"""Root data-only binding of reviewed Continuation02 controls; no proof execution."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, shutil, stat, zlib

BASE = Path('/workspace/scratch/2fda1e9ac317')
ROOT = BASE / 'recovered_after_checkpoint16/construction_continuation02'
DEST = BASE / 'restored_after_native05/root_checkpoint28'
PACKET = ('3d14b61d8ff16ba6f8d35544503a2a610fa46f5ff8d8ce9daf5eee4456ed3afb', 2138227)
REVIEW = ('b2e1481851e1f0643fcd0e55116b5dcdc2fc05ea3c8725e71b4773856d6fc9a2', 178256)
REGISTRY = '7a8e91ae8e3b8f923e5764a3b1755ec084f624352846582267de21f362057808'
EXPECTED = {'closing': (10,26), 'remainder': (12,34), 'corridor': (15,41), 'splice': (3,13)}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def bound(path, wanted, size=None, readonly=False):
    path=Path(path)
    assert path.is_file() and not path.is_symlink(), str(path)
    mode=path.stat().st_mode
    assert stat.S_ISREG(mode)
    if readonly:
        assert not mode & 0o222, str(path)
    data=path.read_bytes()
    assert sha(data)==wanted, str(path)
    if size is not None:
        assert len(data)==size, str(path)
    return data

def imports(data):
    return [v for line in data.decode().splitlines() if line.startswith('import ')
            for v in line[7:].split()]

packet=json.loads(bound(ROOT/'controls_packet.json',*PACKET))
review=json.loads(bound(BASE/'cap_analysis/reviews/CONTINUATION02_COMPLETE_CONTROLS_REVIEW.json',*REVIEW))
assert review['status']=='SOURCE_DATA_CONTROL_REVIEW_PASS_ROOT_ACTIVATION_PENDING'
assert packet['file_count']==len(packet['files'])==147
for name,record in packet['files'].items():
    p=PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and p.as_posix()==name
    assert record['encoding']=='zlib-base64'
    data=zlib.decompress(base64.b64decode(record['data'],validate=True))
    assert len(data)==record['bytes'] and sha(data)==record['sha256']
    assert bound(ROOT/name,record['sha256'],record['bytes'],True)==data

registry=json.loads(bound(ROOT/'ACCEPTED_PAIR_REGISTRY.json',REGISTRY))
assert bound(BASE/'restored_after_native05/root_checkpoint27/ACCEPTED_PAIR_REGISTRY.json',REGISTRY)==(ROOT/'ACCEPTED_PAIR_REGISTRY.json').read_bytes()
assert registry['count']==len(registry['pairs'])==290
accepted={(v['module'],v['source_sha256'],v['object_sha256']) for v in registry['pairs']}
assert len(accepted)==290
all_targets=set();groups={};input_bytes=0;first_modules=None
for group,(count,eps) in EXPECTED.items():
    pin=packet['groups'][group]
    plan=json.loads(bound(ROOT/'plans'/f'{group}.json',pin['sha256'],pin['bytes'],True))
    assert review['groups'][group]['plan_sha256']==pin['sha256']
    assert plan['group']==group and plan['registry_sha256']==REGISTRY
    assert {(n,v['source_sha256'],v['object_sha256']) for n,v in plan['modules'].items()}==accepted
    assert not Path(plan['output_path']).exists()
    assert not set(plan['targets']) & (set(plan['modules'])|all_targets)
    assert len(plan['target_order'])==len(plan['targets'])==count
    assert sum(len(v['endpoints']) for v in plan['targets'].values())==eps
    assert plan['controller_sha256']==review['controller']['sha256']==packet['controller_sha256']
    assert plan['utility_sha256']==review['strict_utility_sha256']
    assert plan['strict_limits']==review['strict_limits']
    for field in ('control_hashes','provenance_hashes'):
        for rel,wanted in plan[field].items():
            bound(ROOT/rel,wanted,readonly=True)
    if first_modules is None:
        first_modules=plan['modules']
        for name,item in first_modules.items():
            for kind in ('source','object'):
                data=bound(item[kind+'_input_path'],item[kind+'_sha256'],readonly=True)
                input_bytes+=len(data)
                if kind=='source':
                    assert imports(data)==item['imports']
                    assert all(i in first_modules for i in item['imports'] if i.startswith('P196.'))
        inventory={p.relative_to(ROOT/'accepted_inputs/lib').as_posix() for p in (ROOT/'accepted_inputs/lib').rglob('*.olean')}
        assert inventory=={v['object'].removeprefix('lib/') for v in first_modules.values()}
    else:
        assert first_modules==plan['modules']
    ready=set(plan['modules'])
    for name in plan['target_order']:
        v=plan['targets'][name]
        data=bound(ROOT/v['control_source'],v['source_sha256'],v['source_bytes'],True)
        assert imports(data)==v['imports']
        assert all(i in ready for i in v['imports'] if i.startswith('P196.'))
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s',data.decode(),re.M)
        prints=[line.strip()[14:].strip() for line in data.decode().splitlines() if line.strip().startswith('#print axioms ')]
        namespace=name.removeprefix('P196.')+'.'
        assert [n if n.startswith(namespace) else namespace+n for n in prints]==v['endpoints']
        assert v['source_reviews']
        for source_review in v['source_reviews']:
            bound(ROOT/source_review['control_path'],source_review['sha256'],source_review['bytes'],True)
            assert source_review['status']=='SOURCE_REVIEWED_STRICT_PENDING'
        ready.add(name)
    for kind in ('compiler','checker'):
        bound(plan[kind+'_path'],plan[kind+'_sha256'])
    all_targets.update(plan['targets'])
    groups[group]={'plan_sha256':pin['sha256'],'targets':count,'endpoints':eps,'output_path':plan['output_path'],'output_absent':True}

assert len(all_targets)==40
free=shutil.disk_usage(ROOT).free
assert free>=67108864
result={'schema':'p196.continuation02.root-data-checks.v1','status':'PASS',
        'packet_sha256':PACKET[0],'independent_review_sha256':REVIEW[0],
        'registry_sha256':REGISTRY,'accepted_pairs':290,'readonly_input_files':580,
        'readonly_input_bytes':input_bytes,'packet_members_bound':147,
        'groups':groups,'targets':40,'endpoints':114,'observed_free_bytes':free,
        'exact_source_reviews_and_ordered_endpoints_checked':True,
        'controller_invocations':0,'project_helper_invocations':0,'proof_invocations':0,
        'query_invocations':0,'audit_script_sha256':sha(Path(__file__).read_bytes())}
out=DEST/'CONTINUATION02_ROOT_DATA_CHECKS.json'
assert not out.exists()
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
