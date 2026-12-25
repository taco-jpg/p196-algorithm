#!/usr/bin/env python3
"""Read-only independent integrity review; no constructor or proof imports."""
from pathlib import Path
import ast, hashlib, json, re
import yaml
BASE = Path(__file__).resolve().parent
P = BASE / 'packet'
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads(p.read_bytes())
def pinned(p, expected):
    b = p.read_bytes()
    assert sha(b) == expected, str(p)
    return b
inv = read(BASE / 'packet_inventory.json')
pinned(BASE / 'packet_inventory.json', 'f2615038816926532912fb9527ef3f6dbffdc6c73f2ea2edd3b8a4d76de482ff')
pinned(P / 'manifest.json', '0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c')
assert inv['file_count'] == len(inv['files']) == 215
assert {r['path'] for r in inv['files']} == {str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}
for r in inv['files']:
    p = P / r['path']
    assert p.is_file() and not p.is_symlink()
    b = pinned(p, r['sha256'])
    assert len(b) == r['bytes']
    assert hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest() == r['git_blob']
assert sum(r['bytes'] for r in inv['files']) == inv['total_bytes'] == 9362075
m = read(P / 'manifest.json')
old = read(P / 'history/original37/manifest.json')
now = {r['path']: r for r in m['files']}
previous = {r['path']: r for r in old['files']}
assert len(now) == 165 and len(previous) == 107
removed = {'dfa196_search/' + n for n in ['direct37_binding.json', 'direct37_records.py', 'prefix_exclusion_direct37.py', 'run_actual196_direct37.py']}
retained = set(previous) - removed
assert len(retained) == 103
for name in retained: assert previous[name] == now[name], name
for name, r in now.items():
    assert len(pinned(P / 'source' / name, r['sha256'])) == r['bytes']
assert sum(r['bytes'] for r in now.values()) == 8558953
pinned(BASE / 'independent_derivative_review.json', 'c0cc54eec7c9eb00f115197a7340c553fcf5fd21192f5134bd791d9070c7abf2')
assert read(BASE / 'independent_derivative_review.json')['status'] == 'PASS_DIRECT36_SIX_FILE_DERIVATIVE_REVIEW'
pinned(P / 'operations_derivation.json', '3c85ba420280e4a0bda56b3cfdbc748ddbbe4d83b555fe6ed467b396386fe0e1')
ops = read(P / 'operations_derivation.json')
assert len(ops['files']) == 5
op_hashes = {}
for r in ops['files']:
    name = r['path']
    p = P / ('workflow_drafts' if name.endswith('.yml') else '') / name
    b = pinned(p, r['sha256']); assert len(b) == r['bytes']
    s = b.decode()
    if name.endswith('.py'): ast.parse(s)
    for e in reversed(r['edits']):
        i, after = e['offset'], e['after']
        assert s[i:i+len(after)] == after, (name, e['label'], i)
        s = s[:i] + e['before'] + s[i+len(after):]
    parent = BASE / 'original37/operations' / name.replace('direct36', 'direct37')
    assert s.encode() == parent.read_bytes()
    assert sha(s.encode()) == r['original_sha256']
    op_hashes[name] = r['sha256']
rb = read(P / 'reachable_cutoff_proof_readback.json')
pinned(P / 'reachable_cutoff_proof_readback.json', '979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d')
assert rb['status'] == 'PASS_ACTUAL_REACHABLE_CUTOFF_COPY_READBACK'
assert rb['source_file_count'] == len(rb['source_files']) == 57
assert rb['copied_file_count'] == len(rb['copied_files']) == 59
ctx = ops['reachable_proof_context']
assert ctx['actual_identity'] == rb['identity']
assert ctx['files_key'] == 'source_files' and ctx['proof_rows'] == 57
proof_rows = rb['source_files']
for name, row in proof_rows.items():
    assert now[name]['sha256'] == row['sha256'] and now[name]['bytes'] == row['bytes']
new_six = {'dfa196_search/' + n for n in ['direct36_binding.json', 'direct36_records.py', 'prefix_exclusion_direct36.py', 'run_actual196_direct36.py', 'reachable_cutoff_adapter.py', 'reachable_cutoff_gate.py']}
assert set(now) == retained | new_six | set(proof_rows)
assert set(ctx['source_paths']) == set(now)
assert m['resources_proposed'] == {'memory_mib':6144, 'total_seconds':1800, 'solve_seconds':1500, 'storage_reserve_mib':512}
assert ops['resources'] == {'memory_mb':6144, 'total_wall_seconds':1800, 'solver_seconds':1500, 'reserve_mb':512}
assert ops['source_manifest_groups'] == 33
assert (m['closure_clauses'],m['global_safety_clauses'],m['anchored_clauses'],m['reachable_clauses']) == (15247441,97633,23956,12951)
assert (m['anchored_new_variables'],m['reachable_new_variables'],m['reachable_literals'],m['reachable_maximum_clause_length']) == (6096,16,2460166,685)
triggers = {}
for job, limit in [('prepare',10), ('construct',45)]:
    w = yaml.load((P / f'workflow_drafts/research-41ada-direct36-{job}.yml').read_text(), Loader=yaml.BaseLoader)
    assert w['on']['push']['branches'] == ['research/41ada-actual196-direct36-reachable']
    assert w['concurrency']['cancel-in-progress'] == 'false'
    j = w['jobs'][job]
    assert j['if'] == 'github.run_attempt == 1' and j['timeout-minutes'] == str(limit)
    assert j['env']['P196_WORKSPACE'] == '/workspace/scratch/41adaf5a294f'
    assert j['env']['P196_NEW_PACKAGE'] == 'reproduction/actual196_direct36_41ada'
    uses = [s for s in j['steps'] if 'uses' in s]
    assert len(uses) == 3 and all(re.fullmatch(r'actions/[a-z-]+@[a-f0-9]{40}',s['uses']) for s in uses)
    checkout = uses[0]['with']
    assert checkout['fetch-depth'] == '2' and checkout['persist-credentials'] == 'false'
    assert 'reproduction/actual196_direct37_41ada' in checkout['sparse-checkout'].split()
    triggers[job] = w['on']['push']['paths']
assert set(triggers['prepare']).isdisjoint(triggers['construct'])
assert any(p.endswith('/dispatch.json') for p in triggers['construct'])
assert not any(p.endswith('/dispatch.json') for p in triggers['prepare'])
for name in ['dispatch.json','preparation_pass.json','source_review.json']:
    assert not (P / name).exists(), name
for name, h in {
    'incoming_profile_pin.json':'2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78',
    'anchored_successor_pin.json':'94c17cfbf2d6599fa8f23de37ef869e2ab46f721cdab18bc72f387e81eafec16',
    'reachable_cutoff_pin.json':'d6af506471cc7aade13e7329c38b4c88cf4b5111b55df6fa4f5f22aaa9455319',
    'new_adapter_controls/result.json':'3070ba821e8ebe86724d3ac2ee9748eb40e4ec6a44be5f4bb41109059e5890d9',
    'new_adapter_controls/independent_controls_review.json':'a5803fb05cf1c4371c35e601654e8d1d1729ecac9e919a9880a3049d6a508719',
    'predecessor_readback.json':'edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1',
}.items(): pinned(P / name,h)
assert m['full_original_closure_condition'] is True and m['four_case_constraints'] is False
assert m['retained_completed_refinements'] == 6805
report = {
 'schema':'p196-first36-independent-complete-local-review-v1',
 'status':'PASS_COMPLETE_LOCAL_SOURCE_PENDING_IMMUTABLE_REMOTE_READBACK',
 'packet_inventory_sha256':sha((BASE/'packet_inventory.json').read_bytes()),
 'manifest_sha256':sha((P/'manifest.json').read_bytes()),
 'review_script_sha256':sha(Path(__file__).read_bytes()),
 'packet_files':215,'packet_bytes':9362075,'source_files':165,'source_bytes':8558953,
 'retained_original37_payloads':103,'new_proof_rows':57,'source_groups':33,
 'source_sha256':{k:v['sha256'] for k,v in now.items()},
 'operations_sha256':op_hashes,'workflow_triggers':triggers,
 'derivative_review_sha256':'c0cc54eec7c9eb00f115197a7340c553fcf5fd21192f5134bd791d9070c7abf2',
 'separate_proof_scopes':[[9,62],[4,16],[4,10]],
 'resources':ops['resources'],'blocking_findings':[],
 'review_actions':{'source_imports':0,'guard_calls':0,'Lean_calls':0,'kernel_replays':0,'controls_repeated':0,'native_queries':0},
 'p196_status':'UNRESOLVED'
}
out = BASE / 'independent_complete_local_review.json'
assert not out.exists(), 'Do not overwrite a completed review'
out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'receipt_sha256':sha(out.read_bytes()),'files':215,'sources':165}))
