from pathlib import Path
import difflib
import hashlib
import json
import re

BASE = Path('/workspace/scratch/ffba608bf883')
OUT = Path(__file__).resolve().parent
AUTHOR = BASE / 'provenance/phase19_head_source_candidate'
ACCEPTED = BASE / 'provenance/accepted289_source_recovery/accepted_sources'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def dump(name, data):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')
    return digest(p.read_bytes())

def copy_exact(path, destination, expected):
    p = Path(path)
    b = p.read_bytes()
    assert digest(b) == expected, (str(p), digest(b), expected)
    q = OUT / destination
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_bytes(b)
    return {'path': destination, 'sha256': expected, 'bytes': len(b)}

def signatures(text):
    return re.findall(r'^(?:private )?theorem\s+.*? := by', text, re.M | re.S)

raw_name = 'RootEightPhaseNineteenHead.lean'
physical_name = 'RootEightPhaseNineteenHeadPhysical.lean'
raw_pin = 'd8574118da93e22d670144ba6d500281c149bef9e1947fdd7b70e633c168adb7'
physical_pin = 'c623af356601571fe307cc7612e847f41748170db3ef7a51bc3a8f39e8617235'
old_pin = '00f8930febd4383923ec21ae2fce7ed7ced312b7024f9678a0dc5b5013cc4527'
rows = [copy_exact(AUTHOR / raw_name, 'sources/' + raw_name, raw_pin),
        copy_exact(AUTHOR / physical_name, 'sources/' + physical_name, physical_pin),
        copy_exact(AUTHOR / 'original/RootEightPhaseNineteenHead.00f.lean.txt',
                   'history/RootEightPhaseNineteenHead.00f.lean.txt', old_pin),
        copy_exact(AUTHOR / 'manifest.json', 'author_manifest.json',
                   'b6ad2cd19d90de7369757a54c7e4b5b82827a03ef5c8c1c0cdbf1b5fbe3591f8')]
old = (OUT / rows[2]['path']).read_text()
new = (OUT / rows[0]['path']).read_text()
delta1 = ('open OpeningThirdInternal PhaseEighteenPrefix PhaseTwentyPrefix',
          'open PhaseEighteenPrefix PhaseTwentyPrefix')
delta2 = ('      (by simpa [bounded] using hU)',
          '      (by\n        intro x hx\n        exact hU x (by simpa only [List.mem_reverse] using hx))')
assert old.count(delta1[0]) == 1 and old.count(delta2[0]) == 1
reconstructed = old.replace(*delta1).replace(*delta2)
assert reconstructed == new
assert new.replace(delta2[1], delta2[0]).replace(delta1[1], delta1[0]) == old
assert signatures(old) == signatures(new)
assert len(signatures(new)) == 3
assert re.findall(r'^import .*$', old, re.M) == re.findall(r'^import .*$', new, re.M)
assert re.findall(r'^set_option .*$', old, re.M) == re.findall(r'^set_option .*$', new, re.M)
(OUT / 'preventive_delta.diff').write_text(''.join(difflib.unified_diff(
    old.splitlines(True), new.splitlines(True), fromfile='original00f', tofile='successord857')))

pending = [
 ('provenance/phase18_twenty_source_candidate/RootEightPhaseEighteenPrefix.lean',
  'bfac822725b378cc0db4e014a2842bd1177fa3ced038c54c9d4ba4574c6f85e1'),
 ('provenance/phase18_twenty_source_candidate/RootEightPhaseEighteenPhysical.lean',
  '21d8a9bf115418bc90933835a5332883fc188a1e357b6d03e55bf8e73e87ed0b'),
 ('provenance/phase20_twenty_three_source_candidate/RootEightPhaseTwentyPrefix.lean',
  '4313f5960d5000661c5dc3108dc42c7782e45b63d9ce7b92febf873cec973975'),
 ('provenance/phase20_twenty_three_source_candidate/RootEightPhaseTwentyPhysical.lean',
  '2c9ffc81010ccb1e1994c2ef2401147c286b32a95e8d64f34801948107e6f5da')]
dep_rows = []
for path, pin in pending:
    r = copy_exact(BASE / path, 'pending_dependencies/' + Path(path).name, pin)
    r['module'] = 'P196.UniformCapLeftTailDynamics.' + Path(path).stem
    r['acceptance'] = 'PENDING_OWN_PROOF_GATE'
    dep_rows.append(r)

peer_bind_path = Path('/tmp/p196_phase20_twenty_three_static_review_4313_2c9f/dependency_bindings.json')
assert digest(peer_bind_path.read_bytes()) == 'e03071f8995300db8b823272fd5ef1ae15df9ce04099a0464ca2f0226def225d'
peer_bind = json.loads(peer_bind_path.read_text())
accepted_rows = []
for name in ['P196.UniformCapGluing.Core', 'P196.N152CarrySeparation.NeutralRunInverse',
             'P196.UniformCapAccounting.LeftPhase']:
    rec = next(r for r in peer_bind['accepted_support_bindings'] if r['module'] == name)
    source = ACCEPTED / Path(*name.split('.')).with_suffix('.lean')
    r = copy_exact(source, 'accepted_api_sources/' + name.replace('.', '/') + '.lean',
                   rec['source_sha256'])
    r.update({'module': name, 'accepted_object_sha256': rec['object_sha256'],
              'object_bytes_opened': False})
    accepted_rows.append(r)

closure = {}
def walk(module):
    if module in closure:
        return
    p = ACCEPTED / Path(*module.split('.')).with_suffix('.lean')
    b = p.read_bytes()
    s = b.decode()
    assert 'OpeningThirdInternal' not in s
    closure[module] = {'source_sha256': digest(b), 'source_bytes': len(b)}
    for dep in re.findall(r'^import\s+(\S+)', s, re.M):
        if dep.startswith('P196.'):
            walk(dep)
walk('P196.UniformCapGluing.Core')
walk('P196.N152CarrySeparation.NeutralRunInverse')
closure_hash = dump('raw_import_closure.json', closure)
bindings_hash = dump('dependency_bindings.json', {
    'pending': dep_rows, 'accepted_api': accepted_rows,
    'accepted_pin_basis_sha256': 'e03071f8995300db8b823272fd5ef1ae15df9ce04099a0464ca2f0226def225d',
    'raw_import_closure_sha256': closure_hash})

prior_reviews = [
 (BASE / 'provenance/phase18_twenty_static_review_bfac_21d8/review.json',
  'prior_reviews/phase18_twenty.json',
  'd3c985151e9301aa67a8cab11ef8e6aa60112b0c70cde89ce20c464058384357'),
 (Path('/tmp/p196_phase20_twenty_three_static_review_4313_2c9f/review.json'),
  'prior_reviews/phase20_twenty_three.json',
  '818009bc78be43a15c75283b52cc8c7d4cbbfee9974e14de84c5fa22ea7f053a')]
for src, dest, pin in prior_reviews:
    rows.append(copy_exact(src, dest, pin))

manifest = json.loads((AUTHOR / 'manifest.json').read_text())
assert manifest['module_count'] == 2 and manifest['endpoint_count'] == 4
for row in manifest['modules']:
    text = (AUTHOR / row['source_path']).read_text()
    assert re.findall(r'^import\s+(\S+)', text, re.M) == row['imports']
    printed = re.findall(r'^#print axioms\s+(\S+)', text, re.M)
    assert printed == [x.rsplit('.', 1)[1] for x in row['endpoints']]
    assert not re.search(r'\b(sorry|admit|native_decide|by_contra|conv_lhs)\b', text)

validation = {
 'schema': 'p196-static-source-data-validation/v1',
 'status': 'PASS_DATA_ONLY',
 'review_context': 'LOCAL_NATIVE_SOURCE_METADATA_ONLY',
 'source_pins': rows[:4],
 'all_five_theorem_headers_unchanged': True,
 'raw_public_count': 2, 'raw_private_count': 1, 'physical_public_count': 2,
 'exact_two_site_forward_and_reverse_delta': True,
 'imports_options_all_other_raw_bytes_unchanged': True,
 'physical_source_unchanged': True,
 'raw_recursive_p196_import_count': len(closure),
 'raw_import_closure_contains_OpeningThirdInternal': False,
 'endpoint_count': 4, 'dependency_bindings_sha256': bindings_hash,
 'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
 'object_reads': 0, 'intake_calls': 0, 'activation_calls': 0}
validation_hash = dump('validation.json', validation)
print(json.dumps({'status': validation['status'], 'validation_sha256': validation_hash,
                  'bindings_sha256': bindings_hash, 'closure_sha256': closure_hash,
                  'raw_import_count': len(closure), 'output': str(OUT)}))
