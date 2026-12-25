from pathlib import Path
import hashlib
import json
import re
import shutil

BASE = Path('/workspace/scratch/ffba608bf883/p196-runtime')
PACKET = BASE / 'cap36/opening_fourteen_phase4_candidate/packet'
OUT = BASE / 'fourteen_phase4_856b_independent_review'
CORE = BASE / 'root35/original35_acceptance/accepted501_core.json'
checks = []

def check(name, passed, detail=None):
    checks.append({'name': name, 'pass': bool(passed), 'detail': detail})
    if not passed:
        raise AssertionError(name)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(name):
    return (PACKET / name).read_text()

def header(text, name):
    start = re.search(r'(?m)^(?:private )?theorem ' + re.escape(name) + r'\b', text).start()
    end = re.search(r':=\s*by\b', text[start:]).start() + start
    return text[start:end].strip()

manifest = json.loads(read('manifest.json'))
actual = sorted(str(p.relative_to(PACKET)) for p in PACKET.rglob('*') if p.is_file())
expected = sorted([r['path'] for r in manifest['files']] + ['manifest.json'])
check('exact_author_inventory', actual == expected, len(actual))
check('author_file_count', len(actual) == 27)
for row in manifest['files']:
    data = (PACKET / row['path']).read_bytes()
    check('author_hash:' + row['path'], sha(data) == row['sha256'])
    check('author_bytes:' + row['path'], len(data) == row['utf8_bytes'])

source = read(manifest['source_path'])
check('exact_source_identity', sha(source.encode()) == '856b24219f783008ab90337f0f2ec24a5c6a20ca04932cbd62b80336a3cfe4d4')
check('sole_direct_import', re.findall(r'(?m)^import (\S+)', source) == ['P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel'])
check('accounting_namespace_open', 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in source)
check('fixed_resources', 'set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000' in source)
check('no_new_decision_census_or_placeholder', not re.search(r'\b(sorry|admit|native_decide)\b|decide\s*\+kernel|Fin\s+19', source))
core_data = CORE.read_bytes()
check('canonical501_hash', sha(core_data) == '794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
core = json.loads(core_data)
rows = {r['module']: r for r in core['pairs']}
deps = json.loads(read('dependency_bindings.json'))
check('canonical501_count', len(rows) == 501)
for row in deps['accepted_api_tuples']:
    item = rows[row['module']]
    for key in ['source_sha256', 'object_sha256', 'imports']:
        check('accepted_tuple:' + row['module'] + ':' + key, item[key] == row[key])
    stem = row['module'].rsplit('.', 1)[1]
    candidates = [PACKET / ('support/' + stem + suffix) for suffix in ['.lean', '.lean.txt']]
    found = [p for p in candidates if p.exists()]
    check('accepted_source_snapshot:' + row['module'], len(found) == 1 and sha(found[0].read_bytes()) == row['source_sha256'])
    check('accepted_source_imports:' + row['module'], re.findall(r'(?m)^import (\S+)', found[0].read_text()) == row['imports'])

headers = json.loads(read('all_headers.json'))['declarations']
for full, row in headers.items():
    name = full.rsplit('.', 1)[1]
    actual_header = header(source, name) + ' :='
    check('full_header:' + full, actual_header == row['header'])
registry = json.loads(read('axiom_registry.json'))
prints = re.findall(r'(?m)^#print axioms (\S+)', source)
check('two_public_endpoints', len(manifest['endpoints']) == 2 and len(prints) == 2)
check('print_endpoints', ['UniformCapLeftTailDynamics.' + n for n in prints] == manifest['endpoints'])

api = json.loads(read('complete_api_contracts.json'))
for row in api['private_aliases']:
    stem = row['module'].rsplit('.', 1)[1]
    paths = [PACKET / ('support/' + stem + suffix) for suffix in ['.lean', '.lean.txt']]
    path = next(p for p in paths if p.exists())
    body = path.read_text()
    check('private_source_pin:' + row['macro'], sha(body.encode()) == row['source_sha256'])
    check('private_header:' + row['macro'], header(body, row['name'].rsplit('.', 1)[1]) + ' :=' == row['header'])
    all_text = source + '\n'.join(p.read_text() for p in (PACKET / 'support').iterdir())
    pattern = 'macro "' + row['macro'] + '" : term =>'
    pos = all_text.index(pattern)
    macro = all_text[pos:all_text.index('))', pos) + 2]
    check('private_alias_name:' + row['macro'], '`' + row['module'] in macro and '`' + row['name'] in macro)

parent = read('support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean')
old_name = 'returning_phase0_seven_thirteen_twelve_phase4_peel'
new_name = 'returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel'
old_header = header(parent, old_name)
new_header = header(source, new_name)
marker = '(hrow7 : Q 7=8::13::12::F7) :'
old_conclusion = old_header.split(marker, 1)[1].strip()
new_conclusion = new_header.split(marker, 1)[1].strip()
check('literal_entire_prior_conclusion', new_conclusion.startswith(old_conclusion + ' ∧'))

def last_constructor(text):
    pos = list(re.finditer(r'exact\s+⟨U\s*,a\s*,A\s*,b\s*,B\s*,v\s*,C\s*,u\s*,D\s*,x\s*,', text))[-1].start()
    body = text[text.index('⟨', pos) + 1:text.index('⟩', pos)]
    return [x.strip() for x in body.split(',')]

old_tuple, new_tuple = last_constructor(parent), last_constructor(source)
check('old_constructor155', len(old_tuple) == 155, len(old_tuple))
check('new_constructor156', len(new_tuple) == 156, len(new_tuple))
check('literal155_constructor_prefix', new_tuple[:-1] == old_tuple)
check('only_new_final_field', new_tuple[-1] == 'hfourteen')
check('one_prior_physical_witness_call', source.count(old_name + ' Q h F7 hrow7') == 1)
destruct = source[source.index('obtain ⟨U,a,A,b,B,v,C,u,D,x,E,'):]
destruct = destruct[len('obtain ⟨'):destruct.index('⟩ :=')]
check('exact155_destructure', [x.strip() for x in destruct.split(',')] == old_tuple)
check('same_parameter_trace', '(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)' in new_header)
check('new_condition_only_t7_and_head14', '(t=7 → F7.headD 0=14 →' in new_header)

required = {
    'phase6_terminal': 'phase6Residual L 17=F.tail++[4]',
    'phase4_terminal_and_true_neutral_inlet': 'phase4Tail C3 9 1=J1++[10]',
    'phase2_terminal': 'phase2Residual E3 e=D3++[16]',
    'same_low0_high1_L': 'L=N152CarrySeparation.NeutralRunInverse.aligned J1 0 1',
    'same_low0_high1_C3': 'C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1',
    'actual_J1_reverse0': 'exitCarry J1.reverse 1=0',
    'actual_J1_forward1': 'exitCarry J1 0=1',
    'actual_C3_reverse1': 'exitCarry C3.reverse 1=1',
    'actual_D3_reverse1': 'exitCarry D3.reverse 1=1',
    'actual_D3_forward1': 'exitCarry D3 0=1',
    'tail_nonempty_from_length': 'have hFtail : F.tail≠[] := by',
    'source_nil_boundary': '| nil => simp at hhead',
    'retained_forward_outlet': 'have hJ1ne : J1≠[] := by',
    'phase2_positive_excludes_zero': 'have hb := phase2_two_eleven_positive E k hE hk',
    'same_physical_K': 'hnext hf14',
}
for name, snippet in required.items():
    check(name, snippet in source)
review = json.loads(read('adopted_reviews/q4_peel_3f460_environment_review.json'))
check('adopted_parent_review_hash', sha(read('adopted_reviews/q4_peel_3f460_environment_review.json').encode()) == 'dad8eb0c884fa03d92b52e0963cb1193caec913d4b93fabe4e3c57b0bb93eac9')
check('parent_source_exact', sha(parent.encode()) == deps['direct_pending_source']['source_sha256'])

OUT.mkdir(exist_ok=True)
shutil.copytree(PACKET, OUT / 'author_packet', dirs_exist_ok=True)
for name in actual:
    check('retained_copy:' + name, (OUT / 'author_packet' / name).read_bytes() == (PACKET / name).read_bytes())
record = {
    'schema': 'p196-fourteen-phase4-independent-source-data-checks/v1',
    'status': 'PASS', 'check_count': len(checks), 'checks': checks,
    'scope': 'Text/hash/API preservation only; no Lean or numerical theorem execution.',
    'execution': {'compiler': 0, 'proof': 0, 'numeric_query': 0, 'archive': 0, 'network': 0, 'object_reads': 0},
}
(OUT / 'validation.json').write_text(json.dumps(record, indent=2) + '\n')
(OUT / 'input_bindings.json').write_text(json.dumps({
    'author_manifest_sha256': sha((PACKET / 'manifest.json').read_bytes()),
    'source_sha256': sha(source.encode()), 'source_utf8_bytes': len(source.encode()),
    'canonical501_core_sha256': sha(core_data), 'accepted_api_count': len(deps['accepted_api_tuples']),
    'author_file_count': len(actual), 'author_utf8_bytes': sum((PACKET / n).stat().st_size for n in actual),
    'prior_constructor_fields': len(old_tuple), 'current_constructor_fields': len(new_tuple),
    'private_alias_count': len(api['private_aliases']),
}, indent=2) + '\n')
print(json.dumps({'status': 'PASS', 'check_count': len(checks), 'validation_sha256': sha((OUT / 'validation.json').read_bytes())}))
