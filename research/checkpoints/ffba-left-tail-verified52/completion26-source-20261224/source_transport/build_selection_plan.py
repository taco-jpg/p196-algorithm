from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
enc = lambda x: json.dumps(x, indent=2, sort_keys=True, ensure_ascii=False) + '\n'
spec = importlib.util.spec_from_file_location('approved_lexer', HERE / 'lean_source.py')
lexer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lexer)
old = json.loads((HERE / 'inputs/previous/manifest.json').read_text())
gate = json.loads((HERE / 'inputs/context/original_gate.json').read_text())
records = {r['module']: r for r in gate['targets']}
missing = []

def refs(paths):
    result = []
    for path in paths:
        f = HERE / path
        if not f.is_file():
            missing.append(path)
            continue
        b = f.read_bytes()
        result.append({'path': path, 'sha256': sha(b), 'utf8_bytes': len(b)})
    return result

def endpoint_names(text):
    scopes, result = [], []
    for line in lexer.strip(text).splitlines():
        m = re.match(r'^\s*namespace\s+([A-Za-z0-9_\.]+)\s*$', line)
        if m:
            scopes.append(m.group(1)); continue
        if re.match(r'^\s*section(?:\s+\S+)?\s*$', line):
            scopes.append(None); continue
        if re.match(r'^\s*end(?:\s+\S+)?\s*$', line):
            assert scopes
            scopes.pop(); continue
        m = re.match(r'^\s*#print\s+axioms\s+([A-Za-z0-9_\.]+)\s*$', line)
        if m:
            name = m.group(1)
            prefix = '.'.join(x for x in scopes if x)
            result.append(name if name.startswith('UniformCapLeftTailDynamics.') else prefix + '.' + name)
    assert not scopes
    return result

repairs = {
    'RootEightPhaseEightReverseHead': ('inputs/tail_repairs/RootEightPhaseEightReverseHead/RootEightPhaseEightReverseHead.lean', 'inputs/tail_repairs_cap_review/review.json'),
    'RootEightClosingSixEighteenSeventhArithmetic': ('inputs/tail_repairs/RootEightClosingSixEighteenSeventhArithmetic/RootEightClosingSixEighteenSeventhArithmetic.lean', 'inputs/tail_repairs_cap_review/review.json'),
    'RootEightPhaseTenFourteenPrefix': ('inputs/root_repairs/RootEightPhaseTenFourteenPrefix.lean', 'inputs/root_repairs_tail_review/review.json'),
    'RootEightPhaseFourteenEnds': ('inputs/root_repairs/RootEightPhaseFourteenEnds.lean', 'inputs/root_repairs_tail_review/review.json'),
    'RootEightClosingSixEighteenHeads': ('inputs/cap_repairs/RootEightClosingSixEighteenHeads/RootEightClosingSixEighteenHeads.lean', 'inputs/cap_repairs_root_review/review.json'),
    'RootEightClosingSixEighteenLatePrefix': ('inputs/cap_repairs/RootEightClosingSixEighteenLatePrefix/RootEightClosingSixEighteenLatePrefix.lean', 'inputs/cap_repairs_root_review/review.json'),
}
previous = []
for row in old['targets']:
    module = row['module']; short = module.rsplit('.', 1)[1]
    status = records[module]['status']
    if status == 'PASSED':
        continue
    if status == 'FAILED_NOT_ACCEPTED':
        path, review = repairs[short]
        review_refs = refs([review])
        kind = 'ACTUAL_COMPLETION25_PROOF_ONLY_REPAIR'
    else:
        assert status == 'BLOCKED_MISSING_ACCEPTED_IMPORTS'
        path = 'inputs/previous/' + row['source_path']
        review_refs = []
        kind = 'EXACT_UNCHANGED_BLOCKED_COMPLETION25_SOURCE'
    b = (HERE / path).read_bytes()
    previous.append({'module': module, 'source_path': path, 'source_sha256': sha(b),
                     'source_utf8_bytes': len(b), 'endpoints': row['endpoints'],
                     'reviews': review_refs, 'origin': {'kind': kind,
                         'original_source_commit': '890225ef19967826894963973714bc9c7c4cbc11',
                         'original_source_path': row['source_path']}})

new_targets = []
groups = [
    ('phase18', 'new_phase18_twenty_whole_prefix', ['inputs/phase18_review/review.json']),
    ('penultimate', 'new_phase14_penultimate_coupling', ['inputs/penultimate/history/original_review.json', 'inputs/penultimate_review/review.json']),
    ('Ehead', 'new_actual_phase17_head_support', ['inputs/Ehead/review_evidence/cap/review.json']),
    ('Bhead', 'new_actual_phase15_head_pullback_and_word_control', ['inputs/Bhead_review/review.json']),
    ('phase20', 'new_phase20_twenty_three_whole_prefix', ['inputs/phase20_review/review.json']),
    ('phase19', 'new_same_phase19_head_and_phase21_head_coupling', ['inputs/phase19_review/review.json']),
]
for group, scope, review_paths in groups:
    review_refs = refs(review_paths)
    for f in sorted((HERE / 'inputs' / group).glob('*.lean')):
        b = f.read_bytes(); module = 'P196.UniformCapLeftTailDynamics.' + f.stem
        new_targets.append({'module': module, 'source_path': str(f.relative_to(HERE)),
            'source_sha256': sha(b), 'source_utf8_bytes': len(b),
            'endpoints': endpoint_names(b.decode()), 'reviews': review_refs,
            'scope': scope, 'origin': {'kind': 'EXACT_REVIEWED_SOURCE_ONLY_ADDITION',
                'author_source_group': group, 'complete_current_source_bytes_in_packet': True,
                'own_compiler_execution_claimed': False}})
extra_file = HERE / 'extra_reviewed_sources.json'
if extra_file.is_file():
    for entry in json.loads(extra_file.read_text()):
        b = (HERE / entry['source_path']).read_bytes()
        assert sha(b) == entry['source_sha256']
        assert endpoint_names(b.decode()) == entry['endpoints']
        assert entry['reviews']
        new_targets.append(entry)

lineage_files = []
def history(path, archive):
    f = HERE / path
    if not f.is_file():
        return
    lineage_files.append({'path': path, 'archive_path': archive, 'sha256': sha(f.read_bytes())})

for group, sub in [('phase18_review', 'history'), ('penultimate', 'history'), ('Ehead', 'history'), ('phase19', 'original')]:
    folder = HERE / 'inputs' / group / sub
    for f in sorted(folder.rglob('*')):
        if f.is_file():
            history(str(f.relative_to(HERE)), 'new_source_history/' + group + '/' + str(f.relative_to(folder)))
for group in ['cap_repairs', 'tail_repairs', 'penultimate', 'Ehead', 'Bhead', 'phase18', 'phase20', 'phase19']:
    for name in ['manifest.json', 'registry.json', 'repair.json', 'namespace_only.diff', 'source_metadata_validation.json']:
        history('inputs/' + group + '/' + name, 'author_metadata/' + group + '/' + name)
for group in ['cap_repairs', 'tail_repairs']:
    for f in sorted((HERE / 'inputs' / group).rglob('*')):
        if f.is_file() and f.name in ['repair.json', 'proof_only.diff']:
            history(str(f.relative_to(HERE)), 'author_metadata/' + group + '/' + str(f.relative_to(HERE / 'inputs' / group)))

preventive = [
    {'module': 'P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHead',
     'original_path': 'inputs/phase19/original/RootEightPhaseNineteenHead.00f.lean.txt'},
    {'module': 'P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix',
     'original_path': 'inputs/phase18_review/history/RootEightPhaseEighteenPrefix.lean'},
    {'module': 'P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical',
     'original_path': 'inputs/phase18_review/history/RootEightPhaseEighteenPhysical.lean'},
    {'module': 'P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimatePhysical',
     'original_path': 'inputs/penultimate/history/RootEightPhaseFourteenPenultimatePhysical.before.lean.txt'},
    {'module': 'P196.UniformCapLeftTailDynamics.RootEightPhaseSeventeenHeadPhysical',
     'original_path': 'inputs/Ehead/history/physical_namespace_ea4e9d1a/before.lean.txt'},
]
bindings = HERE / 'inputs/context/completion25_original_bindings.json'
if not bindings.exists():
    missing.append(str(bindings.relative_to(HERE)))
context = {'accepted_core_sha256': '3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b',
    'original_bindings_sha256': sha(bindings.read_bytes()) if bindings.exists() else None,
    'original_gate_sha256': sha((HERE / 'inputs/context/original_gate.json').read_bytes()),
    'original_receipts_sha256': sha((HERE / 'inputs/context/original_full_receipts.json').read_bytes()),
    'expected_pairs_sha256': sha((HERE / 'inputs/context/accepted380_expected_pairs.json').read_bytes()),
    'root_review_sha256': sha((HERE / 'inputs/context/root_review.json').read_bytes()),
    'original_source_commit': '890225ef19967826894963973714bc9c7c4cbc11',
    'original_terminal_commit': '4e244f5e6e513d3f6dc65dcb8b5f9c30012c280e',
    'previous_accepted_count': 364, 'accepted_count': 380,
    'new_original_passes': 16, 'new_original_audits': 33,
    'original_run': 51714347724, 'original_job': 159865672109,
    'original_artifact': 17820976277,
    'original_artifact_sha256': 'a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c'}
plan = {'schema': 'p196-completion26-source-selection-plan/v1',
    'status': 'DRAFT_MISSING_FINAL_BINDINGS' if missing else 'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING',
    'accepted380_core_sha256': context['accepted_core_sha256'],
    'original_completion25_source_commit': context['original_source_commit'],
    'previous_targets': previous, 'new_targets': new_targets,
    'lineage_files': lineage_files, 'preventive_deltas': preventive,
    'source_context': context, 'missing_inputs': sorted(set(missing)),
    'selected_module_count': len(previous) + len(new_targets),
    'selected_endpoint_count': sum(len(x['endpoints']) for x in previous + new_targets)}
(HERE / 'selection_plan.json').write_text(enc(plan))
(HERE / 'context_plan.json').write_text(enc(context))
pins = {str(f.relative_to(HERE)): {'sha256': sha(f.read_bytes()), 'bytes': f.stat().st_size}
        for f in sorted((HERE / 'inputs').rglob('*')) if f.is_file()}
for name in ['lean_source.py', 'selection_plan.json', 'context_plan.json']:
    f = HERE / name; pins[name] = {'sha256': sha(f.read_bytes()), 'bytes': f.stat().st_size}
(HERE / 'input_pins_final.json').write_text(enc(pins))
print(enc({'status': plan['status'], 'modules': plan['selected_module_count'],
    'endpoints': plan['selected_endpoint_count'], 'previous': len(previous),
    'new': len(new_targets), 'missing': plan['missing_inputs'], 'input_files': len(pins)}))
