from pathlib import Path
import hashlib, json, re

ROOT = Path('/workspace/scratch/ffba608bf883/provenance/phase31_thirty_eight_source_candidate')
OUT = Path('/tmp/p196_phase35_head_physical_static_review_96e3d4c6')
RAW_REVIEW = Path('/tmp/p196_phase35_heads_static_review_054612b9/review.json')
def digest(data):
    return hashlib.sha256(data).hexdigest()
def save_json(name, value):
    data = (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)
    return {'path': name, 'sha256': digest(data), 'bytes': len(data)}
def capture(source, target, expected):
    data = source.read_bytes()
    assert digest(data) == expected, str(source)
    dest = OUT / target
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        assert dest.read_bytes() == data, str(dest)
    else:
        dest.write_bytes(data)
    return {'path': target, 'sha256': digest(data), 'bytes': len(data)}

captures = [
    capture(ROOT / 'RootEightPhaseThirtyFiveHeadPhysical.lean', 'sources/RootEightPhaseThirtyFiveHeadPhysical.lean', '96e3d4c6a91e1248b6d4b66b094f12b4c95af0173cbb71bc79ae1ac5baa7067b'),
    capture(ROOT / 'RootEightPhaseThirtyEightPhysical.lean', 'dependencies/RootEightPhaseThirtyEightPhysical.lean', '94117a175084b2836e133cf95bd396b263dac7fcef6babc99fceab44be8dca8a'),
    capture(ROOT / 'RootEightPhaseThirtyFiveHeads.lean', 'dependencies/RootEightPhaseThirtyFiveHeads.lean', '054612b9fc7a555e2e7d235d2252ca6000ef7c78d535fd680ce8cb47a8ead6c0'),
    capture(ROOT / 'phase35_head_physical_manifest.json', 'source_manifest.json', 'd8e95d39d77e225d6ff52a6fb006a19ce99591b561e75c5a094b6e3b899323c3'),
    capture(ROOT / 'physical_root_review.json', 'adopted_reviews/physical_root_review.json', 'b7505fda23f2ef874dcb5b2b9939a9920bf59acceb8aa8108b3cbe90016f1275'),
    capture(RAW_REVIEW, 'adopted_reviews/raw_head_review.json', '0306c6371e16d01fab13849368aee9e547cb92d4c8dfd429817a70f06551bb55'),
]
source = (ROOT / 'RootEightPhaseThirtyFiveHeadPhysical.lean').read_text()
manifest = json.loads((ROOT / 'phase35_head_physical_manifest.json').read_text())
row = manifest['modules'][0]
imports = re.findall(r'^import (\S+)\s*$', source, re.M)
prints = re.findall(r'^#print axioms (\S+)\s*$', source, re.M)
endpoints = ['UniformCapLeftTailDynamics.' + item for item in prints]
assert row['source_sha256'] == captures[0]['sha256']
assert row['source_bytes'] == captures[0]['bytes'] == 2799
assert imports == row['imports']
assert endpoints == row['endpoints'] and len(endpoints) == 2
assert manifest['module_count'] == 1 and manifest['endpoint_count'] == 2
assert manifest['selected_completion27'] is False
assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in source
assert not re.search(r'\b(?:sorry|admit|native_decide|by_contra|unsafe)\b', source)

trace_source = (ROOT / 'RootEightPhaseThirtyEightPhysical.lean').read_text()
trace = trace_source.split('abbrev PhaseThirtyOneThirtyEightTrace (Q : Nat → List Nat) : Prop :=\n', 1)[1].split('\ntheorem ', 1)[0]
trace_fields = [re.sub(r'\s+', ' ', part).strip() for part in trace.split(' ∧')]
assert len(trace_fields) == 24
match = re.search(r'rcases htrace with ⟨([^⟩]+)⟩', source)
binders = [part.strip() for part in match.group(1).split(',')]
expected_binders = ['_','_','_','_','h32','hm32','h33','hrow34','_','hr33','h34','hm34','h35','hrow36','_','hr35','h36','hm36','_','_','_','hne37','hhead37','_']
assert binders == expected_binders
expected_call = 'h33 h34 h35 h36 hbound hr33 hr35 hrow34 hrow36 hm34 hm36 hne37 hhead37'
assert expected_call in source
assert '⟨hends,B,h16,h19,h23,h27,h25,h31⟩' in source
assert '⟨hends,B,h16,h19,h23,h27,h25,h31,phase31_thirty_eight_head_states Q h31⟩' in source

binding = {
    'schema': 'p196-phase35-head-physical-dependency-bindings/v1',
    'status': 'EXACT_SOURCE_DATA_BINDINGS',
    'selected_source': captures[0],
    'direct_dependencies': captures[1:3],
    'adopted_reviews': captures[4:6],
    'trace_fields': [{'index': i + 1, 'field': field, 'binder': binders[i]} for i, field in enumerate(trace_fields)],
    'raw_theorem_argument_words': ['Q 33', 'Q 34', 'Q 35', 'Q 36', 'Q 37'],
    'raw_theorem_argument_facts': expected_call.split(),
    'preserved_existential': 'The identical B from returning_phase12_two_thirty_eight_trace',
    'proof_status': 'SOURCE_ONLY_UNCOMPILED',
}
binding_pin = save_json('dependency_bindings.json', binding)
validation = {
    'schema': 'p196-phase35-head-physical-data-validation/v1',
    'status': 'PASS_NATIVE_SOURCE_DATA_ONLY',
    'scope': {'new_modules': 1, 'new_endpoint_audits': 2, 'completion27_selected': False},
    'checks': ['Six exact source/manifest/review byte hashes', 'Manifest imports, endpoint names and byte size', 'Explicit accounting namespace', 'Exact 24-field trace and selected binder positions', 'Ordered same-Q raw arguments', 'Unchanged preceding existential and trace components'],
    'input_bindings': captures,
    'dependency_bindings': binding_pin,
    'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
    'full_intake_calls': 0, 'accepted_object_reads': 0, 'source_edits': 0,
}
validation_pin = save_json('validation.json', validation)
review = {
    'schema': 'p196-phase35-head-physical-independent-static-review/v1',
    'status': 'PASS_STATIC_SOURCE_API_AND_SAME_Q_BINDINGS_NATIVE_PROOF_PENDING',
    'reviewer': 'environment_recovery',
    'author': 'root',
    'scope': {'new_modules': 1, 'new_endpoint_audits': 2, 'selected_completion27': False},
    'source': captures[0], 'source_manifest': captures[3],
    'imports': imports, 'endpoints': endpoints,
    'dependency_bindings': binding_pin, 'validation': validation_pin,
    'adopted_reviews': captures[4:6],
    'findings': [
        {'topic': 'Exact trace projections', 'result': 'All 24 conjunction positions match the pinned PhaseThirtyOneThirtyEightTrace. The selected bounds, maps, reverse-inlet-one guards, Q37 nonemptiness and Q37 head-eight fact all belong to the same Q.'},
        {'topic': 'Q33 head bound', 'result': 'The phase32 bound uses actual bounded Q32 and rewrites only the exact whole prefix map phase32Prefix(Q32)=Q33++[16]. Both nil and cons cases establish Q33.headD 0<=13; the cons proof retains the actual first cell.'},
        {'topic': 'Raw API application', 'result': 'The arguments are exactly A=Q33, D=Q34, E=Q35, U=Q36, Z=Q37, followed by the four actual bounds, head bound, correct reverse inlet-one guards, complete aligned equalities, complete phase34/36 maps, and the actual Q37 nonempty/head-eight facts. No independently chosen carry replaces a word-derived carry.'},
        {'topic': 'Phase12 wrapper', 'result': 'The wrapper preserves the original ReturningLeftCap 0 Q hypothesis, Q12=U++[2], phase14 ends, the identical existential B, phase16-18 and phase19 traces, both later physical traces and the correlated phase25/27/29 head state. It appends the new same-Q conclusion to the already retained phase31-38 trace.'},
        {'topic': 'Source mechanics', 'result': 'The explicit N76UniformCapAccounting open covers ReturningLeftCap. The raw API names, tuple arity, argument order, namespace and two print-axioms declarations match the pinned dependencies and manifest. No forbidden proof placeholder or unreviewed proof escape was found.'},
    ],
    'independence': 'This review independently checks the new 96e3 physical source. It adopts the exact b750 review of Tail physical94117 and the exact 0306 review of Root raw0546. The underlying raw31-36 source8ab38 was authored by this reviewer and remains subject to its separate independent review and native proof gate.',
    'limitations': ['No Lean elaboration, compiler, checker or numeric query was invoked.', 'All new sources and pending dependencies remain uncompiled; static PASS is not theorem acceptance.', 'The conclusion is conditional on the same original trace and does not assert a return witness or decide P196.'],
    'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
    'accepted_proofs_rerun': 0, 'accepted_object_reads': 0,
    'full_intake_calls': 0, 'source_edits': 0, 'p196_decided': False,
}
review_pin = save_json('review.json', review)
print(json.dumps({'directory': str(OUT), 'review': review_pin, 'dependency_bindings': binding_pin, 'validation': validation_pin, 'status': review['status']}, ensure_ascii=False))
