from pathlib import Path
import ast, hashlib, json, re

SOURCE = Path('/workspace/scratch/ffba608bf883/provenance/phase31_head_pullback_candidate')
ROOT = Path('/workspace/scratch/ffba608bf883/provenance/phase31_thirty_eight_source_candidate')
OUT = Path('/tmp/p196_phase31_head_pullback_static_review_0b41_b171')
RAW_REVIEW = Path('/tmp/p196_phase35_heads_static_review_054612b9')
PHYSICAL_REVIEW = Path('/tmp/p196_phase35_head_physical_static_review_96e3d4c6')
def digest(data):
    return hashlib.sha256(data).hexdigest()
def put(path, data):
    dest = OUT / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        assert dest.read_bytes() == data, str(dest)
    else:
        dest.write_bytes(data)
    return {'path': path, 'sha256': digest(data), 'bytes': len(data)}
def capture(source, path, expected):
    data = source.read_bytes()
    assert digest(data) == expected, str(source)
    return put(path, data)
def put_json(path, value):
    return put(path, (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode())

current = [
    capture(SOURCE / 'RootEightPhaseThirtyOneHeads.lean', 'sources/RootEightPhaseThirtyOneHeads.lean', '0b41fed91ce9818a466421f40cfcb80b4912f495ee266ae4b0abb8eb0f19e970'),
    capture(SOURCE / 'RootEightPhaseThirtyOneHeadPhysical.lean', 'sources/RootEightPhaseThirtyOneHeadPhysical.lean', 'b1711c2700a1306922a8ab5be8539839205da611fe2266a7f44b7aaf23847c56'),
    capture(SOURCE / 'manifest.json', 'source_manifest.json', '0917b9abcb68f2d39095091c86ea8eca5635e7dedd4c674cf0c6f3cef4ba550e'),
    capture(SOURCE / 'endpoint_registry.json', 'endpoint_registry.json', '85469d46584e03c05b25adde3efbe46e2032df7e0bfbc4ac2c0877965cb09159'),
    capture(SOURCE / 'dependency_bindings.json', 'author_dependency_bindings.json', '3ebb7b9aecbefef1f73bf92f8d445942b584cfe9abf4e7d148cc387c71a941fe'),
]
dependencies = []
for name, source, expected in [
    ('RootEightPhaseThirtyTwoPrefix', RAW_REVIEW / 'sources/RootEightPhaseThirtyTwoPrefix.lean', '8ab38cdb66eb4e509186a51ad7d6baaf685f00f34703198fe8256c707b51e3c7'),
    ('RootEightPhaseTwentyEightPhysical', RAW_REVIEW / 'sources/RootEightPhaseTwentyEightPhysical.lean', '7c40949737452a4718e94e67c2f76c654319d3929980855f63152c5144f414d9'),
    ('RootEightPhaseThirtyFiveHeadPhysical', ROOT / 'RootEightPhaseThirtyFiveHeadPhysical.lean', '96e3d4c6a91e1248b6d4b66b094f12b4c95af0173cbb71bc79ae1ac5baa7067b'),
    ('RootEightPhaseThirtyFiveHeads', ROOT / 'RootEightPhaseThirtyFiveHeads.lean', '054612b9fc7a555e2e7d235d2252ca6000ef7c78d535fd680ce8cb47a8ead6c0'),
    ('RootEightPhaseThirtyEightPhysical', ROOT / 'RootEightPhaseThirtyEightPhysical.lean', '94117a175084b2836e133cf95bd396b263dac7fcef6babc99fceab44be8dca8a'),
]:
    pin = capture(source, 'dependencies/' + name + '.lean', expected)
    dependencies.append({'module': 'P196.UniformCapLeftTailDynamics.' + name, **pin, 'status': 'SOURCE_ONLY_OWN_PROOF_PENDING'})
reviews = [
    capture(RAW_REVIEW / 'review.json', 'adopted_reviews/raw33_35_review.json', '0306c6371e16d01fab13849368aee9e547cb92d4c8dfd429817a70f06551bb55'),
    capture(PHYSICAL_REVIEW / 'review.json', 'adopted_reviews/physical33_35_review.json', '5369f4d7eba70a2f24f39b049a7d672eee3e83620bef72acd76074877f0dbb41'),
    capture(ROOT / 'physical_root_review.json', 'adopted_reviews/root31_38_physical_review.json', 'b7505fda23f2ef874dcb5b2b9939a9920bf59acceb8aa8108b3cbe90016f1275'),
]
accepted = [
    capture(RAW_REVIEW / 'accepted_support/P196_UniformCapLeftTailDynamics_RootEightBackwardArithmetic.lean', 'accepted_support/RootEightBackwardArithmetic.lean', 'c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56'),
    capture(RAW_REVIEW / 'accepted_support/P196_N152CarrySeparation_NeutralRunInverse.lean', 'accepted_support/NeutralRunInverse.lean', 'bc1a20736048b5e2cc991c62b9ba2a30a13c9c59d114833312a07d62fe81640c'),
]
manifest = json.loads((SOURCE / 'manifest.json').read_text())
registry = json.loads((SOURCE / 'endpoint_registry.json').read_text())
author_bindings = json.loads((SOURCE / 'dependency_bindings.json').read_text())
assert manifest['module_count'] == 2 and manifest['endpoint_count'] == registry['endpoint_count'] == 3
assert manifest['selected_completion27'] is False
sources = {}
for row, pin, registered in zip(manifest['modules'], current[:2], registry['modules']):
    text = (SOURCE / row['source_path']).read_text()
    sources[row['module']] = text
    assert row['source_sha256'] == pin['sha256'] == registered['source_sha256']
    assert row['source_bytes'] == pin['bytes']
    assert row['module'] == registered['module']
    assert re.findall(r'^import (\S+)\s*$', text, re.M) == row['imports']
    endpoints = ['UniformCapLeftTailDynamics.' + name for name in re.findall(r'^#print axioms (\S+)\s*$', text, re.M)]
    assert endpoints == row['endpoints'] == registered['endpoints']
    assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in text
    assert not re.search(r'\b(?:sorry|admit|native_decide|by_contra|unsafe)\b', text)
for row, pin in zip(author_bindings['dependencies'], dependencies):
    assert row['module'] == pin['module'] and row['source_sha256'] == pin['sha256'] and row['source_bytes'] == pin['bytes']
raw = sources[manifest['modules'][0]['module']]
physical = sources[manifest['modules'][1]['module']]
literal = re.search(r'\(a,c,s\)∈\((\[.*?\]) :', raw, re.S).group(1)
rows = [list(row) for row in ast.literal_eval(literal)]
assert rows == manifest['state_rows'] == [[2,1,9],[7,0,9],[3,0,10],[7,1,10],[4,0,12],[8,1,12]]
assert re.findall(r'phase30_digit_preimage u q (\d+) hu18 hq', raw) == ['5','6','8']
assert '(B++[16]).getLastD 0' in raw and 'List.getLastD_concat' in raw
assert 'let c := exitCarry T.reverse 0' in raw
assert 'exitCarry R.reverse 0' in raw
assert 'rcases htrace with ⟨h31,_,hr31,hrow32,h32,hm32,_⟩' in physical
assert '(Q 31) (Q 32) (Q 33) h31 h32 hr31 hrow32 hm32 hs' in physical
assert '⟨hends,B,h16,h19,h23,h27,h25,h31,h33,hq34⟩' in physical
assert 'phase31_thirty_eight_first_head_states Q h31 h33' in physical

bindings = {
    'schema': 'p196-phase31-first-head-independent-bindings/v1',
    'status': 'EXACT_SOURCE_API_BINDINGS',
    'current_inputs': current, 'dependencies': dependencies,
    'adopted_reviews': reviews, 'accepted_source_apis': accepted,
    'accepted_context': {'count': 394, 'core_sha256': 'fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'},
    'actual_carries': {'c31': 'exitCarry (Q 31).tail.reverse 0', 'q32': 'exitCarry (Q 32).tail.reverse 0'},
    'physical_trace_selected_positions': {'1': 'bounded Q31', '3': 'exitCarry Q31.reverse 0=0', '4': 'Q32=aligned Q31 0 0', '5': 'bounded Q32', '6': 'phase32Prefix Q32=Q33++[16]'},
    'state_rows': rows, 'state_columns': manifest['state_columns'],
    'source_only': True, 'accepted_object_bytes_opened': False,
}
bindings_pin = put_json('dependency_bindings.json', bindings)
validation = {
    'schema': 'p196-phase31-first-head-data-validation/v1',
    'status': 'PASS_NATIVE_SOURCE_DATA_ONLY',
    'module_count': 2, 'endpoint_count': 3, 'selected_completion27': False,
    'checks': ['All five current source/registry/manifest/binding pins', 'All five pending dependency hashes and byte counts', 'Exact three adopted review hashes', 'Exact two accepted source API hashes', 'Imports, explicit namespaces and registered printed endpoints', 'Literal state rows and existing macro parameter bindings', 'Actual zero-inlet reverse-tail carries and unchanged terminal16', 'First-six-field trace projection and preserved existential/traces'],
    'bindings': bindings_pin,
    'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
    'full_intake_calls': 0, 'accepted_object_reads': 0, 'source_edits': 0,
}
validation_pin = put_json('validation.json', validation)
review = {
    'schema': 'p196-phase31-first-head-independent-static-review/v1',
    'status': 'PASS_STATIC_MATHEMATICS_SOURCE_API_AND_SAME_Q_BINDINGS_PROOF_PENDING',
    'reviewer': 'environment_recovery', 'author': 'left_tail_research',
    'scope': {'new_modules': 2, 'new_endpoint_audits': 3, 'selected_completion27': False},
    'sources': current[:2], 'source_manifest': current[2], 'registry': current[3],
    'dependency_bindings': bindings_pin, 'validation': validation_pin,
    'adopted_reviews': reviews,
    'endpoints': [endpoint for row in manifest['modules'] for endpoint in row['endpoints']],
    'findings': [
        {'topic': 'Empty source boundary', 'result': 'When A=[], its actual aligned word U is empty and the complete phase32 map is [12]=B++[16]. Taking getLastD 0 preserves the terminal16 and yields 12=16. The proof establishes A nonempty without assuming a nonempty tail.'},
        {'topic': 'Exact reverse carry and aligned first cell', 'result': 'For A=a::T, c=exitCarry T.reverse 0 is the actual zero-inlet reverse-tail carry and c<=1. The actual full reverse outlet zero gives (a+c)/10=0, hence a<10 and a+c<10. The complete aligned equality therefore gives U=u::R with u=2*a+c and R=aligned T (a/10) 0; both u<=18 and R bounded come from the same U bound.'},
        {'topic': 'Complete phase32 map', 'result': 'The permitted B heads make B nonempty. The first cell of the complete phase32 map gives (u+1)%10+3+(u+exitCarry R.reverse 0)/10=B.headD 0, retaining the actual R reverse-inlet-zero carry and its bound. No crop or separately chosen carry replaces this equation.'},
        {'topic': 'Six correlated states', 'result': 'The exact accepted digit_preimage_pair API is called through phase30_digit_preimage with d=5,6,8. It yields u in {5,14}, {6,15}, {8,17} respectively. The existing relation u=2*a+c and c<=1 then yields the six authored (a,c,s) rows, preserving the paired carry in every alternative. This is a conditional algebraic consequence, with no realization or cap-witness assertion.'},
        {'topic': 'Physical trace projection', 'result': 'The selected first six fields of the exact 24-field trace supply bounded Q31, the actual reverse-inlet-zero guard, Q32=aligned Q31 0 0, bounded Q32 and the complete terminal16 map. The adopted phase33/35 head state supplies precisely Q33.head in {9,10,12}; the raw theorem is applied to those same Q31/Q32/Q33 words.'},
        {'topic': 'Original phase12 boundary', 'result': 'The physical wrapper preserves ReturningLeftCap 0 Q, Q12=U++[2], the same existential B, every prior trace, the correlated phase25 and phase33/35 head states, and the existing phase34 reverse-tail implication. It appends Q31 nonemptiness and its correlated head state without replacing or weakening those facts.'},
        {'topic': 'Source mechanics', 'result': 'Namespace opens, manifest/import order, local abbreviation unfoldings, List getLastD/cons transport, nested conjunction patterns, private macro binding and all three printed endpoints match the pinned APIs. No source defect or forbidden proof escape was found.'},
    ],
    'independence': 'The new 0b41/b171 pair is independently reviewed here. The 0306, 5369 and b750 reviews are adopted byte-for-byte rather than re-proved. The underlying 8ab38 raw31-36 source was authored by this reviewer; its separate Root API review and own proof gate remain distinct obligations.',
    'limitations': ['No Lean elaboration, compiler, checker, scalar/cap query, full intake or accepted-object read was invoked.', 'All selected and pending dependency sources retain SOURCE_ONLY status until their own proof gates pass.', 'The six rows restrict a single given physical trace; they do not assert return existence or decide P196.'],
    'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
    'full_intake_calls': 0, 'accepted_object_reads': 0, 'accepted_proofs_rerun': 0,
    'source_edits': 0, 'p196_decided': False,
}
review_pin = put_json('review.json', review)
print(json.dumps({'directory': str(OUT), 'review': review_pin, 'dependency_bindings': bindings_pin, 'validation': validation_pin, 'status': review['status']}, ensure_ascii=False))
