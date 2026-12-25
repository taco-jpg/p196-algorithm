from pathlib import Path
import hashlib, json, re

root = Path(__file__).parent
bodies = json.loads((root / 'SOURCE_BODY_MAP.json').read_text())
delta = json.loads(bodies['EXACT_SOURCE_DELTA.json'])
source = bodies['draft/K3NotNineHighSecondAncestry.lean.txt']
original = bodies['original/K3NotNineHighSecondAncestry.lean.txt']
inverse = source
for change in reversed(delta['changes']):
    assert inverse.count(change['after']) == 1
    inverse = inverse.replace(change['after'], change['before'], 1)
assert inverse == original
endpoint = 'full_leaf_middle_second_clock010'
start = source.index('    (t L W : Nat)', source.index('theorem ' + endpoint))
end = source.index(' := by', start)
audit = bodies['FullTypeAudit.lean.txt']
audit_start = audit.index('    (t L W : Nat)')
audit_end = audit.index(' :=\n', audit_start)
assert source[start:end] == audit[audit_start:audit_end]
old_start = original.index('    (t L W : Nat)', original.index('theorem full_leaf_high_second_ancestry'))
old_end = original.index('    HeadCases', old_start)
new_end = source.index('    HeadCases', start)
assert source[start:new_end] == original[old_start:old_end]
helper_start = source.index('private theorem next_actual_zero')
helper_end = source.index('\n#check next_actual_zero', helper_start) + len('\n#check next_actual_zero\n')
helper = source[helper_start:helper_end]
assert helper in bodies['original/K3NotNineHighSecondExclusion.lean.txt']
assert len(helper.encode()) == 1149
assert hashlib.sha256(helper.encode()).hexdigest() == '59b9b6f4f2836268e1a3e91de3475d18b750515f19a9624d42c9e3eb76576011'
assert re.findall(r'^theorem (\S+)', source, re.M) == ['full_leaf_high_second_ancestry', endpoint]
assert re.findall(r'^set_option .*', source, re.M) == re.findall(r'^set_option .*', original, re.M)
assert re.findall(r'^import .*', source, re.M) == re.findall(r'^import .*', original, re.M) + ['import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual']
for forbidden in ['sorry', 'admit', 'native_decide']:
    assert not re.search(r'\b' + forbidden + r'\b', source)
receipt = {
    'status': 'PASS_TEXTUAL_DELTA_AND_LITERAL_TYPE_BINDINGS_UNCOMPILED',
    'source_commit': '13862b0e0da6256bf369e2f4a14aab38df822728',
    'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'source_bytes': len(source.encode()),
    'inverse_exact': True,
    'exact_two_insertions': True,
    'old_source_and_four_private_helpers_preserved': True,
    'eleven_premise_block_exact': True,
    'new_literal_type_audit_exact': True,
    'existing_transport_helper_and_check_exact': True,
    'public_endpoints': 2,
    'new_public_endpoints': 1,
    'new_module_count': 0,
    'source_options_unchanged': True,
    'source_or_predicate_or_compiler_execution': False,
}
(root / 'STATIC_SOURCE_API_CHECK.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
