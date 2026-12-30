"""Check source relocation only; does not execute Lean or any finite predicate."""
from pathlib import Path
import ast
import hashlib
import json
import re

root = Path(__file__).resolve().parent
s = (root / 'original/PrefixWindow45.lean.txt').read_text()
sha = lambda x: hashlib.sha256(x.encode()).hexdigest()
expected = '3c80d653b7de6391fc85e395b9c56c25c4807584fb584276161e798a77097d12'
assert sha(s) == expected
ns = s[s.index('namespace W20ScalarT240.PrefixWindow45'):s.index('def domain45')]
data = s[s.index('def domain45'):s.index('private theorem edge_bounds')]
close = 'end W20ScalarT240.PrefixWindow45\n'
groups = [
    ('checked45_4', 'PrefixWindow45Phase45Head4', 'checked45_9_a00'),
    ('checked45_9', 'PrefixWindow45Phase45Head9', 'checked46_9_a00'),
    ('checked46_9', 'PrefixWindow45Phase46', 'checked47_13_a00'),
    ('checked47_13', 'PrefixWindow45Phase47', 'checked48_7_a00'),
    ('checked48_7', 'PrefixWindow45Phase48', 'checked49_10'),
]
prefix = 'candidate/P196/W20ScalarT240/'
outputs = {prefix + 'PrefixWindow45Data.lean.txt': s[:s.index('def domain45')] + data + close}
mapping = {'schema': 1, 'status': 'SOURCE-ONLY; compilation/replay/resource compliance unmeasured',
           'original_git_blob': 'c784949c725b1b9cf1ed47479e3fc56bda45e789',
           'original_sha256': expected, 'original_bytes': len(s.encode()),
           'shared_definitions': re.findall(r'^def (\w+)', data, re.M),
           'original_public_theorems': re.findall(r'^theorem (\w+)', s, re.M),
           'aggregate_contracts': [], 'private_leaf_proofs': {}, 'files': {}}
for name, module, next_name in groups:
    block = s[s.index('private theorem ' + name + '_a00'):s.index('private theorem ' + next_name)]
    changed = block.replace('private theorem ' + name + ' :', 'theorem ' + name + ' :')
    assert block.count('private theorem ' + name + ' :') == 1
    path = prefix + module + '.lean.txt'
    outputs[path] = 'import P196.W20ScalarT240.PrefixWindow45Data\n\n' + ns + changed + close
    aggregate = block[block.index('private theorem ' + name + ' :'):].rstrip()
    contract, body = aggregate.split(':= by', 1)
    mapping['aggregate_contracts'].append({
        'name': 'W20ScalarT240.PrefixWindow45.' + name,
        'module': 'P196.W20ScalarT240.' + module,
        'statement': contract.removeprefix('private ').rstrip(),
        'proof_body_sha256': sha(body), 'body_changed': False,
        'visibility_edit': 'remove private from aggregate only',
        'private_leaf_count': 19, 'tuple_count_per_leaf': 19 * 19 * 2,
        'tuple_count_per_module': 19 * 19 * 19 * 2})
    leaves = re.findall(r'(private theorem (' + re.escape(name) + r'_a\d+) :.*?:= by decide \+kernel)\n', block, re.S)
    assert len(leaves) == 19
    for text, leaf in leaves:
        assert text in outputs[path]
        mapping['private_leaf_proofs'][leaf] = {'path': path, 'sha256': sha(text), 'text_unchanged': True}
helpers = s[s.index('private theorem edge_bounds'):s.index('private theorem checked45_4_a00')]
tail = s[s.index('private theorem checked49_10'):]
facade = prefix + 'PrefixWindow45.lean.txt'
outputs[facade] = '\n'.join('import P196.W20ScalarT240.' + m for _, m, _ in groups) + '\n\n' + ns + helpers + tail
assert len(mapping['shared_definitions']) == 11
assert len(mapping['original_public_theorems']) == 10
assert len(mapping['private_leaf_proofs']) == 95
assert re.findall(r'^theorem (\w+)', outputs[facade], re.M) == mapping['original_public_theorems']
assert sum(x.count('by decide +kernel') for x in outputs.values()) == s.count('by decide +kernel') == 101
mapping['facade_unchanged_tail_sha256'] = sha(tail)
mapping['facade_private_helpers_sha256'] = sha(helpers)
mapping['literal_counts'] = {n: len(ast.literal_eval(v)) for n, v in re.findall(r'^def (domain\d+|triples45) : List \(List Nat\) := (.*)$', s, re.M)}
for path, text in outputs.items():
    assert (root / path).read_text() == text, 'Candidate text differs: ' + path
    mapping['files'][path] = {'bytes': len(text.encode()), 'sha256': sha(text), 'kernel_decide_blocks': text.count('by decide +kernel')}
mapping['scope'] = {'candidate_modules': 7, 'added_support_modules': 6, 'existing_public_module_path_unchanged': True,
                    'existing_public_statements_and_bodies_unchanged': True,
                    'possible_added_aggregate_audits': 5, 'new_mathematical_results': 0,
                    'finite_predicates_executed_by_this_check': 0,
                    'active21_or_prepared29_sources_modified': False}
(root / 'MANIFEST.json').write_text(json.dumps(mapping, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'candidate_modules': 7, 'private_leaves_unchanged': 95, 'public_theorems_unchanged': 10,
                  'definitions_unchanged': 11, 'finite_predicates_executed': 0, 'result': 'SOURCE MAPPING PASS'}))
