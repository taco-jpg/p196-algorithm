from pathlib import Path
import collections
import csv
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
OUT = ROOT / 'post_v13_defect_delta/saved20203_20278_batch'
INPUTS = ROOT / 'post_v13_defect_delta/saved20168_binding/inputs'
TEMPLATE = ROOT / 'post_v13_defect_delta/saved20170_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20170Original.lean'
IDS = list(range(20203, 20279))
PINS = {
    'rebased_core.cnf': '39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529',
    'rebased_core.lrat': '9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1',
    'saved_shape_representatives.csv': '84e14cf4d181e4ae55d773d689b470546e31d0714177b2a07752d84cd4fd5422',
}
TEMPLATE_SHA = 'a080c258a23b1423053e8cdb784ed208846d60dc8d37e54c2515fb3d665e58c3'
IMPORTS = 'import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse\nimport P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings\n\n'

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def gitblob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

for name, digest in PINS.items():
    require(sha((INPUTS/name).read_bytes()) == digest, 'input pin: ' + name)
template = TEMPLATE.read_text()
require(sha(template.encode()) == TEMPLATE_SHA, 'accepted template pin')
require(template.startswith(IMPORTS), 'exact two accepted imports')
require(not (OUT/'source_manifest.json').exists(), 'fresh source generation only')

with (INPUTS/'saved_shape_representatives.csv').open(newline='') as f:
    projection = {int(r['saved_action_id']): r for r in csv.DictReader(f)
                  if int(r['saved_action_id']) in IDS}
require(set(projection) == set(IDS), 'exact projected interval')
for action, row in projection.items():
    require(int(row['signed_sorted_representative_id']) == 19502, 'accepted shape locator')

core_lines = []
header = None
for line in (INPUTS/'rebased_core.cnf').read_text().splitlines():
    if line.startswith('c') or not line.strip():
        continue
    if line.startswith('p '):
        require(header is None, 'single CNF header')
        header = line
    else:
        vals = list(map(int, line.split()))
        require(vals[-1] == 0 and 0 not in vals[:-1], 'original CNF record boundary')
        core_lines.append((line, vals[:-1]))
require(header == 'p cnf 12063 19462' and len(core_lines) == 19462, 'original core inventory')

records = {i: [] for i in IDS}
for line in (INPUTS/'rebased_core.lrat').read_text().splitlines():
    fields = line.split()
    if fields and fields[0].isdigit() and int(fields[0]) in records:
        records[int(fields[0])].append(line)

pattern = [[(2, True)], [(3, True)],
           [(2, False), (3, False), (4, True)],
           [(0, True), (1, True), (4, False)],
           [(0, False)], [(1, False)]]
selected = []
instances = []
for action in IDS:
    additions = [s for s in records[action] if s.split()[1] != 'd']
    require(len(additions) == 1, 'one original addition')
    fields = list(map(int, additions[0].split()))
    require(fields[0] == action, 'original addition identity')
    zero = fields.index(0)
    learned = fields[1:zero]
    hints = fields[zero+1:-1]
    require(fields[-1] == 0 and 0 not in hints, 'exact original hint boundary')
    require(len(learned) == 2 and len(hints) == 4, 'selected pattern arity')
    require(all(1 <= k <= 19462 for k in hints), 'four initial hint clauses')
    hint_clauses = [core_lines[k-1][1] for k in hints]
    units = [c[0] for c in hint_clauses if len(c) == 1]
    triples = [c for c in hint_clauses if len(c) == 3]
    require(len(units) == 2 and len(triples) == 2, 'two units and two triples')
    middle_rows = [c for c in triples if -units[0] in c and -units[1] in c]
    require(len(middle_rows) == 1, 'unique middle clause')
    middle = [z for z in middle_rows[0] if z not in [-units[0], -units[1]]]
    require(len(middle) == 1, 'unique middle literal')
    signed = learned + units + middle
    require(len({abs(x) for x in signed}) == 5, 'five saved variables')
    rename = [abs(x)-1 for x in signed]
    flip = [x < 0 for x in signed]
    def subst(v, b):
        positive = (b != flip[v])
        return (rename[v]+1) * (1 if positive else -1)
    mapped = [[subst(v, b) for v, b in clause] for clause in pattern]
    actual = hint_clauses + [[-x] for x in learned]
    canonical = lambda cnf: collections.Counter(tuple(sorted(c)) for c in cnf)
    require(canonical(mapped) == canonical(actual), 'literal clause-permutation binding')
    rename_text = (f'if v = 0 then {rename[0]} else if v = 1 then {rename[1]} else\n'
                   f'  if v = 2 then {rename[2]} else if v = 3 then {rename[3]} else\n'
                   f'  if v = 4 then {rename[4]} else 0')
    true_slots = [f'v == {i}' for i, b in enumerate(flip) if b]
    flip_text = ' || '.join(true_slots) if true_slots else 'false'
    changes = [
        {'before': 'SavedRup20170Original', 'after': f'SavedRup{action}Original', 'occurrences': 2},
        {'before': 'action20170, learned index707', 'after': f'action{action}, learned index{action-19463}', 'occurrences': 1},
        {'before': '\u27e8707, by decide\u27e9', 'after': f'\u27e8{action-19463}, by decide\u27e9', 'occurrences': 1},
        {'before': 'if v = 0 then 10957 else if v = 1 then 6009 else\n  if v = 2 then 5427 else if v = 3 then 5424 else\n  if v = 4 then 5038 else 0', 'after': rename_text, 'occurrences': 1},
        {'before': 'private def flip (v : Nat) : Bool := v == 0', 'after': 'private def flip (' + ('v' if true_slots else '_v') + ' : Nat) : Bool := ' + flip_text, 'occurrences': 1},
        {'before': '[1197, 9594, 1196, 18025]', 'after': '[' + ', '.join(str(k-1) for k in hints) + ']', 'occurrences': 1},
    ]
    text = template
    for c in changes:
        require(text.count(c['before']) == c['occurrences'], 'unique forward substitution')
        text = text.replace(c['before'], c['after'])
    restored = text
    for c in reversed(changes):
        require(restored.count(c['after']) == c['occurrences'], 'unique inverse substitution')
        restored = restored.replace(c['after'], c['before'])
    require(restored == template, 'byte-exact accepted-template inverse')
    endpoints = ['formula_binding', 'local_unsat', 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']
    selected.append({'saved_action_id': action, 'learned_index': action-19463,
                     'projection': projection[action], 'trace_records': records[action],
                     'addition': additions[0], 'learned_clause': learned, 'original_hint_ids': hints,
                     'initial_hint_lines': {str(k): core_lines[k-1][0] for k in hints},
                     'signed_dense_to_saved_zero_based': rename, 'signed_dense_flip': flip,
                     'literal_permutation_binding': 'EXACT', 'new_RUP_check': False})
    instances.append({'saved_action_id': action, 'learned_index': action-19463,
                      'changes': changes, 'source_sha256': sha(text.encode()),
                      'source_bytes': len(text.encode()), 'inverse_recovery': 'EXACT',
                      'endpoints': ['Agent104.DFASafety.Native22Refutation.SavedRup'+str(action)+'Original.'+e for e in endpoints],
                      'text': text})

rows = []
for first in [20203, 20219, 20235, 20251, 20267]:
    last = min(first+15, IDS[-1])
    group = [r for r in instances if first <= r['saved_action_id'] <= last]
    name = f'P196.FoldedDFAMonitor.Native22Refutation.SavedRup{first}_{last}Original'
    body = IMPORTS + '\n'.join(r['text'][len(IMPORTS):] for r in group)
    path = OUT/'lean'/Path(*name.split('.')).with_suffix('.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body)
    rows.append({'module': name, 'path': str(path.relative_to(OUT)),
                 'bytes': len(body.encode()), 'sha256': sha(body.encode()), 'git_blob': gitblob(body.encode()),
                 'saved_ids': list(range(first, last+1)),
                 'endpoints': [e for r in group for e in r['endpoints']]})
for r in instances:
    del r['text']

write_json(OUT/'selected_saved_inputs.json', {
    'schema': 'p196-saved20203-20278-literal-input-selection-v1',
    'input_pins': PINS, 'original_core_header': header, 'rows': selected,
    'source_literal_binding_checks': len(IDS), 'proof_calls': 0, 'RUP_checks': 0,
    'solver_calls': 0, 'shape_census_runs': 0,
})
write_json(OUT/'source_derivation.json', {
    'schema': 'p196-saved20203-20278-exact-source-derivation-v1',
    'accepted_template_path': str(TEMPLATE), 'accepted_template_sha256': TEMPLATE_SHA,
    'grouping': 'Two imports once per module, then at most sixteen unchanged per-instance namespace bodies in ascending action order; final group has twelve.',
    'inverse_recovery': 'EXACT_FOR_EACH_FULL_ORIGINAL_TEMPLATE', 'instances': instances,
    'new_modules': 5, 'endpoints': 380, 'owned_saved_ids': IDS,
    'learned_indices': [x-19463 for x in IDS], 'new_RUP_checks': 0,
    'old_import_builds': 0, 'old_proof_replays': 0, 'solver_calls': 0,
    'shape_census_runs': 0, 'proof_calls': 0, 'status': 'SOURCE_ONLY_UNCOMPILED',
    'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED',
})
write_json(OUT/'source_manifest.json', {
    'schema': 'p196-saved20203-20278-source-manifest-v1', 'status': 'SOURCE_ONLY_UNCOMPILED',
    'modules': rows, 'module_count': 5, 'endpoint_count': 380,
    'owned_saved_ids': IDS, 'accepted_pattern_source_sha256': '13c3fe0d4b75dd956e996a3eaea15307d991f77922052e39e9e22d9abf12567d',
    'accepted_pattern_object_sha256': '3b5a25545989ad3c871deda85475c57dcd3ed0b06d83265fa1c215cb2db51f2f',
    'accepted_pattern_official_receipt_sha256': '07a72289cf877591cff9fa33fb4e7b8499e50ab3a7f4337a041676cfa3b16af6',
    'input_pins': PINS, 'old_proof_replays': 0, 'RUP_checks': 0,
    'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED',
})
print(json.dumps({'status': 'SOURCE_ONLY_UNCOMPILED', 'actions': [IDS[0], IDS[-1]],
                  'modules': [{k:v for k,v in r.items() if k != 'endpoints'} for r in rows],
                  'endpoints': 380, 'proof_calls': 0, 'RUP_checks': 0, 'shape_census_runs': 0}, indent=2))
