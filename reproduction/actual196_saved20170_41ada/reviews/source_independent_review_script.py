"""Read-only source/data review of the original saved P196 action20170."""
from pathlib import Path
from collections import Counter
import csv
import hashlib
import json
import re
import sys

ROOT = Path('/workspace/scratch/41adaf5a294f')
BASE = ROOT / 'post_v13_defect_delta'
NEW = BASE / 'saved20170_binding'
OUT = Path(__file__).parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    source_path = NEW / 'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20170Original.lean'
    source = source_path.read_bytes()
    need(source == sys.argv[1].encode(), 'Immutable Git source differs')
    need(digest(source) == 'a080c258a23b1423053e8cdb784ed208846d60dc8d37e54c2515fb3d665e58c3', 'New source pin differs')
    selected = json.loads((NEW / 'selected_saved_inputs.json').read_text())
    inputs = BASE / 'saved20168_binding/inputs'
    raw = {}
    for name, expected in selected['input_pins'].items():
        raw[name] = (inputs / name).read_bytes()
        need(digest(raw[name]) == expected, 'Original input pin differs: ' + name)
    records = [line for line in raw['rebased_core.lrat'].decode().splitlines()
               if line.split() and line.split()[0] == '20170']
    need(records == ['20170 -10958 6010 0 1198 9595 1197 18026 0',
                     '20170 d 18026 0'], 'Original addition/deletion records differ')
    need(records == selected['trace_records'], 'Selected trace records differ')
    projection = [row for row in csv.DictReader(raw['saved_shape_representatives.csv'].decode().splitlines())
                  if row['saved_action_id'] == '20170']
    need(projection == [{'saved_action_id': '20170', 'signed_sorted_representative_id': '19502'}],
         'Existing shape projection differs')
    core = raw['rebased_core.cnf'].decode().splitlines()
    need([s for s in core if s.startswith('p ')] == ['p cnf 12063 19462'], 'Original core header differs')
    clauses = [s.strip() for s in core if s.strip() and not s.startswith(('c', 'p'))]
    need(len(clauses) == 19462, 'Original core clause count differs')
    hints = [1198, 9595, 1197, 18026]
    hint_lines = {str(i): clauses[i - 1] for i in hints}
    need(hint_lines == selected['initial_hint_lines'], 'Exact original hint clauses differ')
    local_formula = [tuple(int(x) for x in clauses[i - 1].split()[:-1]) for i in hints]
    local_formula += [(10958,), (-6010,)]
    shape = [[(2, True)], [(3, True)], [(2, False), (3, False), (4, True)],
             [(0, True), (1, True), (4, False)], [(0, False)], [(1, False)]]
    rename = [10957, 6009, 5427, 5424, 5038]
    transported = [tuple((rename[v] + 1) * (1 if positive != (v == 0) else -1)
                         for v, positive in clause) for clause in shape]
    normalize = lambda formula: Counter(tuple(sorted(clause)) for clause in formula)
    need(normalize(transported) == normalize(local_formula), 'Signed formula is not a clause permutation')
    derivation = json.loads((NEW / 'source_derivation.json').read_text())
    original_path = BASE / 'saved20169_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20169Original.lean'
    original = original_path.read_text()
    need(digest(original.encode()) == derivation['original_sha256'], 'Accepted20169 source differs')
    forward = original
    for edit in derivation['changes']:
        need(forward.count(edit['before']) == edit['occurrences'], 'Forward edit count differs')
        forward = forward.replace(edit['before'], edit['after'])
    need(forward.encode() == source, 'Forward six-edit recovery differs')
    inverse = source.decode()
    for edit in reversed(derivation['changes']):
        need(inverse.count(edit['after']) == edit['occurrences'], 'Inverse edit count differs')
        inverse = inverse.replace(edit['after'], edit['before'])
    need(inverse == original, 'Inverse source recovery differs')
    endpoints = ['formula_binding', 'local_unsat', 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']
    need(re.findall(r'^theorem (\w+)', source.decode(), re.M) == endpoints, 'Public theorem list differs')
    need(re.findall(r'^#print axioms (\w+)', source.decode(), re.M) == endpoints, 'Ordered axiom audit list differs')
    need(re.search(r'\b(sorry|admit|axiom|native_decide)\b', '\n'.join(
        s for s in source.decode().splitlines() if not s.startswith('#print axioms'))) is None,
        'Forbidden proof token')
    donor = BASE / 'saved20169_binding/packet/accepted/pattern19502'
    donor_source = digest((donor / 'source.lean').read_bytes())
    donor_object = digest((donor / 'module.olean').read_bytes())
    need(donor_source == '13c3fe0d4b75dd956e996a3eaea15307d991f77922052e39e9e22d9abf12567d', 'Accepted donor source differs')
    need(donor_object == '3b5a25545989ad3c871deda85475c57dcd3ed0b06d83265fa1c215cb2db51f2f', 'Accepted donor object differs')
    receipt = json.loads((donor / 'readback.json').read_text())
    module = next(x for x in receipt['modules'] if x['module'].endswith('.Pattern19502Reuse'))
    need(module['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
         module['source_sha256'] == donor_source and module['object_sha256'] == donor_object,
         'Accepted donor receipt differs')
    need(20170 - 19462 - 1 == 707, 'Original learned index differs')
    report = {
        'schema': 'p196-saved20170-independent-root-source-review-v1',
        'status': 'PASS_SOURCE_AND_ORIGINAL_BINDING_ONLY_FIRST_VERIFICATION_PENDING',
        'source_commit': 'c0036020b23a3f10b838dd059f5a9d5d3eea4c9b',
        'source_git_blob': '41b502bb0b2bb66b03826a26d02647df91bca5a0',
        'source_sha256': digest(source), 'source_bytes': len(source),
        'accepted_predecessor_source_sha256': derivation['original_sha256'],
        'exact_forward_inverse_edits': len(derivation['changes']),
        'action': 20170, 'learned_index': 707, 'trace_records': records,
        'original_hint_ids': hints, 'initial_hint_lines': hint_lines,
        'existing_shape_projection': projection[0], 'original_input_sha256': selected['input_pins'],
        'signed_formula_clause_permutation': 'EXACT',
        'signed_dense_to_saved_zero_based': rename, 'flip': 'v == 0',
        'donor_source_sha256': donor_source, 'donor_object_sha256': donor_object,
        'donor_status': module['status'],
        'complete_intended_endpoints': {
            'formula_binding': 'Exact signed19502 formula is clausewise equal to the original saved localFormula at707.',
            'local_unsat': 'Original localFormula707 is unsatisfiable by the accepted signed donor theorem.',
            'hint_indices_exact': 'Original zero-based hints are exactly [1197,9594,1196,18025].',
            'hint_indices_initial': 'Every named original hint is below19462.',
            'compactCore_entails': 'The original compactCore entails learnedClause707 using only its original initial hints.'
        },
        'review_scope': 'Independent source, exact original input, accepted donor receipt, and structural signed-clause comparison only.',
        'operational_gate_review': 'SEPARATE_PENDING_ENVIRONMENT_REVIEW',
        'new_Lean_calls': 0, 'new_RUP_checks': 0, 'shape_census_runs': 0,
        'solver_calls': 0, 'accepted_proof_replays': 0,
        'full_saved22_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED'
    }
    result = OUT / 'independent_review.json'
    need(not result.exists(), 'Completed independent source review already exists')
    result.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'path': str(result), 'sha256': digest(result.read_bytes()), 'status': report['status']}))


if __name__ == '__main__':
    main()
