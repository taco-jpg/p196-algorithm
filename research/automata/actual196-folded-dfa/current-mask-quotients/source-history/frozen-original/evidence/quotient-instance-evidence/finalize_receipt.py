from pathlib import Path
import base64
import gzip
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROJECT = ROOT / 'lean'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((HERE / name).read_text())


stages = {
    'data_compile': read('attempt04-data-compile-command.json'),
    'data_replay': read('attempt04-data-replay-command.json'),
    'main_compile': read('attempt05-main-compile-command.json'),
    'main_replay': read('attempt05-main-replay-command.json'),
    'imported_audit': read('attempt05-imported-audit-command.json'),
}
assert all(stage['exit_code'] == 0 for stage in stages.values())
for label in ['data', 'main']:
    compile = stages[label + '_compile']
    replay = stages[label + '_replay']
    assert compile['source_sha256'] == replay['source_sha256']
    assert compile['object_sha256_after'] == replay['object_sha256_before']
    assert replay['object_sha256_before'] == replay['object_sha256_after']

audit = (HERE / 'attempt05-imported-audit.log').read_text()
axiom_lines = [line for line in audit.splitlines() if 'axioms' in line]
assert len(axiom_lines) == 16
assert not any(s in audit for s in ['sorryAx', 'native_decide', 'error:'])
for line in axiom_lines:
    if 'depends on axioms:' in line:
        actual = line.split('depends on axioms:')[1].strip().strip('[]')
        assert set(actual.split(', ')) <= {'propext', 'Quot.sound'}

manifest = json.loads((ROOT / 'quotient-proof-evidence/dependency-source-object-manifest.json').read_text())
for module, item in manifest.items():
    source = PROJECT / item['source_path']
    obj = PROJECT / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
    assert digest(source) == item['source_sha256']
    assert digest(obj) == item['object_sha256']

delivery = {}
for suffix in ['CurrentMaskInstanceData', 'CurrentMaskInstance']:
    module = 'P196.FoldedDFAMonitor.' + suffix
    relative = module.replace('.', '/') + '.lean'
    source = PROJECT / relative
    obj = PROJECT / '.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|run_tac|unsafe|extern)\b', source.read_text())
    assert digest(source) == stages[('data' if suffix.endswith('Data') else 'main') + '_compile']['source_sha256']
    assert digest(obj) == stages[('data' if suffix.endswith('Data') else 'main') + '_compile']['object_sha256_after']
    manifest[module] = {
        'imports': re.findall(r'^import\s+(\S+)', source.read_text(), re.M),
        'object_bytes': obj.stat().st_size,
        'object_sha256': digest(obj),
        'source_bytes': source.stat().st_size,
        'source_path': relative,
        'source_sha256': digest(source),
    }
    encoded = base64.b64encode(gzip.compress(obj.read_bytes(), mtime=0))
    delivery_path = HERE / (suffix + '.olean.gz.b64')
    delivery_path.write_bytes(encoded + b'\n')
    delivery[module] = {
        'file': delivery_path.name,
        'file_sha256': digest(delivery_path),
        'compressed_delivery_bytes': delivery_path.stat().st_size,
        'object_sha256': digest(obj),
        'object_bytes': obj.stat().st_size,
        'source_sha256': digest(source),
    }

(HERE / 'dependency-source-object-manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
(HERE / 'OBJECT_DELIVERY.json').write_text(json.dumps(delivery, indent=2) + '\n')
receipt = {
    'status': 'Both Lean modules compiled, independently replayed as identical objects, and all sixteen endpoints inspected from a fresh import.',
    'lean_version': '4.19.0',
    'original_states': 337,
    'quotient_states': 156,
    'checked_transition_entries': 6403,
    'checked_center_slots': 3707,
    'accepted_dependency_modules_preserved_without_recompile': 31,
    'full_project_dependency_modules': len(manifest),
    'finite_computation': 'Kernel computation, separated into exhaustive state rows; no external evaluator or native_decide.',
    'alphabet': '19 transition symbols and 11 terminal slots. none and some 0 are distinct.',
    'out_of_alphabet': 'Nat symbols >= 19 explicitly go to state zero; the faithful projection theorem quantifies only over Fin 19.',
    'transition_bounds': 'Every literal target is proved strictly below its state count; no modulo conversion of exported transitions.',
    'exact_tables': read('generation-receipt.json'),
    'stages': stages,
    'axiom_audit': axiom_lines,
    'endpoints': [line.split("'")[1] for line in axiom_lines],
    'counterexample': {'input_pairs': [1, 1], 'input_center': 6, 'output_pairs': [2, 2], 'output_center': 12},
    'scope': 'The current mask of research candidate round000.initial.dfa, not all future masks. It has a closure counterexample and is not a passing P196 invariant. The accepted language equivalence holds for every encoded word, with no length bound.',
    'unproved_external_components': 'The native partition algorithm, file parser, and Python text generation are not axiomatized or claimed verified. Their complete resulting tables are literal Lean inputs, checked by the kernel.',
    'failed_attempts': {
        'attempt01': 'Monolithic computation exited 137; exact source, command, and empty original log preserved.',
        'attempt02': 'Linear bounds with monolithic projection computation exited 137; exact source, command, and empty original log preserved.',
        'attempt03-data': 'Wrong Bool.and_eq_true lemma use; original diagnostic preserved; fixed to Bool.and_eq_true_iff.',
        'attempt04-main': 'Decidable inference needed explicit unfold of RowCheck and DFA.accepts; all original diagnostics retained.',
    },
}
(HERE / 'PROOF_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'receipt': str(HERE / 'PROOF_RECEIPT.json'), 'dependency_modules': len(manifest), 'endpoints': len(axiom_lines), 'delivery': delivery}, indent=2))
