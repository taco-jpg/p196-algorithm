#!/usr/bin/env python3
"""Project frozen saved mappings into bounded Lean literal-binding modules.
No SAT, RUP, trajectory or pattern search is performed.
"""
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
HERE = Path(__file__).resolve().parent
INPUT = ROOT / 'post_v13_defect_delta/rup_shape_reuse_v2/signed_sorted_instances.json.gz'
OUTPUT = ROOT / 'post_v13_defect_delta/local_lean/P196/FoldedDFAMonitor/Native22Refutation/Pattern24507Instances'
COMPRESSED_SHA = '54a95f6ca21408c85393c02e25f8baebe672449670390f56bfafca4eaa0e7593'
RAW_SHA = 'bb87b692855ae839117302f5d1ff704fdde1daeff2838228a47b96b56da34a6c'
SHAPE = '71f2e1a100159b08acc2b7229de499acfc743fc4aee03f70d8bfd1402d39bcf3'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.Pattern24507Instances'
NAMESPACE = 'Agent104.DFASafety.Native22Refutation.Pattern24507Instances'
DEPENDENCIES = {
    'Pattern24507': '8ac1d63a79f4b68e04374c855cec069207c44a4037c73be04754c4cd7923fb7a',
    'FiniteClauseBinding': '89082ced2e0827663d77bee8fa3a713098f067a84d02a51a578d1d2af5dced27',
    'SavedLocalBindings': '2b9a310403bfc5c6a0bdb7cdd319ffad7a643c7eac7e69a3b6f3f9cfb0434e4c',
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def literal(xs):
    return '[' + ', '.join(str(x).lower() if isinstance(x, bool) else str(x) for x in xs) + ']'

def row_source(row):
    vector = row['signed_dense_to_saved']
    index = row['saved_id'] - 19463
    variables = [abs(v) - 1 for v in vector]
    flips = [v < 0 for v in vector]
    return '  ⟨⟨' + str(index) + ', by decide⟩, ' + literal(variables) + ', ' + literal(flips) + '⟩'

def save_source(name, text, endpoints, ids):
    path = OUTPUT / (name + '.lean')
    require(not path.exists(), 'Refusing to overwrite source: ' + str(path))
    path.write_text(text)
    raw = path.read_bytes()
    return {'module': MODULE + '.' + name, 'path': str(path.relative_to(ROOT)),
            'sha256': sha(raw), 'bytes': len(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'endpoints': [NAMESPACE + ('.' + name if name != 'Core' else '') + '.' + e for e in endpoints],
            'saved_ids': ids, 'learned_indices': [i - 19463 for i in ids]}

def batch_source(name, batch):
    return '\n'.join([
        'import ' + MODULE + '.Core', '',
        '/-! Exact recorded signed mappings for saved IDs ' + ', '.join(str(r['saved_id']) for r in batch) + '.',
        'Only literal-permutation bindings are checked; no SAT or RUP is run. -/',
        'namespace ' + NAMESPACE + '.' + name,
        'open Std.Sat', 'open SavedLocalBindings',
        'set_option Elab.async false', 'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 0', '',
        'def instances : List SavedInstance := [',
        ',\n'.join(row_source(r) for r in batch) + ']', '',
        'theorem bindings_checked : checkInstances instances = true := by',
        '  decide +kernel', '',
        'theorem local_claims :',
        '    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=',
        '  checked_indices_unsat instances bindings_checked', '',
        '#print axioms bindings_checked', '#print axioms local_claims',
        'end ' + NAMESPACE + '.' + name, '',
    ])

def main():
    require(__debug__, 'Python optimization is forbidden')
    require(not (HERE / 'manifest.json').exists(), 'Generation already recorded')
    packed = INPUT.read_bytes()
    require(sha(packed) == COMPRESSED_SHA, 'Frozen mapping bytes changed')
    raw = gzip.decompress(packed)
    require(sha(raw) == RAW_SHA, 'Frozen raw mapping bytes changed')
    entries = json.loads(raw)
    require(len(entries) == 11649, 'Saved action scope differs')
    selected = [r for r in entries if r['shape_sha256'] == SHAPE]
    rows = [r for r in selected if r['saved_id'] != 24507]
    require(len(selected) == 1809 and len(rows) == 1808, 'Owned shape count differs')
    ids = [r['saved_id'] for r in rows]
    require(ids == sorted(set(ids)), 'Saved IDs are duplicated or reordered')
    for row in rows:
        require(type(row['saved_id']) is int and 19463 <= row['saved_id'] <= 31111,
                'Saved action index out of range')
        vector = row['signed_dense_to_saved']
        require(len(vector) == 9 and all(type(v) is int and 0 < abs(v) <= 12063 for v in vector),
                'Saved signed vector differs from the finite domain')
    for module, pin in DEPENDENCIES.items():
        require(sha((OUTPUT.parent / (module + '.lean')).read_bytes()) == pin,
                'Owner dependency source changed: ' + module)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    sources = [save_source('Core', (HERE / 'Core.lean.txt').read_text(),
                           ['checked_instance_unsat', 'checked_instances_unsat', 'checked_indices_unsat'], [])]
    for offset in range(0, len(rows), 8):
        batch = rows[offset:offset + 8]
        name = 'Part' + str(offset // 8).zfill(3)
        sources.append(save_source(name, batch_source(name, batch),
                                   ['bindings_checked', 'local_claims'],
                                   [r['saved_id'] for r in batch]))
    manifest = {
        'schema': 'p196-pattern24507-exact-instance-batches-v1',
        'status': 'UNCOMPILED_SOURCE_READY_WAITING_OWNER_DEPENDENCIES_AND_QUEUE_HANDOFF',
        'input_path': str(INPUT.relative_to(ROOT)), 'input_compressed_sha256': COMPRESSED_SHA,
        'input_raw_sha256': RAW_SHA, 'shape_sha256': SHAPE,
        'generator_sha256': sha(Path(__file__).read_bytes()),
        'core_template_sha256': sha((HERE / 'Core.lean.txt').read_bytes()),
        'dependency_source_pins': DEPENDENCIES, 'dependency_acceptance_not_inferred': True,
        'excluded_representative_saved_id': 24507, 'owned_instances': 1808,
        'batch_size': 8, 'finite_batch_modules': 226, 'new_generic_plumbing_modules': 1,
        'endpoint_count': sum(len(s['endpoints']) for s in sources),
        'new_pattern_census': False, 'new_solver_calls': 0, 'new_RUP_checks': 0,
        'new_Lean_invocations': 0, 'new_official_kernel_replays': 0,
        'full_refutation_claim': False, 'modules': sources,
    }
    (HERE / 'selected_saved_mappings.json').write_text(json.dumps(rows, indent=2) + '\n')
    manifest['selected_mapping_sha256'] = sha((HERE / 'selected_saved_mappings.json').read_bytes())
    (HERE / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({'status': manifest['status'], 'modules': len(sources),
                      'instances': 1808, 'endpoints': manifest['endpoint_count'],
                      'manifest_sha256': sha((HERE / 'manifest.json').read_bytes())}))

if __name__ == '__main__':
    main()
