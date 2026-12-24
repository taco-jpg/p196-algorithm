"""Observe a coherent W23 native checkpoint without touching its process/session."""
from pathlib import Path
import ast
import gzip
import hashlib
import json

HERE = Path(__file__).resolve().parent
SOURCE = Path('/tmp/4363-t240-producer/research/checkpoints/4363-w20-t240')
PYSAT_SOURCE = Path('/workspace/scratch/3543b220ba5b/runtime_python/pysat/solvers.py')
sha = lambda b: hashlib.sha256(b).hexdigest()

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def main():
    runner = (SOURCE / 'run-native.py').read_bytes()
    assert sha(runner) == 'f0726f7a99296a443abf7c8fc2e1181d06607e875dd4fd695922e9d75ae03276'
    wrapper = PYSAT_SOURCE.read_bytes()
    assert sha(wrapper) == '481a37874f15bb36353c856bc593cc5dd04047e8c4a5c16aca57446227e23f06'
    tree = ast.parse(wrapper)
    cls = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == 'Glucose4')
    method = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == 'get_proof')
    method_text = ast.get_source_segment(wrapper.decode(), method)
    assert 'pysolvers.flushpr(self.prfp)' in method_text
    assert 'self.prfile.seek(0)' in method_text and 'self.prfile.readlines()' in method_text

    manifest_raw = (SOURCE / 'CDCL_INPUT_MANIFEST.json').read_bytes()
    manifest = json.loads(manifest_raw)
    for name, expected in manifest['files'].items():
        assert file_sha(SOURCE / name) == expected, name
    fixture = SOURCE.parents[2] / manifest['fixture']['path']
    assert file_sha(fixture) == manifest['fixture']['sha256']

    snapshots = []
    coherent = None
    for attempt in range(3):
        before_raw = (SOURCE / 'native-search.json').read_bytes()
        before = json.loads(before_raw)
        with (SOURCE / 'native-proof.drup.gz').open('rb') as physical_file:
            gz_hash = hashlib.sha256()
            gz_bytes = 0
            for block in iter(lambda: physical_file.read(1048576), b''):
                gz_hash.update(block)
                gz_bytes += len(block)
            physical_file.seek(0)
            raw_hash = hashlib.sha256()
            prefix_hash = hashlib.sha256()
            raw_bytes = line_count = 0
            prefix_limit = before.get('proof_raw_bytes', 0)
            tail = b''
            with gzip.GzipFile(fileobj=physical_file, mode='rb') as stream:
                for block in iter(lambda: stream.read(1048576), b''):
                    raw_hash.update(block)
                    if raw_bytes < prefix_limit:
                        prefix_hash.update(block[:prefix_limit - raw_bytes])
                    raw_bytes += len(block)
                    line_count += block.count(b'\n')
                    tail = block[-64:]
        after_raw = (SOURCE / 'native-search.json').read_bytes()
        after = json.loads(after_raw)
        gz_digest = gz_hash.hexdigest()
        candidates = [(before, before_raw), (after, after_raw)]
        selected = next(((s, b) for s, b in candidates if s.get('proof_gzip_sha256') == gz_digest), None)
        observation = {'attempt': attempt + 1, 'before_batch': before.get('batches'),
            'after_batch': after.get('batches'), 'gzip_sha256': gz_digest, 'gzip_bytes': gz_bytes,
            'raw_sha256': raw_hash.hexdigest(), 'raw_bytes': raw_bytes, 'proof_lines': line_count,
            'before_receipt_raw_prefix_preserved': raw_bytes >= prefix_limit and prefix_hash.hexdigest() == before.get('proof_sha256')}
        snapshots.append(observation)
        if selected is not None:
            state, state_raw = selected
            assert raw_hash.hexdigest() == state['proof_sha256']
            assert raw_bytes == state['proof_raw_bytes'] and line_count == state['proof_lines']
            assert not raw_bytes or tail.endswith(b'\n')
            coherent = (state, state_raw, observation)
            break
    assert coherent is not None, 'No coherent snapshot captured; owner files were not modified.'
    state, state_raw, observation = coherent
    assert state['source_sha256'] == sha(runner)
    assert state['cnf_sha256'] == manifest['files']['remaining.cnf']
    assert state['model_sha256'] == manifest['files']['cdcl-model.json']
    assert state['native_state_serialized'] is False
    assert state['frontier']['frontier_nodes'] == 52425
    assert state['frontier']['frontier_sha256'] == manifest['files']['paired-frontier.json']
    checkpoints = state['checkpoints']
    assert len(checkpoints) == state['batches']
    assert [c['batch'] for c in checkpoints] == list(range(1, state['batches'] + 1))
    assert checkpoints[-1]['stats'] == state['stats']
    assert checkpoints[-1]['seconds'] == state['seconds']
    assert checkpoints[-1]['proof_lines'] == state['proof_lines']
    for a, b in zip(checkpoints, checkpoints[1:]):
        assert a['seconds'] <= b['seconds'] and a['proof_lines'] <= b['proof_lines']
        assert all(a['stats'][k] <= b['stats'][k] for k in ['restarts', 'conflicts', 'decisions', 'propagations'])
    observed_name = f"OBSERVED_NATIVE_SEARCH_BATCH_{state['batches']}.json"
    (HERE / observed_name).write_bytes(state_raw)
    (HERE / 'OBSERVED_INPUT_MANIFEST.json').write_bytes(manifest_raw)
    (HERE / 'OBSERVED_RUN_NATIVE.py').write_bytes(runner)
    (HERE / 'PYSAT_GET_PROOF_SOURCE.txt').write_text(method_text + '\n')
    result = {'status': 'PASS_COHERENT_READ_ONLY_RECOVERY_SNAPSHOT',
        'runner_sha256': sha(runner), 'pysat_wrapper_sha256': sha(wrapper),
        'pysat_version': '1.9.dev27', 'input_manifest_sha256': sha(manifest_raw),
        'input_files_hash_checked': len(manifest['files']), 'fixture_hash_checked': True,
        'observed_state_file': observed_name, 'observed_state_sha256': sha(state_raw),
        'observed_status': state['status'], 'completed_solve_batches': state['batches'],
        'cumulative_native_stats': state['stats'], 'observed_seconds': state['seconds'],
        'matching_proof': observation, 'read_attempts': snapshots,
        'proof_scope': 'Complete currently emitted DRUP prefix: native flush, seek0, read-all. No suffix truncation.',
        'counter_scope': 'batches counts completed solve_limited calls whose checkpoint reached this receipt. A later/in-flight call is not represented.',
        'native_state_serialized': False,
        'native_state_recoverable_from_these_artifacts': False,
        'persisted': ['Exact CNF', 'Original semantic model and bit mapping', 'Inherited CSP frontier and completed-prefix blockers', 'Complete emitted untrusted DRUP prefix', 'Cumulative completed-call statistics', 'Source/input hashes'],
        'not_serialized': ['Native learned database representation', 'Clause/watch internals', 'Variable activities', 'Branch heap and saved phases', 'Current assignment/trail', 'Restart and reduction internals'],
        'file_publication_order': 'Proof gzip is atomically replaced before receipt; these two files are not one atomic transaction.',
        'interruption_scope': 'SIGINT/SIGTERM requests interrupt and checkpoints after the solve returns. Hard kill or save failure can leave an older receipt or unmatched newer proof.',
        'existing_receipt_guard': True,
        'native_resume_importer_present': False,
        'remote_proof_bundle_verified_by_this_audit': False,
        'own_solver_invocations': 0, 'own_session_polls': 0, 'own_signals': 0, 'producer_writes': 0,
        'proof_checker_or_lean_invocations': 0,
        'script_sha256': sha(Path(__file__).read_bytes())}
    (HERE / 'RECOVERY_SNAPSHOT_REVIEW.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ['status', 'observed_status', 'completed_solve_batches',
        'cumulative_native_stats', 'matching_proof', 'script_sha256']}))

if __name__ == '__main__':
    main()
