"""Copy exact authorized source/evidence bytes for a new source-only review.

This program never imports or executes a subject or accepted validator.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f')
OUT = ROOT / 'cache_trace_elaboration_repair1_independent_ops'
AUTHOR = ROOT / 'cache_trace_elaboration_repair1_ops'
PARENT = ROOT / 'cache_trace_completion_preparation/custody_completion_0002/candidate_packet'
REVIEWS = ROOT / 'cache_trace_complete_peer_review/publication_binding_0002'

def identify(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def main():
    target = OUT / 'inputs'
    index_path = target / 'input_index.json'
    if index_path.exists():
        raise SystemExit('Snapshot already exists; do not overwrite or repeat accepted comparisons')
    raw_dir = target / 'raw'
    raw_dir.mkdir(parents=True, exist_ok=True)
    choices = [('author/' + p.relative_to(AUTHOR).as_posix(), p)
               for p in sorted(AUTHOR.rglob('*')) if p.is_file()]
    for rel in ['source_manifest.json', 'review_request.json', 'plan.json',
                'requirements.json', 'compile_source/harness/execution_inputs.json',
                'accepted_imports.json', 'dependency_binding.json',
                'checkout_payload_index.json', 'compile_source/harness/import_inventory.json']:
        choices.append(('accepted_parent/' + rel, PARENT / rel))
    choices.extend(('accepted_reviews/' + p.relative_to(REVIEWS).as_posix(), p)
                   for p in sorted(REVIEWS.rglob('*')) if p.is_file())
    rows = []
    for alias, path in choices:
        raw = path.read_bytes()
        pin = identify(raw)
        copied = raw_dir / (pin['git_blob'] + '.raw')
        if not copied.exists():
            copied.write_bytes(raw)
        rows.append({'alias': alias, 'original_local_path': str(path),
                     'retained_path': copied.relative_to(OUT).as_posix(), **pin})
    result = {'schema': 'p196-cache-trace-repair1-independent-input-snapshot-v1',
              'reviewed_commit': '9856103a72eda92b0d71a9c72c93ad390d2cc312',
              'rows': rows, 'aliases': len(rows),
              'distinct_raws': len({r['git_blob'] for r in rows}),
              'subject_calls': 0, 'old_validator_replays': 0,
              'original_calls': 0, 'source_only': True}
    index_path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'input_index': str(index_path), 'pin': identify(index_path.read_bytes()),
                      'aliases': result['aliases'], 'distinct_raws': result['distinct_raws']}))

if __name__ == '__main__':
    main()
