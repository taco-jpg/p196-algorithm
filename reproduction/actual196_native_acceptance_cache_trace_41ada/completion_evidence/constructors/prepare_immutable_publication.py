#!/usr/bin/env python3
"""Data-only manifest assembly; no packet source is imported or executed."""
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/scratch/41adaf5a294f')
BASE = ROOT / 'cache_trace_completion_preparation'
FINAL = BASE / 'custody_completion_0002'
OUT = BASE / 'immutable_publication_0001'
PREFIX = 'reproduction/actual196_native_acceptance_cache_trace_41ada'
PACKAGE = PREFIX + '/hosted_first_compile'
EVIDENCE = PREFIX + '/completion_evidence'

def pin(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob': hashlib.sha1(('blob ' + str(len(body)) + '\0').encode() + body).hexdigest()}

def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

def get(path):
    return json.loads(path.read_bytes())

def new_file(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as f:
        f.write(raw)

if OUT.exists():
    raise ValueError('Publication assembly already exists; preserve it and do not replay')
rows = {}
def add(path, source, expected=None):
    raw = source.read_bytes()
    q = pin(raw)
    if expected is not None and any(q[k] != expected[k] for k in ('bytes','sha256','git_blob')):
        raise ValueError('Exact local publication body differs: ' + path)
    if path in rows:
        raise ValueError('Duplicate logical path: ' + path)
    rows[path] = {'path': path, **q, 'local_path': str(source), 'body_kind': 'exact_local_raw'}

packet = FINAL / 'candidate_packet'
for source in sorted(packet.rglob('*')):
    if source.is_file():
        add(PACKAGE + '/' + str(source.relative_to(packet)), source)
manifest = get(packet / 'source_manifest.json')
for expected in manifest['files']:
    path = PACKAGE + '/' + expected['path']
    if path not in rows:
        if expected['path'] not in manifest['locally_absent_exact_published_paths']:
            raise ValueError('Unexpected missing physical path')
        rows[path] = {'path': path, **{k: expected[k] for k in ('bytes','sha256','git_blob')},
            'local_path': None, 'body_kind': 'exact_existing_checkout_tree_alias',
            'actual_tree': 'f5772bea2868f18b9eab1651378bf537ceadbfc1'}

changed = [x['path'] for x in get(FINAL / 'completion_delta.json')['changed_existing_files']]
for label, origin in [('incomplete_packet', ROOT / 'cache_trace_offline_ops/packet'),
                      ('five_raw_candidate', BASE / 'five_raw_completion_0001/candidate_packet')]:
    for name in changed:
        add(EVIDENCE + '/predecessors/' + label + '/' + name, origin / name)

fixed = {
    'five_raw_completion_delta.json': BASE / 'five_raw_completion_0001/completion_delta.json',
    'custody_completion_delta.json': FINAL / 'completion_delta.json',
    'custody_construction_receipt.json': FINAL / 'construction_receipt.json',
    'constructors/completion_specification.json': BASE / 'drafts/completion_specification.json',
    'constructors/completion_transformer.py': BASE / 'drafts/completion_transformer.py',
    'constructors/finalize_custody_metadata.py': BASE / 'finalize_custody_metadata.py',
    'constructors/prepare_immutable_publication.py': Path(__file__),
    'exact_five_raw_local_custody.json': BASE / 'recovered_source_local_custody.json',
    'retained_author/local_delivery_manifest.json': ROOT / 'cache_trace_offline_ops/local_delivery_manifest.json',
    'retained_author/final_local_review.json': ROOT / 'cache_trace_offline_ops/validation/final_local_review.json',
    'retained_author/local_readback.json': ROOT / 'cache_trace_offline_ops/validation/local_readback.json',
    'retained_peer/independent_review.json': ROOT / 'cache_trace_offline_independent/independent_review.json',
    'retained_peer/support_manifest.json': ROOT / 'cache_trace_offline_independent/support_manifest.json',
    'retained_peer/local_readback.json': ROOT / 'cache_trace_offline_independent/local_readback.json',
    'retained_peer/local_delivery_pins.json': ROOT / 'cache_trace_offline_independent/local_delivery_pins.json',
    'retained_peer/source_control_flow_review.json': ROOT / 'cache_trace_offline_independent/source_control_flow_review.json',
    'retained_peer/independent_derivative_summary.json': ROOT / 'cache_trace_offline_independent/independent_derivative_summary.json',
    'retained_peer/independent_scope_projection.json': ROOT / 'cache_trace_offline_independent/independent_scope_projection.json',
    'retained_peer/independent_diagnostic_projection.json': ROOT / 'cache_trace_offline_independent/independent_diagnostic_projection.json',
    'retained_Root/root_offline_source_consumer_comparison_152.json': ROOT / 'root_offline_resume_c149/root_offline_source_consumer_comparison_152.json',
    'retained_Root/refreshed_executor_recovery_receipt.json': ROOT / 'refreshed_executor_recovery_receipt.json',
}
for f in sorted((BASE / 'custody_provider').glob('*.json')):
    fixed['provider/' + f.name] = f
for name in ['checkout_tree_reservation_0001.json', 'checkout_tree_provider_receipt_0001.json',
             'checkout_blob_reservation_0001.json', 'checkout_blob_provider_receipt_0001.json',
             'checkout_tree_reservation_0002.json', 'checkout_tree_provider_receipt_0002.json',
             'constructor_invocation_0001.reserved.json', 'constructor_invocation_0001.receipt.json',
             'custody_constructor_invocation_0001.reserved.json', 'custody_constructor_invocation_0001.receipt.json']:
    fixed['preparation_history/' + name] = BASE / name
for name, source in fixed.items():
    add(EVIDENCE + '/' + name, source)

archive = {
    'schema': 'p196-cache-trace-retained-complete-history-binding-v1',
    'status': 'EXACT_PRIOR_ARCHIVE_RESTORED_NO_REVIEW_REPLAY',
    'library_file_id': 'libfile_36cdf92f50f88191a18edbe835876d8f', 'version': 1,
    'bytes': 21283201, 'sha256': 'c75f5446860850dc744fefe481b5b26be34bcf47d5124b03cb44dd1a15cd4a8d',
    'restored_entries': 824,
    'contains': ['Original 287-file author packet and histories', 'Original 301-file independent packet',
                 'Original publication preparation and Root raw/consumer records'],
    'all_history_bytes_preserved': True,
    'retained_author_comparisons': 1818, 'retained_author_narrow_corrections': 12,
    'retained_peer_comparisons': 3862, 'retained_Root_comparisons': 52,
    'retained_publication_identity_comparisons': 985,
    'old_comparison_replays': 0,
    'large_prior_input_bundles_reuploaded': False,
    'prior_review_scope': 'Historical incomplete-stage source packet only; not acceptance of this completion delta',
    'source_only': True, 'execution_authorized': False}
new_file(OUT / 'archive_history_binding.json', encode(archive))
add(EVIDENCE + '/archive_history_binding.json', OUT / 'archive_history_binding.json')

request = get(packet / 'review_request.json')
decoder_request = get(packet / 'owned_decoder/review_request.json')
peer_request = {
    'schema': 'p196-cache-trace-complete-source-independent-peer-request-v1',
    'status': 'REQUEST_NEW_COMPLETE_OPERATIONS_AND_DECODER_SOURCE_REVIEW',
    'reviewed_commit': None,
    'reviewed_commit_rule': 'Bind the exact immutable source commit returned by the publication receipt; do not infer a compile/run tuple',
    'source_prefix': PACKAGE, 'evidence_prefix': EVIDENCE,
    'source_manifest': pin((packet / 'source_manifest.json').read_bytes()),
    'operations_request': {'path': PACKAGE + '/review_request.json', **pin((packet / 'review_request.json').read_bytes())},
    'decoder_request': {'path': PACKAGE + '/owned_decoder/review_request.json', **pin((packet / 'owned_decoder/review_request.json').read_bytes())},
    'required_operations_review_fields': request['required_review_fields'],
    'required_decoder_review_fields': decoder_request['required_review_fields'],
    'new_scope': request['completion_review_scope'],
    'required_checks': ['Read back all final source-tree placements and 37 inherited preparation paths',
        'Compare five exact recovered inputs against their original pinned identities',
        'Review both completion-stage metadata dependency changes and only the two appended PLAN_SHA edits',
        'Preserve historical 3862-comparison source review without rerunning author or accepted validators',
        'Issue both complete operations and owned-decoder source findings with exact final pins',
        'Keep all compile/run/object identities null and activation reserved to Root'],
    'forbidden_calls': ['subject', 'Lean', 'proof', 'runtime', 'original intake', 'decoder evaluation',
                        'fixtures', 'old validators', 'ref mutation', 'main mutation', 'workflow activation'],
    'source_only': True, 'execution_authorized': False, 'actual_compile_receipt': None,
    'actual_object': None, 'activation_owner': 'Root', 'P196': 'UNRESOLVED'}
new_file(OUT / 'peer_request.json', encode(peer_request))
add(EVIDENCE + '/peer_request.json', OUT / 'peer_request.json')

known = {}
prior = get(ROOT / 'cache_publication_preparation/publication_plan.json')
for row in prior['unique_blobs']:
    if row['decision'] == 'REUSE_RETAINED_PUBLISHED_GIT_BLOB':
        known[row['computed_git_blob']] = {'basis': 'Retained exact prior published-object provenance',
                                         'evidence': row['prior_publication_evidence']}
checkout = get(BASE / 'custody_provider/cacheCustody_checkout_tool.json')
for row in json.loads(checkout['structuredContent']['content'])['tree']:
    known[row['sha']] = {'basis': 'Fresh exact checkout Git-tree readback', 'tree': 'f5772bea2868f18b9eab1651378bf537ceadbfc1', 'path': row['path']}
for blob in ['2e10ee99e46ae938e9a051bf6b6fb30c41c233a8','fcbd76245a5b44b95924bde1b561e356f8fc1358',
             '5c1e202ad8b8c8a94a951aaead162ef63e87ddac','909698553b4a4b7508409d4a067505cf61f2e467',
             'e7a22e73468daac294bf095f53ad6bc4b02469e6','aa230ceb60cbaecafb6dbb3592df807a2a99158c',
             '3ab7019503bd279a02ebf1bbe63a53544a28cb91']:
    known[blob] = {'basis': 'Exact recovered C154/C155 immutable blob receipt'}

unique = {}
for row in rows.values():
    blob = row['git_blob']
    if blob not in unique:
        unique[blob] = {k: row[k] for k in ('bytes','sha256','git_blob')}
        unique[blob].update(paths=[], local_path=row['local_path'],
            decision='REUSE_EXACT_EXISTING_GIT_OBJECT' if blob in known else 'CREATE_EXACT_NEW_BLOB_ONCE',
            prior_publication=known.get(blob))
    unique[blob]['paths'].append(row['path'])
    if unique[blob]['local_path'] is None and row['local_path'] is not None:
        unique[blob]['local_path'] = row['local_path']
    if unique[blob]['decision'] == 'CREATE_EXACT_NEW_BLOB_ONCE' and unique[blob]['local_path'] is None:
        raise ValueError('No exact new body for publication')
counts = {'logical_paths': len(rows), 'unique_blobs': len(unique),
    'logical_bytes': sum(r['bytes'] for r in rows.values()),
    'unique_bytes': sum(r['bytes'] for r in unique.values()),
    'existing_unique_blobs': sum(r['decision'] == 'REUSE_EXACT_EXISTING_GIT_OBJECT' for r in unique.values()),
    'new_unique_blobs': sum(r['decision'] == 'CREATE_EXACT_NEW_BLOB_ONCE' for r in unique.values()),
    'new_unique_bytes': sum(r['bytes'] for r in unique.values() if r['decision'] == 'CREATE_EXACT_NEW_BLOB_ONCE'),
    'checkout_payload_aliases': 60, 'inherited_source_preparation_files': 37}
publication = {'schema': 'p196-cache-trace-complete-source-immutable-publication-plan-v1',
    'repository': 'taco-jpg/p196-algorithm',
    'parent_commit': 'c41fec57ad8ea294ec08b3709a3116046cbef1a3',
    'base_tree': '3483922aefd8cef76a6a832c1952711d6cfb06e6',
    'source_prefix': PACKAGE, 'evidence_prefix': EVIDENCE,
    'counts': counts, 'paths': sorted(rows.values(), key=lambda x: x['path']),
    'unique_blobs': sorted(unique.values(), key=lambda x: x['git_blob']),
    'checkout_tree': 'f5772bea2868f18b9eab1651378bf537ceadbfc1',
    'source_preparation_tree': '1b8bd5c2355f64333a7858df084bfb30ed82ca76',
    'new_tree': None, 'new_commit': None, 'source_preparation_complete': True,
    'source_only': True, 'execution_authorized': False, 'actual_compile_receipt': None,
    'actual_object': None, 'ref_mutations': 0, 'P196': 'UNRESOLVED'}
new_file(OUT / 'publication_plan.json', encode(publication))
print(json.dumps({'output': str(OUT), 'counts': counts, 'publication_plan': pin(encode(publication)),
    'new_large_blobs': [{'git_blob': r['git_blob'], 'bytes': r['bytes'], 'path': r['paths'][0]}
        for r in unique.values() if r['decision'] == 'CREATE_EXACT_NEW_BLOB_ONCE' and r['bytes'] > 100000]}))
