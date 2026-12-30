"""Package the completed saved-data comparison without repeating its checks."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PREP = BASE / 'semantic_terminal79_preparation'
ORIGINAL = BASE / 'semantic_terminal79_execution'
CUSTODY = BASE / 'root_terminal79_result_custody'


def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def read(name):
    return json.loads((HERE / name).read_text())


def write(name, obj):
    raw = (json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode()
    (HERE / name).open('xb').write(raw)
    return pin(raw)


comparison = read('COMPARISON.json')
boundary = read('BOUNDARY.json')
parts = read('REMOTE_PART_READBACK.json')
assert comparison['check_count'] == 631699 and parts['part_count'] == 6
publication_history = write('PUBLICATION_PREPARATION_HISTORY.json', {
    'schema': 'P196.terminal79-review-publication-preparation-history.v1',
    'event': 'An orchestration receipt used an out-of-scope variable after the boundary blob had already been created and read back.',
    'preserved_error': 'ReferenceError: n is not defined',
    'created_boundary': pin((HERE / 'BOUNDARY.json').read_bytes()),
    'correction': 'The existing boundary was fetched without recreating it; the utility was then created and fully read back. No reviewed source or audit function changed.',
    'audit_invocations_before_correction': 0, 'query_invocations': 0, 'native_invocations': 0,
})
report = {
    'schema': 'P196.terminal79-independent-saved-data-review.v1',
    'status': 'CLOSED_COMPLETE_SAVED_DATA_CUSTODY_REVIEW',
    'reviewer': 'frontier_audit', 'original_query_author': 'semantic_review', 'original_execution_owner': 'root',
    'program': boundary['program'], 'query_boundary': boundary['query_boundary'], 'result': boundary['result'],
    'comparison': pin((HERE / 'COMPARISON.json').read_bytes()),
    'utility': pin((HERE / 'verify_saved_census.py').read_bytes()),
    'audit_boundary': pin((HERE / 'BOUNDARY.json').read_bytes()),
    'audit_execution': pin((HERE / 'AUDIT_EXECUTION.json').read_bytes()),
    'source_review_reused': boundary['source_peer']['pin'], 'control_review_reused': boundary['control_peer']['pin'],
    'checks': comparison['check_count'], 'counts': comparison['counts'],
    'coverage': {
        'whole_saved_layers': 15, 'initial_prefixes': 6859, 'complete_states': 17020,
        'both_bit_full_edge_obligations': 34038, 'individual_partialEdgeB_conjuncts': 238266,
        'backward_label_equations': 17020, 'chosen_carry_equations': 17020,
        'complete_positive_witnesses': 45, 'witness_points': 675,
        'original_files': 13, 'lossless_parts_independently_read_remotely': 6,
        'bounded_whole_original_reconstructions': 2,
    },
    'physical_definition_basis': boundary['physical_sources'],
    'findings': [
        'The initial layer is exactly the lexicographically ordered 19^3 four-prefix universe [5,x,y,z]. Its head5 is the unconditional phase65 HeadDomains value, not an inherited visited-state restriction.',
        'Every source row at65..78 has exactly the two saved obligations for inward0 and1. Independent direct folds of the retained Lean Spec definitions reproduce each raw list, crop, all seven partialEdgeB conjuncts and the next unconditional head guard.',
        'Every admissible target occurs at its exact saved next-layer index. Every saved target has a recorded admissible predecessor; first-seen ordering and per-layer uniqueness also match. No missing edge is treated as an assumption.',
        'Each recorded live label equals the disjunction of its two already-recorded successor labels. Terminal79 labels are true after the necessary head guard. These complete local equations justify the saved negative labels by backward induction without rerunning the original recursive or layered search.',
        'All45 positive roots have complete14-edge/15-row witnesses. Each witness reuses the previously verified saved edge and exact next-row index. No witness edge is reevaluated in a second transition pass.',
        'Exactly6814 initial prefixes have no guarded partial-prefix path through79;45 have a path. Every positive second coefficient is13,15 or17. The earlier chosen terminal [5,18,9,7] is negative in this complete universe.',
        'The original host outcome is COMPLETE_COMPUTATIONAL_RESULT_RETAINED with child exit0 and no kill, host or verification error. All13 original files match the host/index identities; the exact sole input, source, boundary, activated controls and review pins agree throughout.',
        'The result and1MB execution receipt remain lossless ordered base64/gzip transports. All six part texts were independently fetched and compared in full, then their authenticated local equivalents reconstructed under exact decompressed-size bounds. Every original byte matches. Separate raw Git object materialization is not claimed.',
    ],
    'negative_soundness_scope': {
        'source_phases': [65, 78], 'retained_phases': [65, 79], 'source_depths': [4, 3, 2, 1],
        'moving_sources': [68, 72, 76],
        'actual_supplier_scope': 'capsB width rows=true, b=0/80/160, width>=4; the already reviewed conditional consumer still requires its finite Lean certificate premises.',
        'not_claimed': ['full-cap existence from a positive prefix path', 'coherent omitted-suffix carries between independent partial edges', 'an outgoing79 edge', 'a scalar endpoint', '239-to0 closure', 'a P196 verdict', 'new Lean kernel acceptance'],
    },
    'host_qualification': {
        'outcome': comparison['host_outcome'], 'wall_seconds': comparison['host_wall_seconds'],
        'rss': comparison['sampled_rss'],
        'observation_limit': 'The recorded RSS is sampled; transient unsampled peaks are not claimed observed.',
    },
    'original_index': boundary['original_index'], 'transport': boundary['transport'],
    'independent_remote_parts': pin((HERE / 'REMOTE_PART_READBACK.json').read_bytes()),
    'raw_remote_qualification': comparison['raw_remote_qualification'],
    'reviewer_actions': comparison['reviewer_actions'],
    'source_changes': 0, 'prior_original_changes': 0,
    'preparation_history': publication_history,
    'subsequent_scope': 'Other old positive choices may require new alternatives under this stronger endpoint. Their failure is not inferred solely from a rejected chosen witness.',
}
report_pin = write('REVIEW.json', report)

registry = []
def add(alias, path):
    registry.append({'path': alias, 'local_path': str(path), 'pin': pin(path.read_bytes())})

for name in ['verify_saved_census.py', 'build_packet.py', 'BOUNDARY.json', 'COMPARISON.json',
             'AUDIT_STARTED.json', 'AUDIT_EXECUTION.json', 'AUDIT_STDOUT.txt', 'AUDIT_STDERR.txt',
             'REMOTE_PART_READBACK.json', 'PUBLICATION_PREPARATION_HISTORY.json', 'REVIEW.json']:
    add(name, HERE / name)
for name in ['phase65_to79.js', 'BOUNDARY.json', 'SPEC_PORT_ROWS.json', 'COMPLETE_API.json', 'REFERENCE_PINS.json']:
    add('input/' + name, PREP / name)
for name in ['Spec.lean.txt', 'ExceptionalPrefix.lean.txt', 'HeadDomains.lean.txt']:
    add('input/reference/' + name, PREP / 'reference' / name)
for name in ['SOURCE_REVIEW.json', 'CONTROL_REVIEW.json']:
    add('prior/' + name, BASE / 'root_terminal79_review' / name)
add('prior/ACTIVATION_RECEIPT.json', BASE / 'root_terminal79_activation/ACTIVATION_RECEIPT.json')
for name in ['ORIGINAL_INDEX.json', 'TRANSPORT.json', 'SUMMARY.json']:
    add('custody/' + name, CUSTODY / name)
for item in json.loads((CUSTODY / 'TRANSPORT.json').read_text())['transports']:
    for part in item['parts']:
        add('custody/parts/' + part['path'], CUSTODY / part['path'])
for path in sorted(ORIGINAL.iterdir()):
    if path.name not in ['RESULT_DATA.json', 'EXECUTION_RECEIPT.json']:
        add('original/' + path.name, path)
assert len(registry) == len({r['path'] for r in registry})
manifest = {
    'schema': 'P196.terminal79-independent-data-review-manifest.v1',
    'status': 'CLOSED_COMPLETE_REVIEW_PUBLICATION_PENDING', 'review': report_pin,
    'comparison': pin((HERE / 'COMPARISON.json').read_bytes()),
    'complete_file_count_before_manifest': len(registry),
    'original_large_files': [x for x in json.loads((CUSTODY / 'ORIGINAL_INDEX.json').read_text())['files']
                             if x['path'] in ['RESULT_DATA.json', 'EXECUTION_RECEIPT.json']],
    'all_originals_unchanged': True, 'query_replays': 0, 'native_invocations': 0,
    'mathematical_qualification': report['negative_soundness_scope'],
}
write('MANIFEST.json', manifest)
add('MANIFEST.json', HERE / 'MANIFEST.json')
index = {'schema': 'P196.terminal79-independent-data-review-index.v1', 'files': registry,
         'count': len(registry), 'large_originals_resolve_through_transport': True}
index_pin = write('INDEX.json', index)
handoff = {'schema': 'P196.terminal79-independent-data-review-handoff.v1',
           'status': 'CLOSED_COMPLETE_SAVED_DATA_REVIEW', 'review': report_pin,
           'comparison': pin((HERE / 'COMPARISON.json').read_bytes()),
           'manifest': pin((HERE / 'MANIFEST.json').read_bytes()), 'index': index_pin,
           'files': len(registry), 'checks': comparison['check_count'], 'counts': comparison['counts'],
           'original_result': boundary['result'], 'original_index': boundary['original_index'],
           'transport': boundary['transport'], 'query_invocations': 0, 'native_invocations': 0,
           'scope': 'Complete6859 initial prefixes, full partialEdgeB and unconditional HeadDomains65..79; free terminal79.',
           'raw_remote_qualification': comparison['raw_remote_qualification']}
handoff_pin = write('HANDOFF.json', handoff)
plan = registry + [{'path': 'INDEX.json', 'local_path': str(HERE / 'INDEX.json'), 'pin': index_pin},
                   {'path': 'HANDOFF.json', 'local_path': str(HERE / 'HANDOFF.json'), 'pin': handoff_pin}]
write('PUBLICATION_PLAN.json', {'files': plan})
print(json.dumps({'review': report_pin, 'comparison': pin((HERE / 'COMPARISON.json').read_bytes()),
                  'index': index_pin, 'handoff': handoff_pin, 'files': len(registry)}))
