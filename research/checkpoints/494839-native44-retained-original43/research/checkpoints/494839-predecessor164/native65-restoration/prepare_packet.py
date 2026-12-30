#!/usr/bin/env python3
"""Package already computed metadata; never invoke subjects or payload readers."""
import difflib
import hashlib
import json
from pathlib import Path

R = Path(__file__).resolve().parent

def pin(data):
    if isinstance(data, str):
        data = data.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'

def write(path, value):
    text = value if isinstance(value, str) else dump(value)
    (R / path).write_text(text)
    return pin(text)

def inverse(before_name, after_name):
    before = (R / before_name).read_text()
    after = (R / after_name).read_text()
    changes = []
    for tag, i, j, k, l in difflib.SequenceMatcher(a=before, b=after, autojunk=False).get_opcodes():
        if tag != 'equal':
            changes.append({'before_start': i, 'before_end': j, 'after_start': k, 'after_end': l, 'before': before[i:j], 'after': after[k:l]})
    restored = after
    for c in reversed(changes):
        assert restored[c['after_start']:c['after_end']] == c['after']
        restored = restored[:c['after_start']] + c['before'] + restored[c['after_end']:]
    assert restored == before
    return {'before_path': before_name, 'before': pin(before), 'after_path': after_name, 'after': pin(after), 'regions': changes, 'whole_inverse_exact': True}

refs = json.loads((R / 'inputs/REFERENCES.json').read_text())
out = json.loads((R / 'OUTPUT_PINS.json').read_text())
restoration = json.loads((R / 'RESTORATION.json').read_text())
history = {
    'schema': 'p196-terminal65-metadata-utility-history-v1',
    'scope': 'Metadata utility only. No Lean source or controller was changed or invoked.',
    'attempts': [
        {'number': 1, 'status': 'STOPPED_ON_PRINTER_NAME_REPRESENTATION', 'source': pin((R / 'history/author_metadata_before_namespace_resolution.py').read_bytes()), 'diagnostic': pin((R / 'history/metadata_first_attempt.stderr.txt').read_bytes()), 'subject_actions': 0},
        {'number': 2, 'status': 'STOPPED_ON_STATIC_AST_DICT_COMPREHENSION', 'source': pin((R / 'history/author_metadata_before_static_status_handling.py').read_bytes()), 'diagnostic': pin((R / 'history/metadata_second_attempt.stderr.txt').read_bytes()), 'subject_actions': 0},
        {'number': 3, 'status': 'PASS_1528_METADATA_CHECKS', 'source': out['utility'], 'comparison': out['comparison'], 'subject_actions': 0},
    ],
    'exact_inverses': [inverse('history/author_metadata_before_namespace_resolution.py', 'history/author_metadata_before_static_status_handling.py'), inverse('history/author_metadata_before_static_status_handling.py', 'author_metadata.py')],
}
history_pin = write('AUTHOR_UTILITY_HISTORY.json', history)
argument = '''# Native65 exact restoration projection

The frozen scope is 65 current source subjects, 55 unchanged retained originals, 120 project import nodes and 323 planned fully qualified axiom commands. The source order is ActualPrefixLateForward, the exact 63-source finite build order, then Terminal53PersistentThreeColumnLateActual. LateCut is the actual theorem namespace; LateActual is the physical source module.

All 50 foundation rows and five other original rows are copied whole from the retained Native103 restoration and are independently equal to the historical94bde basis. Their complete transport identities, costs where recorded, and qualifications are unchanged. No original payload is opened, decoded, installed or rebuilt by this metadata work. The complete prior_official authentication history and original limits remain equal to the predecessor. No historical official success object is selected.

LateForward preserves the original Native103 run51946748830 UNKNOWN and NOT_ESTABLISHED_FROM_CUSTODY invocation status. Its present verification is pending and separate. The other64 subjects remain NOT_INVOKED. No result from the active195 or sealed304 scope is adopted. CP162 is a base checkpoint only: the finite63 and actual sources are bound through their separate complete immutable source packets, without a false committed-at-base claim.

The independent mathematical source peers are reused exactly. They are not repeated or converted into native acceptance. The actual endpoint has caps, base0/80/160 and width>=7; it excludes the selected negative phase53 prefix set, while the saved positive terminal and undecided whole-cap problem remain in the source packet.

The metadata utility checked all65 complete source hashes, physical paths, direct imports and axiom commands; every55 whole original record and import list against both retained bases; exact acyclic reachable closure and build order; static controller literals; and a21-operation exact byte inverse to the predecessor. Source-written short print names and their fully qualified planned commands are both retained. All1,528 checks passed. The first two metadata utility attempts stopped on printer representation and ast.literal_eval handling, respectively; exact sources, diagnostics and whole inverses remain in history. No subject or controller was invoked.

Execution remains gated on the separate independent metadata peer, complete executable/35-fixture/config peer, immutable stage/candidate review and authorized activation. ready remains false.
'''
argument_pin = write('ARGUMENT.md', argument)
manifest = {
    'schema': 'p196-terminal65-restoration-author-packet-v1',
    'status': 'FROZEN_METADATA_PENDING_INDEPENDENT_PEER', 'ready': False,
    'restoration': out['restoration'], 'source_inventory': out['source_inventory'],
    'axiom_inventory': out['axiom_inventory'], 'whole_inverse': out['whole_inverse'],
    'comparison': out['comparison'], 'utility': out['utility'],
    'utility_history': history_pin, 'argument': argument_pin,
    'scope': restoration['scope'], 'required_synthetic_cases': 35,
    'full_source_reviews': restoration['source_reviews'],
    'source_packet': restoration['source_packet'],
    'baseline_restoration': refs['baseline_restoration'],
    'official_authentication_basis': refs['official_basis'],
    'prior_native103_unknown': restoration['prior_native103_unknown'],
    'author_checks': 1528, 'whole_restoration_inverse_operations': 21,
    'source_changes': 0, 'payload_actions': 0, 'subject_invocations': 0,
}
manifest_pin = write('MANIFEST.json', manifest)
previous = json.loads((R / 'inputs/FINITE_REVIEW_INDEX.json').read_text())
files = [dict(row, path='closed-source-packet/' + row['path']) for row in previous['files']]
files += [dict(path='closed-source-packet/INDEX.json', **refs['finite_index']), dict(path='closed-source-packet/HANDOFF.json', **refs['finite_handoff'])]
exclude = {'INDEX.json', 'HANDOFF.json', 'PUBLICATION_PLAN.json', 'PUBLICATION_RECEIPT.json', 'LOCAL_PACKET_PINS.json'}
own_files = []
for path in sorted(R.rglob('*')):
    if not path.is_file() or '__pycache__' in path.parts:
        continue
    rel = path.relative_to(R).as_posix()
    if rel in exclude:
        continue
    row = dict(path=rel, **pin(path.read_bytes()))
    own_files.append(row)
    files.append(row)
assert len({r['path'] for r in files}) == len(files)
index = {'schema': 'p196-terminal65-restoration-complete-file-index-v1', 'status': 'FROZEN_METADATA_PENDING_INDEPENDENT_PEER',
    'files': files, 'file_count': len(files), 'own_file_count': len(own_files),
    'preserved_closed_source_paths': previous['file_count'],
    'coherent_history': 'All303 prior closed source paths plus their index and handoff are retained under closed-source-packet. Complete predecessor restoration, original basis, contract and utility preparation history remain exact.'}
index_pin = write('INDEX.json', index)
handoff = {'schema': 'p196-terminal65-restoration-author-handoff-v1', 'status': 'READY_FOR_INDEPENDENT_METADATA_PEER', 'ready': False,
    'manifest': manifest_pin, 'index': index_pin, 'restoration': out['restoration'],
    'source_inventory': out['source_inventory'], 'axiom_inventory': out['axiom_inventory'],
    'comparison': out['comparison'], 'whole_inverse': out['whole_inverse'],
    'utility': out['utility'], 'utility_history': history_pin,
    'scope': restoration['scope'], 'required_synthetic_cases': 35,
    'subject_order': 'LateForward, exact63 finite build_order, physical LateActual.',
    'historical_status': restoration['prior_native103_unknown'],
    'original_projection': 'Exact50 foundation and5 other rows, unchanged3a153 and94bde; no payload action.',
    'source_checkpoint': restoration['source_checkpoint'], 'checkpoint_qualification': restoration['source_checkpoint_note'],
    'closed_source_reviews': restoration['source_reviews'],
    'pending': ['Independent restoration metadata peer', 'Complete executable,35-fixture and config peer', 'Immutable stage/candidate and authorized activation'],
    'local_directory': str(R), 'subject_invocations': 0, 'original_payload_actions': 0}
handoff_pin = write('HANDOFF.json', handoff)
known = {r['git_blob'] for r in previous['files']} | {p['git_blob'] for p in refs.values()}
known |= {r['source']['git_blob'] for r in restoration['subjects']}
new_files = [r for r in own_files if r['git_blob'] not in known]
new_files += [dict(path='INDEX.json', **index_pin), dict(path='HANDOFF.json', **handoff_pin)]
plan = {'schema': 'p196-terminal65-metadata-publication-plan-v1', 'files': new_files, 'count': len(new_files),
    'all_exact_source_bytes_previously_remote': True, 'publication_only_no_ref_or_subject_action': True}
plan_pin = write('PUBLICATION_PLAN.json', plan)
write('LOCAL_PACKET_PINS.json', {'manifest': manifest_pin, 'index': index_pin, 'handoff': handoff_pin, 'publication_plan': plan_pin,
    'file_count': len(files), 'new_publication_files': len(new_files)})
print(dump({'manifest': manifest_pin, 'index': index_pin, 'handoff': handoff_pin, 'file_count': len(files), 'new_files': len(new_files)}))
