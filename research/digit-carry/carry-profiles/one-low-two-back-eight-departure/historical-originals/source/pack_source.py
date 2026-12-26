from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent

def pins(raw):
    data = raw.encode('utf-8')
    return {
        'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
    }

def read(name):
    return (ROOT / name).read_text(encoding='utf-8')

def save(name, value):
    raw = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    (ROOT / name).write_text(raw, encoding='utf-8')
    return raw

source_name = 'OneLowTwoBackEightDeparture.lean.txt'
source = read(source_name)
audit = read('ImportedAudit.lean.txt')
report = json.loads(read('AUTHOR_CHECKS.json'))
assert report['checks_passed'] == 204
assert report['finding_count'] == 19
assert pins(source)['sha256'] == 'c9590baed0414597a356ae509a680a6191cf4e802dfd5efabd4bcc2e828e122b'
assert pins(audit)['sha256'] == '004739564d3cb7c376eb4b2af0d029927ddde5f312a8c91270958a166dcd5d5f'

provenance = {
    'schema': 'p196-source-provenance-v1',
    'module': 'P196.Direct196Nongrowth.OneLowTwoBackEightDeparture',
    'status': 'source-only; author data checks passed; independent review and native verification pending',
    'source': {'path': source_name, **pins(source)},
    'audit': {'path': 'ImportedAudit.lean.txt', **pins(audit)},
    'literal_imports': ['P196.Direct196Nongrowth.OneLowTwoBackBoundary'],
    'source_dependency_closure': [
        {
            'module': 'P196.Foundations.LychrelDigitSums',
            'source': {'path': 'context/LychrelDigitSums.lean.txt', **pins(read('context/LychrelDigitSums.lean.txt'))},
            'accepted_source_owner': '14af1030b46be34fa35823937e2e884699071665',
            'accepted_source_path': 'reports/research/Serotine91ActualElevenLowThirteenClockFork/51798497711_1/actual-files/P196/Foundations/LychrelDigitSums.lean',
            'status': 'established accepted Foundation source reused; no object acquisition or native execution here',
        },
        {
            'module': 'P196.Direct196Nongrowth.OneLowTwoBackBoundary',
            'source': {'path': 'context/OneLowTwoBackBoundary.lean.txt', **pins(read('context/OneLowTwoBackBoundary.lean.txt'))},
            'root_reported_source_commit': '55959f463db0809c544a9009fd816739ad6db07d',
            'saved_input_path': '/workspace/scratch/ab208c869d0b/research_cache/one_low_two_back_independent_review/ORIGINAL_INPUTS.json',
            'saved_input_key': 'files/attempt2/work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean/content',
            'status_at_author_start': 'Root reported native3/full6 success; independent admission pending; no original recollection by author',
            'public_apis_reused': ['actual_boundary_rows', 'actual_matched_eight_strict', 'selected_boundary_rows'],
            'private_literal_copies': ['back_equation', 'growth_identity'],
        },
    ],
    'source_only_helper_and_history_context': {
        'packet_blob': 'cc80841a2829be4eb350802fc255224cdb07195a',
        'packet_bytes': 1548211,
        'packet_sha256': '83f2fc04dbae8cd54de3ed53ab048e9a2cf7170185933138c5990b6903d9df07',
        'source_blob': '5b3fb39c6157860461d4780755f8e8a26abbd4a4',
        'source': {'path': 'context/OneTenZeroElevenAdvance.lean.txt', **pins(read('context/OneTenZeroElevenAdvance.lean.txt'))},
        'status': 'source-only; not a claimed accepted imported object',
        'literal_private_copies': ['matched_frame_balance', 'incoming_a_base', 'matched_e_step'],
        'history_predicates': ['ElevenControlledFourteen', 'ElevenSelectedAdvancedFrame'],
        'literal_runtime_import': False,
    },
    'same_history_specialization': {
        'current_index': 'i = k+1, where cc808 supplies ElevenControlledFourteen e u E L k',
        'witness_policy': 'No new existential index. Original n, ordered prior pairs, selected certificate, and other parent arms remain in the surrounding caller.',
        'original_prefix_used': 'u 0 = 1; already explicit in cc808',
        'new_actual13_wrapper': False,
    },
    'overlap_check': {
        'new_ports': {'low': [0, 1, 1], 'back': [0, 0, 1]},
        'nonmatching_held_interfaces': [
            {'interface': 'FourSmallFollowing', 'low': [0, 1, 0], 'back': [0, 0, 1]},
            {'interface': 'ThirteenAdvance lower-two', 'low': [0, 1, 1], 'back': [0, 0, 0]},
            {'interface': 'historical ThirteenFollowing', 'low': [0, 1, 1], 'back': [1, 0, 0]},
            {'interface': 'RepeatZero', 'low': [0, 0, 1], 'back': [1, 1, 1]},
        ],
        'no_unseen_global_supplier_claim': True,
    },
    'scope_guards': {
        'all_current_selected_equalities': True,
        'all_next_selected_equalities': True,
        'both_current_E_aliases': [0, 9],
        'both_next_E_aliases': [3, 12],
        'current_E9_forces_next_E12': True,
        'physical_next_room_explicit': True,
        'selected_next_room_derived': True,
        'recurrence_claim': False,
        'fixed_selected_distance_claim': False,
        'actual196_conclusion': False,
    },
    'author_actions': {'lean_processes': 0, 'checker_processes': 0, 'provider_original_requests': 0, 'ref_mutations': 0, 'theorem_admissions': 0},
    'computed_file_git_ids': 'These content identities do not by themselves assert individual remote object creation.',
}
save('PROVENANCE.json', provenance)

inputs = [source_name, 'ImportedAudit.lean.txt', 'CONSTRUCTION.json', 'build_source.mjs',
          'verify_source.mjs', 'context/OneLowTwoBackBoundary.lean.txt',
          'context/OneTenZeroElevenAdvance.lean.txt', 'context/LychrelDigitSums.lean.txt']
reproduction = {
    'schema': 'p196-data-only-reproduction-v1',
    'command': ['node', 'verify_source.mjs'],
    'working_directory': 'extracted packet root',
    'inputs': {name: pins(read(name)) for name in inputs},
    'expected_outputs': {name: pins(read(name)) for name in ['AUTHOR_CHECKS.json', 'ENDPOINTS.json']},
    'expected_checks': 204,
    'expected_findings': 19,
    'no_Lean_execution': True,
    'no_network_required_for_reproduction': True,
}
save('REPRODUCTION.json', reproduction)

names = inputs + ['ENDPOINTS.json', 'AUTHOR_CHECKS.json', 'PROVENANCE.json',
                  'PROOF.md', 'REPRODUCE.md', 'REPRODUCTION.json', 'pack_source.py']
assert len(names) == len(set(names))
files = {name: {'content': read(name), **pins(read(name))} for name in names}
packet = {
    'schema': 'p196-complete-source-packet-v1',
    'task': 'SAME U8 departure from one-low/two-back boundary',
    'module': provenance['module'],
    'status': provenance['status'],
    'source_path': source_name,
    'audit_path': 'ImportedAudit.lean.txt',
    'full_endpoint_count': 3,
    'endpoint_argument_counts': [15, 27, 32],
    'file_count': len(files),
    'files': files,
    'source': pins(source),
    'audit': pins(audit),
    'author_check': {'checks': 204, 'findings': 19, 'path': 'AUTHOR_CHECKS.json', **pins(read('AUTHOR_CHECKS.json'))},
    'reproduction_path': 'REPRODUCTION.json',
    'native_status': 'NOT_RUN',
    'acceptance_status': 'NOT_CLAIMED',
}
raw = save('SOURCE_PACKET.json', packet)
pin = {'path': 'SOURCE_PACKET.json', **pins(raw), 'remote_created': False, 'remote_readback_exact': False}
save('SOURCE_PACKET_PIN.json', pin)
print(json.dumps({'files': len(files), 'packet': pin}, ensure_ascii=False))
