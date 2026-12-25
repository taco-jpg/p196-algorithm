"""Prepare source-only metadata; never runs Lean, a predicate, or a workflow."""
from pathlib import Path
import copy, hashlib, json

HERE = Path(__file__).resolve().parent
ROOT = 'research/checkpoints/f86-original-pilot-sparse-profile-20261225'
MODULE = 'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129'
COVERAGE = 'P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage'
SOURCE = 'ce50a42245fb4de65536dad11d1c0493f63fc94e8cfacfe2ba22c83b235038d8'
COVERAGE_SHA = '606becb0a7d65059df3e20d0c773a9f0df910e120c7b397054fa3697368ed98d'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def save(name, value):
    raw = (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()
    (HERE / name).write_bytes(raw)
    return {'sha256': sha(raw), 'bytes': len(raw)}

old_raw = (HERE / 'original_profile.json').read_bytes()
assert sha(old_raw) == '9ad34c6d3cb446c7f68fdd146a3b64dd3dd31898a9f5fbd23e71f65bdafe134e'
old = json.loads(old_raw)
source = (HERE / 'Pilot129.lean.txt').read_bytes()
assert sha(source) == SOURCE and len(source) == 1263
original = (HERE / 'Pilot129.original.lean.txt').read_bytes()
assert sha(original) == old['source_modules'][MODULE]['sha256'] and len(original) == 951
review = (HERE / 'INDEPENDENT_SOURCE_REVIEW.json').read_bytes()
assert sha(review) == 'fc0ebc4f66791d95aa92eb7dda5baa7db41b8b5960d942a4802dd9f684be8b44'

new = copy.deepcopy(old)
pin = new['source_modules'][MODULE]
pin['sha256'], pin['bytes'] = SOURCE, len(source)
pin['preserved_source'] = {
    'path': ROOT + '/Pilot129.lean.txt', 'sha256': SOURCE, 'bytes': len(source)}
pin['origin'] = {
    'commit': '50093d7eadd2646ee7e08e10467d2f7767f70789',
    'path': 'research/checkpoints/f86-original-pilot-sparse-repair-20261225/Pilot129.lean.txt'}
new['numeric_pilot_source_rewritten'] = True
new['required_prior_selected_modules'] = {COVERAGE: COVERAGE_SHA}
note = (HERE / 'Full684QuadCut2Pilot129.md').read_bytes()
original_note = (HERE / 'Full684QuadCut2Pilot129.original.md').read_bytes()
assert sha(original_note) == old['notes'][0]['sha256']
assert len(note.decode().splitlines()) <= 15
new['notes'][0] = {
    'path': old['notes'][0]['path'], 'sha256': sha(note), 'bytes': len(note),
    'preserved_source': {'path': ROOT + '/Full684QuadCut2Pilot129.md',
                         'sha256': sha(note), 'bytes': len(note)}}
profile_pin = save('pilot.json', new)

# An exact metadata inverse, separate from the existing source proof inverse.
inverse = copy.deepcopy(new)
inverse['source_modules'][MODULE] = copy.deepcopy(old['source_modules'][MODULE])
inverse['numeric_pilot_source_rewritten'] = old['numeric_pilot_source_rewritten']
inverse['required_prior_selected_modules'] = copy.deepcopy(old['required_prior_selected_modules'])
inverse['notes'] = copy.deepcopy(old['notes'])
assert inverse == old
unchanged = [m for m in old['source_modules'] if m != MODULE]
assert len(unchanged) == 3 and all(new['source_modules'][m] == old['source_modules'][m] for m in unchanged)
for field in ('name', 'status', 'module_count', 'endpoint_count', 'official_verify_invocations',
              'separate_full_build', 'registry_paths', 'registries', 'P196_resolved',
              'unrelated_later_modules_included', 'full_checkB_asserted'):
    assert new[field] == old[field]
assert new['module_count'] == 4 and new['endpoint_count'] == 1

save('PROFILE_AMENDMENT.json', {
    'schema': 'p196-source-only-pilot-profile-amendment-v1',
    'status': 'INACTIVE_PENDING_GENUINE_PHYSICAL6_ACCEPTANCE_AND_FINAL_ACTIVATION_REVIEW',
    'profile': dict(profile_pin, path=ROOT + '/pilot.json'),
    'original_profile': {'sha256': sha(old_raw), 'bytes': len(old_raw), 'local_path': 'original_profile.json'},
    'exact_profile_inverse_passed': True,
    'profile_delta': [
        'Replace only Pilot129 source/preservation/origin pins with the reviewed ce50 proof.',
        'Set numeric_pilot_source_rewritten true because its proof body changed; data and statement did not.',
        'Require exact SparseCoverage606 in the immediate accepted upstream selection instead of Lookup.',
        'Replace only the outdated current note and its preserved-note pins; preserve the exact original note as history.'
    ],
    'immediate_selected_prerequisite': {COVERAGE: COVERAGE_SHA},
    'earlier_retained_acceptance': {
        'module': 'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Lookup',
        'source_sha256': '7d9c7ed87327d90c0d85347b2cef861aeaf5d59a1bd29cc610b4d126059454ca',
        'actual_run': 51692784632,
        'acceptance_sha256': '5139b1eb05f3bdefad2b53c47e67f675df06fe134d1494945d871f69322a0616',
        'replay_key': '0811109e5fe775529dc5b80fb348b26d63f1e82c299c4e2e99b4c0ae1d099eb1',
        'promoted_to_physical6_selected_module': False
    },
    'unchanged_data_modules': unchanged,
    'current_note': {'sha256': sha(note), 'bytes': len(note),
                     'path': ROOT + '/Full684QuadCut2Pilot129.md'},
    'original_note': {'sha256': sha(original_note), 'bytes': len(original_note),
                      'local_path': 'Full684QuadCut2Pilot129.original.md'},
    'prior_profile_revision': '48a5572a48af543766e77e164a55a163b39f50d0',
    'statement': 'rowB pilotCertificate 2 129=true',
    'endpoint': 'PeriodicCapReturn.Full684QuadCertificate.Cut2.row129_checked',
    'checker_predicate_unchanged': True,
    'numeric_data_unchanged': True,
    'options_and_resource_limits_unchanged': True,
    'generic_prerequisite_acceptance': None,
    'new_upstream_artifact': None,
    'new_source_equivalent_base': None,
    'activation_ready': False,
    'original_failure': {
        'run': 51694975728, 'job': 159802308685,
        'reason': 'LEAN_PROCESS_RSS_EXCEEDED_8_GIB',
        'evidence_commit': 'f0db95db6b5b48d3f39b03eb82984ae5d8776750',
        'readback_commit': '4f735f5d36336dab0ab5338b68b4645067258f82',
        'outcome_sha256': 'd7f0da771565f2b04f92d2169c184bf622ecf4c99f597a2e72b1e99f448f77cc',
        'original_data_objects_accepted': False
    },
    'source_review': {
        'commit': 'c75f7156391ca05ee6afd6d4cdd5170dbaf87dad',
        'path': 'research/checkpoints/f86-original-pilot-sparse-review-20261225/INDEPENDENT_SOURCE_REVIEW.json',
        'sha256': sha(review), 'bytes': len(review)
    },
    'runtime_contract': {
        'cache_import_sha256': '41c0311d498c552d638398791eb6079d6298c6a666b2db1ae2ea8749f66ff7b6',
        'selected_guard': 'required_prior_selected_modules checks immediate acceptance.own_source_modules and accepted_module_keys.',
        'runtime_changed': False, 'verifier_changed': False
    },
    'performed': ['Byte/hash validation, profile metadata transformation, exact inverse, unchanged inventory comparison'],
    'not_performed': ['Lean compilation', 'Official replay', 'Boolean evaluation', 'Native query', 'Workflow or ref activation']
})
files = ['pilot.json', 'original_profile.json', 'Pilot129.lean.txt', 'Pilot129.original.lean.txt',
         'INDEPENDENT_SOURCE_REVIEW.json', 'PROFILE_AMENDMENT.json', 'prepare_profile.py',
         'Full684QuadCut2Pilot129.md', 'Full684QuadCut2Pilot129.original.md']
save('source_manifest.json', {
    'schema_version': 1,
    'status': 'SOURCE_ONLY_INACTIVE',
    'files': {name: {'sha256': sha((HERE/name).read_bytes()), 'bytes': (HERE/name).stat().st_size} for name in files}
})
print(json.dumps({'profile': profile_pin, 'files': len(files)+1, 'inverse': 'PASS', 'activation_ready': False}))
