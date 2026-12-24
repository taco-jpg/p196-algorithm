"""Evidence-only structural review. This script never invokes Lean or a checker."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
COMBINED = Path('/workspace/library-files/.p196-migration105/integration')
OWNER106 = Path('/home/agent/p196-organization-106')
sys.path.insert(0, str(COMBINED / 'tools'))
from lean_source import banned_matches, imports, meta_matches, strip
from registry_fragments import decode_registry, fragment_paths, parse_fragment


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git_sha(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


checks = []


def check(name, condition, **details):
    checks.append({'check': name, 'passed': bool(condition), **details})
    if not condition:
        raise AssertionError(name)


packet = json.loads((HERE / 'INTEGRATION_PACKET.json').read_text())
origin = json.loads((HERE / 'evidence/integration-origin.json').read_text())
excerpt = json.loads((HERE / 'evidence/migration-map-excerpt.json').read_text())
original = (HERE / 'original/CanonicalIntervalValue.lean.txt').read_bytes()
candidate = (HERE / 'source/CanonicalIntervalValue.lean.txt').read_bytes()
check('exact_original_accepted_source', len(original) == 2309 and
      sha(original) == 'cac15f777d7c4114cefb286a12b9e7af8d3f4675efeb003eaf20b35a072c4b19')
old_lines = original.splitlines(keepends=True)
new_lines = candidate.splitlines(keepends=True)
changes = packet['exact_source_changes']
check('exactly_two_import_token_changes', len(changes) == 2 and
      old_lines[:2] == [b'import ' + r['old_module'].encode() + b'\n' for r in changes] and
      new_lines[:2] == [b'import ' + r['new_module'].encode() + b'\n' for r in changes] and
      old_lines[2:] == new_lines[2:])
restored = b''.join(old_lines[:2] + new_lines[2:])
check('position_aware_inverse_restores_exact_original', restored == original,
      restored_sha256=sha(restored), non_import_bytes_sha256=sha(b''.join(new_lines[2:])))
for row in packet['files']:
    data = (HERE / row['packet_path']).read_bytes()
    check('packet_file_binding', len(data) == row['bytes'] and sha(data) == row['sha256'] and
          git_sha(data) == row['git_blob_sha'], packet_path=row['packet_path'])
check('source_hashes_distinct_and_correct', sha(candidate) == packet['candidate_source_sha256'] and
      sha(candidate) != sha(original), candidate_sha256=sha(candidate))
check('original_acceptance_not_reassigned', origin['original']['module'] == packet['original_module'] and
      origin['original']['source_sha256'] == sha(original) and
      origin['canonical_proposal']['canonical_native_verification'] is None and
      packet['canonical_acceptance'] is None and packet['migration_native_acceptance'] is None)

for root in [OWNER106, COMBINED]:
    data = (root / excerpt['manifest']['relative_path']).read_bytes()
    check('exact_reviewed_migration_manifest', sha(data) == excerpt['manifest']['sha256'] and
          git_sha(data) == excerpt['manifest']['git_blob_sha'], root=str(root))
    mapping = json.loads(data)
    check('actual_mapping_matches_replacements', all(mapping['module_mapping'][r['old_module']] ==
          r['new_module'] for r in changes), root=str(root))
    for dep in excerpt['exact_dependency_files']:
        data = (root / dep['path']).read_bytes()
        check('unchanged_relocated_dependency_source', len(data) == dep['bytes'] and
              sha(data) == dep['sha256'] and git_sha(data) == dep['git_blob_sha'],
              root=str(root), path=dep['path'])

for guidance in excerpt['subject_placement_guidance']:
    data = Path(guidance['local_path']).read_bytes()
    check('exact_subject_guidance_or_parser', sha(data) == guidance['sha256'], path=guidance['local_path'])

code = strip(candidate.decode())
check('canonical_lexical_source_policy', not list(banned_matches(code)) and not list(meta_matches(code)))
check('canonical_import_parser', imports(candidate.decode()) == [r['new_module'] for r in changes])
check('two_original_theorems_only', re.findall(r'^theorem\s+(\w+)', code, re.M) ==
      ['canonical_interval_digit_join', 'canonical_interval_value_join'])
check('historical_namespace_preserved', 'namespace P196Research70.CanonicalIntervalValue' in code and
      'end P196Research70.CanonicalIntervalValue' in code)
check('two_original_axiom_print_commands_preserved', re.findall(r'^#print axioms (\S+)', code, re.M) ==
      ['canonical_interval_digit_join', 'canonical_interval_value_join'])

key, entry = parse_fragment((HERE / 'registry/CanonicalIntervalValue.json').read_text(),
                            'CanonicalIntervalValue.json')
check('minimal_exact_endpoint_registry', key == 'CanonicalIntervalValueR70' and
      entry['roots'] == entry['modules'] == [packet['proposed_module']] and
      entry['endpoints'] == packet['endpoints'] and
      entry['endpoint_modules'] == {e: packet['proposed_module'] for e in packet['endpoints']})
projects = dict(decode_registry((COMBINED / 'lean/registry.json').read_text(), 'lean/registry.json')['projects'])
fragments = fragment_paths(COMBINED / 'lean/registry.d')
for f in fragments:
    k, e = parse_fragment(f.read_text(), f)
    check('existing_registry_project_unique', k not in projects, project=k)
    projects[k] = e
check('no_existing_project_or_fragment_basename_collision', key not in projects and
      all(f.name != 'CanonicalIntervalValue.json' for f in fragments),
      reviewed_projects=len(projects), reviewed_fragments=len(fragments))
collisions = []
for name, existing in projects.items():
    if packet['proposed_module'] in existing.get('modules', []) or set(packet['endpoints']).intersection(existing.get('endpoints', [])):
        collisions.append(name)
check('no_existing_registered_module_or_exact_endpoint_collision', not collisions, collisions=collisions)
check('mathematical_subject_paths_only', packet['files'][0]['destination_path'].startswith('lean/P196/DigitCarry/') and
      packet['files'][1]['destination_path'].startswith('lean/registry.d/digit-carry/') and
      packet['files'][2]['destination_path'].startswith('results/digit-carry/') and
      packet['files'][3]['destination_path'].startswith('reports/digit-carry/'))
for row in packet['files']:
    check('new_destination_not_existing_source', not (COMBINED / row['destination_path']).exists(),
          destination=row['destination_path'])
patch_path = HERE / 'canonical-generic2-subject.patch'
patch = patch_path.read_bytes()
check('exact_patch_hash', sha(patch) == packet['patch_sha256'])
check('patch_has_exactly_four_new_files', re.findall(r'^\+\+\+ b/(.+)$', patch.decode(), re.M) ==
      [r['destination_path'] for r in packet['files']] and patch.count(b'new file mode 100644\n') == 4)
command = ['git', '-C', str(COMBINED), 'apply', '--check', '--whitespace=error-all', str(patch_path)]
result = subprocess.run(command, text=True, capture_output=True)
check('read_only_git_apply_check', result.returncode == 0, command=command,
      exit=result.returncode, stdout=result.stdout, stderr=result.stderr)

report = {
    'schema': 'p196-subject-candidate-static-review-v1',
    'status': 'STATIC_SUBJECT_PACKET_REVIEW_PASSED',
    'checks_passed': len(checks), 'checks': checks,
    'candidate_source_sha256': sha(candidate), 'original_source_sha256': sha(original),
    'patch_sha256': sha(patch),
    'migration_manifest_sha256': excerpt['manifest']['sha256'],
    'reviewed_worktree': str(COMBINED),
    'native_processes_started': 0, 'refs_created_or_moved': 0,
    'live_project_files_modified': 0,
    'canonical_acceptance': None, 'migration_native_acceptance': None,
    'limitations': [
        'This review only checks structural evidence and does not execute Lean, a kernel checker, or an imported endpoint audit.',
        'The local subject migration commit was unavailable through GitHub during review; the migration manifest labels native verification pending.',
        'Original scoped acceptance belongs to the original module and original source. No historical object is relabeled.',
        'Canonical catalog generation and maintenance gates belong to the reconciled integration tree and remain pending.',
        'Exact endpoint absence is a duplication check, not a mathematical novelty claim.'
    ]
}
(HERE / 'STATIC_REVIEW.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'checks'}, indent=2))
