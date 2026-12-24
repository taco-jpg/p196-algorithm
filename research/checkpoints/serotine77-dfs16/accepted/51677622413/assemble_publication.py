from pathlib import Path
import hashlib
import json

root = Path('/tmp/p196_r77_dfs16/accepted/51677622413')
publication = root / 'publication'
mapping = json.loads((publication / 'publication_files.json').read_text())
entries = json.loads((publication / 'artifact_blob_tree_entries.json').read_text())
checks = []

def add_file(repository_path, local_path, expected_sha=None):
    raw = Path(local_path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if expected_sha is not None:
        assert sha == expected_sha, (repository_path, sha, expected_sha)
    content = raw.decode('utf-8')
    assert content.encode('utf-8') == raw
    entries.append({'path': repository_path, 'mode': '100644', 'type': 'blob', 'content': content})
    checks.append({'path': repository_path, 'bytes': len(raw), 'sha256': sha})

for item in mapping['local_publication_entries']:
    add_file(item['path'], item['local_path'], item['sha256'])

zero_root = Path('/tmp/p196_r77_zero_third/evidence')
zero_mapping = json.loads((zero_root / 'publication_files.json').read_text())
for item in zero_mapping['files']:
    add_file('research/checkpoints/serotine77-zero-third/actual-compile-intake/' + item['relative_path'], item['absolute_path'], item['sha256'])
add_file('research/checkpoints/serotine77-zero-third/actual-compile-intake/publication_files.json', zero_root / 'publication_files.json')

word_root = Path('/tmp/p196_r77_worddfs7')
for name in ['accepted_dfs_interface_addendum.json', 'compare_accepted_dfs_interface.py']:
    add_file('research/checkpoints/serotine77-worddfs7-interface-intake/' + name, word_root / name)
add_file('research/checkpoints/serotine77-dfs16/accepted/51677622413/assemble_publication.py', Path(__file__))

receipt = json.loads((root / 'raw/target/strict-object-verification.json').read_text())
continuity = {
    'schema': 'p196-researcher77-continuity-after-dfs16-acceptance-v1',
    'status': 'DFS16_ACCEPTED_NATIVE_COMPLETE_EVIDENCE_PUBLISHED',
    'owner': 77,
    'P196': 'UNRESOLVED',
    'parent_commit': '333b8fefd1a37f79904b29818e2e9badc1c08b88',
    'serotine_checked_result': 4423,
    'dfs16': {
        'source_author': 88,
        'proof_repair_and_native_owner': 77,
        'module': receipt['module'],
        'endpoints': receipt['endpoints'],
        'source_commit': receipt['source_commit'],
        'mathematical_source_commit': receipt['mathematical_source_commit'],
        'source_sha256': receipt['source_sha256'],
        'source_git_blob': receipt['source_git_blob'],
        'object_sha256': receipt['object_sha256'],
        'object_bytes': receipt['object_bytes'],
        'audit_sha256': receipt['audit_sha256'],
        'run_id': 51677622413,
        'job_id': 159744959628,
        'attempt': 1,
        'actual_stage_exit_codes': [item['exit_code'] for item in receipt['actions']],
        'accepted_imports': 6,
        'accepted_dependency_compilations': 0,
        'accepted_dependency_replays': 0,
        'independent_intake_checks': 374,
        'independent_intake_sha256': '1b9894ca927e4853122ddddcc9b3c198d9bf7b933f925ab8c18af2cc121193b4',
        'primary_receipt_sha256': 'e61768e7e43a927060976ba6fdd9b5b7eae1cad5bbe94c7bfe2167e6c7970421',
        'original_archive_sha256': '22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe',
        'original_archive_bytes': 5832980,
        'archive_git_parts': 40,
        'evidence_directory': 'research/checkpoints/serotine77-dfs16/accepted/51677622413',
        'first_failed_run': 51676115262,
        'first_failure_preserved_in_parent': True,
        'canonical_integration': 'NOT_CLAIMED_OWNER28_86_99_105',
        'must_not_rerun_completed_gate': True,
    },
    'word40': {
        'final_audit_run': 51675599017,
        'status': 'ALL40_FULL_TYPES_ACCEPTED_ORIGINAL13_PAIRS_REUSED',
        'original_producer_owner': 75,
        'final_audit_owner': 88,
        'root_consumer_addendum_sha256': '7895d501776bc65689ce94140c8150c1e5ea581cbcfbb6ea9c17245ee05ae0e8',
        'root_consumer_evidence_preserved_in_parent': True,
    },
    'worddfs7': {
        'status': 'ORIGINAL_SOURCE_OWNED_BY88_NATIVE_PENDING',
        'source_sha256': '4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3',
        'audit_sha256': '948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c',
        'verification_owner': 88,
        'ownership_event': 4420,
        'root_acknowledgement': 4435,
        'root_native_calls': 0,
        'accepted_dependency_interface_addendum_sha256': 'e3c0208e96e1eba4badfde938746f3fd89689bdeb2a8b8319ec5b25f15b6da3b',
    },
    'zero_third_scalar': {
        'source_sha256': '05cbacc0ed9817cfebde61362a2f9c45c19b0045f623722bea16bf02d3fcab9f',
        'audit_sha256': '9128f81cd78fc34cc39862a589ba775ef1be3bd9e2675c3d8e70e25bfbf76078',
        'object_sha256': 'dd7dea4f58c61fff501ca66d41ba9e20da0780f4df4255cd76b884fd3fe2085f',
        'object_bytes': 1027800,
        'original_actual_compilation': 'PASSED',
        'root_last_verified_status': 'COMPILED_PENDING_OFFICIAL_SAME_OBJECT_REPLAY_AND_IMPORTED_AUDIT',
        'native_owner': 92,
        'source_owner': 77,
        'old_attempts': [51675677000, 51676952996],
        'old_attempts_stopped_at_physical_caller_build': True,
        'old_intake_sha256': '2d75c34b76c9b7674d694b95b3237b3d917b53cae8ccaf9d475ce99d3a8be8ec',
        'new_owner_report_event': 4463,
        'new_owner_report_run': 51677872472,
        'new_root_artifact_intake': 'IN_PROGRESS_NO_PREMATURE_ACCEPTANCE',
    },
    'original22_and_trace36': 'ALL_ACCEPTED_PRESERVED_IN_PARENT_ANCESTRY_DO_NOT_RERUN',
    'optional_tail3': 'HELD_PENDING_NAMED_ACTUAL196_CALLER_NO_NATIVE',
    'retired_workflow': '.github/workflows/research-serotine77-tailbridge.yml',
    'publication_scope': 'Excluded evidence and continuity only; no active Lean, registry, main, other-owner gate or permission change.',
}
continuity_path = root / 'CONTINUITY.json'
continuity_path.write_text(json.dumps(continuity, indent=2, ensure_ascii=False) + '\n')
add_file('research/checkpoints/serotine77-dfs16/CONTINUITY.json', continuity_path)
entries.append({'path': '.github/workflows/research-serotine77-tailbridge.yml', 'mode': '100644', 'type': 'blob', 'sha': None})
paths = [item['path'] for item in entries]
assert len(paths) == len(set(paths))
assert len(mapping['local_publication_entries']) == 65
assert len(zero_mapping['files']) == 27
assert len(entries) == 138
packet = {
    'parent_commit': '333b8fefd1a37f79904b29818e2e9badc1c08b88',
    'base_tree': 'c05f9ec24edab02936174f35c8c8e70b5ca6b92b',
    'entries': entries,
    'exact_text_identities': checks,
    'native_calls': 0,
    'active_source_mutations': 0,
    'completed_workflow_removed': True,
}
out = root / 'final_publication_packet.json'
out.write_text(json.dumps(packet, ensure_ascii=False, separators=(',', ':')))
data = out.read_bytes()
print(json.dumps({'path': str(out), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(), 'entries': len(entries), 'exact_text_files': len(checks)}))
