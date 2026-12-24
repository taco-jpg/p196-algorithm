#!/usr/bin/env python3
"""Prepare a held seven-module continuation from local immutable evidence.

This script neither executes Lean nor accesses the network. Original retry1
files, original stage receipts, and original archive bytes are never modified.
"""
import argparse
import json
from pathlib import Path
import zipfile
from portable_common import digest, file_sha, pin, require, save_json


def member_pin(name, data):
    return {'member': name, 'bytes': len(data), 'sha256': digest(data)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', default=str(Path(__file__).resolve().parent))
    args = parser.parse_args()
    bundle = Path(args.bundle).resolve()
    origin = json.loads((bundle / 'prior_hosted/origin-pins.json').read_text())
    original_zip = bundle / 'prior_hosted/artifact.zip'
    require(pin(original_zip) == {'bytes': 1925201,
        'sha256': '3b356de2be4ea0fbcdedffd56766b92a67650aa46ae72084ab3eb4ac6344a5cf'},
        'exact actual run51656787785 artifact')
    with zipfile.ZipFile(original_zip) as archive:
        require(archive.read('pins.json') == (bundle / 'prior_hosted/origin-pins.json').read_bytes(),
                'actual executed profile is the origin profile')
        rows = [member_pin(name, archive.read(name)) for name in sorted(archive.namelist())]
    member_manifest = {'schema': 'p196-r60-original-partial-run-member-manifest-v1',
        'run_id': 51656787785, 'run_attempt': 1, 'artifact_id': 17797008510,
        'source_commit': '16d7872e5461ef00363086f5400b3e5aeba31be7',
        'original_zip': pin(original_zip), 'members': rows,
        'original_receipts_modified': False, 'native_processes_started': 0}
    save_json(bundle / 'prior_hosted/member_manifest.json', member_manifest)
    common_old = (bundle / 'portable_common.original.py').read_text()
    old_line = "        require(all(re.search(re.escape(n) + r'\\s*:', text) for n in endpoints), 'typed endpoint missing')"
    require(common_old.count(old_line) == 1, 'one original audit-header predicate')
    corrected = common_old.replace(old_line, '        parse_checked_headers(text, endpoints)')
    corrected = corrected.replace('import re\n',
        'import re\nfrom typed_header_parser import parse_checked_headers\n', 1)
    require((bundle / 'portable_common.py').read_text() == corrected, 'only delegated audit-parser integration')
    require(pin(bundle / 'portable_common.original.py') == origin['prepared_files']['portable_common.py'],
            'original common helper retained')
    integration = {'schema': 'p196-r60-parser-integration-source-review-v1',
        'status': 'EXACT_TWO_EDIT_INTEGRATION_NO_NATIVE',
        'original': pin(bundle / 'portable_common.original.py'),
        'corrected': pin(bundle / 'portable_common.py'),
        'parser': pin(bundle / 'typed_header_parser.py'),
        'changes': ['Import the independently reviewed typed-header parser.',
                    'Replace only the old name-colon audit predicate with the parser call.'],
        'proof_sources_modified': False, 'audit_sources_modified': False,
        'runtime_controller_modified': False, 'original_stage_receipts_modified': False,
        'native_processes_started': 0, 'network_requests': 0}
    save_json(bundle / 'parser_integration_review.json', integration)
    retained_keys = ['targets', 'accepted_modules', 'dependency_archive', 'runtime', 'strict_flags',
                     'resource_limits', 'allowed_axioms', 'excluded_modules', 'repository',
                     'toolchain', 'workflow_file']
    profile = {key: origin[key] for key in retained_keys}
    def spec(name):
        return {'file': name, **pin(bundle / name)}
    profile.update({
        'schema': 'p196-r60-portable-first10-continuation-v1',
        'preparation_hold': True,
        'coordination_reference': None,
        'held_profile_file': None,
        'held_profile_sha256': None,
        'independent_review': {'status': 'PENDING'},
        'reused_modules': [row['module'] for row in origin['targets'][:3]],
        'remaining_modules': [row['module'] for row in origin['targets'][3:]],
        'endpoint_counts': {'total': 190, 'reused': 28, 'remaining': 162},
        'maximum_new_native_processes': 21,
        'prior_completed_native_processes': 9,
        'zero_native_predecessor': {**origin['zero_native_predecessor'],
                                   'zip_member': 'prior_failure/artifact.zip'},
        'prior_hosted': {**spec('prior_hosted/artifact.zip'),
            'run_id': 51656787785, 'run_attempt': 1, 'artifact_id': 17797008510,
            'source_commit': '16d7872e5461ef00363086f5400b3e5aeba31be7',
            'pins_sha256': file_sha(bundle / 'prior_hosted/origin-pins.json'),
            'artifact_api_route': '/repos/taco-jpg/p196-algorithm/actions/artifacts/17797008510/zip',
            'durable_checkpoint_commit': '208a773f6c78371a08f2c5a7f7b162e1bbd7f5c2',
            'recovery_receipt': spec('prior_hosted/actual_audit_recovery.json'),
            'recovery_review': spec('prior_hosted/recovery_independent_review.json'),
            'member_manifest': spec('prior_hosted/member_manifest.json')},
        'claims': {'P196_resolved': False, 'global_refutation_proved': False,
                   'new_native_execution_performed_during_preparation': False,
                   'whole_prior_workflow_success_claimed': False},
    })
    files = ['runner.py', 'previous_runner.py', 'portable_common.py', 'portable_common.original.py',
             'typed_header_parser.py', 'runtime_reuse.py', 'runtime_reuse_provenance.json',
             'runtime_reuse_provenance.original.json', 'first10_dependency_manifest.json',
             'first10-accepted-dependencies.tar.gz', 'prepare_continuation.py', 'release_profile.py',
             'README.md', 'research-r60-native22-first10.yml.example', 'parser_integration_review.json',
             'prior_hosted/artifact.zip', 'prior_hosted/artifact-metadata.json',
             'prior_hosted/run-metadata.json', 'prior_hosted/intake.json', 'prior_hosted/job-log.txt',
             'prior_hosted/origin-pins.json', 'prior_hosted/actual_audit_recovery.json',
             'prior_hosted/recovery_independent_review.json', 'prior_hosted/recover_actual_audit.py',
             'prior_hosted/typed_header_parser_independent_review.json', 'prior_hosted/member_manifest.json']
    for row in origin['targets']:
        files.extend([row['source_file'], row['audit_file']])
    require(len(files) == len(set(files)), 'unique explicit candidate input inventory')
    profile['prepared_files'] = {name: pin(bundle / name) for name in sorted(files)}
    target = bundle / 'pins.json'
    if target.exists():
        require(json.loads(target.read_text())['preparation_hold'] is True,
                'never overwrite a released profile')
    save_json(target, profile)
    (bundle / 'pins.json.sha256').write_text(file_sha(target) + '  pins.json\n')
    print(json.dumps({'status': 'HELD_CONTINUATION_PREPARED_NO_NATIVE_OR_NETWORK',
        'pins_sha256': file_sha(target), 'source_count': 10, 'reused_modules': 3,
        'reused_endpoints': 28, 'remaining_modules': 7, 'remaining_endpoints': 162,
        'native_processes_started': 0, 'network_requests': 0}, indent=2))


if __name__ == '__main__':
    main()
