"""New explicit-input failure verifier. Prepared source only; Root owns invocation."""
import hashlib
import json
from pathlib import Path
import sys

PINS = {'coordinator_failure.json': {'bytes': 406, 'sha256': 'd7f1858fa875a795ec912c123f798fa5e6b1ca61aa8b7ef692916abf864283e5', 'git_blob': '2491bf0830e8d0caa40cce756996bf92aaadd021'}, 'decoded_result.json': {'bytes': 15703, 'sha256': '6d1436e8eb4b114969956b0531922de4f58951f8ec4e3bbe317d30cce5c2ee3e', 'git_blob': '62e6c5474b457a3c01439a957201f7908b4231a0'}, 'actual_provider_metadata.json': {'bytes': 33312, 'sha256': '710fe32e2e10de1d9703995bc008b2a6a9b9922e06c483f373d72fe6aad85451', 'git_blob': 'a7f420038b10016820156dadc39afda5071e74e6'}}
ACTUAL = {'source_commit': 'ae7daa1b9f84b1ea91d7bb1e95f13210c3e8822c',
          'source_tree': '83eeb8bc18d8418ce88cad030d3357c764bc6814',
          'sole_parent': '9f8cda6636f8c032708704d5b1da019208c14a0f',
          'run_id': 52023920197, 'job_id': 160854401292, 'attempt': 1}

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()}

def verify_saved_failure(directory):
    checks = []
    def require(name, condition):
        checks.append({'id': name, 'pass': bool(condition)})
        if not condition:
            raise ValueError('Explicit-input failure verification refused: ' + name)
    raws = {}
    for name, expected in PINS.items():
        path = directory / name
        require('regular:' + name, path.is_file() and not path.is_symlink())
        require('bounded:' + name, path.stat().st_size == expected['bytes'])
        raw = path.read_bytes()
        require('identity:' + name, identity(raw) == expected)
        raws[name] = raw
    # All three complete raw identities precede JSON interpretation.
    failure = json.loads(raws['coordinator_failure.json'])
    decoded = json.loads(raws['decoded_result.json'])
    metadata = json.loads(raws['actual_provider_metadata.json'])
    require('actual_tuple', all(type(metadata[k]) is type(v) and metadata[k] == v for k, v in ACTUAL.items()))
    require('saved_terminal_metadata', metadata['event'] == 'push' and metadata['provider_conclusion'] == 'failure')
    require('exact_failure_fields', set(failure) == {'status', 'phase', 'compile_helper_invocations',
            'error_class', 'official_replays', 'http_status', 'provider_http_failure',
            'old_import_compiles', 'old_proof_replays', 'no_automatic_retry',
            'actual_compile_status_must_be_read_from_retained_original_stage'})
    require('failure_status', failure['status'] == 'INCOMPLETE_REQUIRES_EXPLICIT_REVIEW')
    require('precompiler_phase', failure['phase'] == 'SOURCE_AND_DISPATCH_PREFLIGHT')
    require('zero_compiler_helper', type(failure['compile_helper_invocations']) is int and failure['compile_helper_invocations'] == 0)
    require('runtime_error_class_only', failure['error_class'] == 'RuntimeError')
    require('zero_proof_counters', all(type(failure[k]) is int and failure[k] == 0 for k in
            ['official_replays', 'old_import_compiles', 'old_proof_replays']))
    require('provider_error_metadata_absent', failure['http_status'] is None and failure['provider_http_failure'] is None)
    require('permanent_no_retry', failure['no_automatic_retry'] is True)
    require('retained_stage_required', failure['actual_compile_status_must_be_read_from_retained_original_stage'] is True)
    require('decoded_scope', decoded['status'] == 'PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY' and
            decoded['proof_acceptance'] is False and decoded['original_proof_stage_status'] == 'NOT_INFERRED')
    require('one_export', set(decoded['files']) == {'coordinator_failure'})
    exported = decoded['files']['coordinator_failure']
    require('exact_saved_export', exported['utf8'].encode('utf-8') == raws['coordinator_failure.json'] and
            exported['bytes'] == PINS['coordinator_failure.json']['bytes'] and
            exported['sha256'] == PINS['coordinator_failure.json']['sha256'])
    records = decoded['records']
    require('exact_23_records', len(records) == 23 and len({r['role'] for r in records}) == 23)
    require('failure_record', records[0]['role'] == 'coordinator_failure' and
            records[0]['status'] == 'EXACT_RAW_BYTES' and records[0]['bytes'] == 406 and
            records[0]['sha256'] == PINS['coordinator_failure.json']['sha256'])
    require('remaining_exports_absent', all(r['status'] == 'ABSENT_FROM_THIS_EXECUTION' for r in records[1:]))
    require('no_object_export', 'compiler_stage_object' not in decoded['files'])
    require('decoder_no_proof_calls', all(type(decoded[k]) is int and decoded[k] == 0 for k in
            ['artifact_downloads', 'archive_scans', 'compiler_calls', 'checker_calls', 'proof_calls']))
    return {'schema': 'p196-factored-repair3-saved-precompiler-failure-verification-v1',
            'status': 'VERIFIED_PRE_COMPILER_SOURCE_PREFLIGHT_FAILURE_NO_TARGET_OBJECT',
            'actual': ACTUAL, 'input_pins': PINS, 'checks': checks,
            'passed': len(checks), 'failed': 0, 'compile_helper_invocations': 0,
            'source_exception_message_available': False, 'failure_cause_inferred_from_terminal_metadata': False,
            'source_level_schema_diagnosis_is_separate': True,
            'current_target_compile_status': 'NOT_STARTED', 'actual_object': None,
            'full_kernel_acceptance': False, 'proof_acceptance': False,
            'adopted_complete_custody_commit': 'be7759d1c45b9a9f7569966f31742ed9cb466e0b',
            'adopted_closed_original_requests': 1, 'adopted_closed_decoder_invocations': 1,
            'new_original_requests': 0, 'new_decoder_invocations': 0, 'compiler_calls': 0,
            'old_validator_replays': 0, 'automatic_retry': False, 'P196': 'UNRESOLVED'}

if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('Usage: verify_saved_precompiler_failure.py INPUT_DIRECTORY NEW_OUTPUT_JSON')
    output = Path(sys.argv[2])
    if output.exists():
        raise SystemExit('Refusing to replace an existing verification output')
    result = verify_saved_failure(Path(sys.argv[1]))
    with output.open('x') as stream:
        json.dump(result, stream, indent=2)
        stream.write('\n')
