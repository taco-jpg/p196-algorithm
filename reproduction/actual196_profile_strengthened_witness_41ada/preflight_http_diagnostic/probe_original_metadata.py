#!/usr/bin/env python3
"""Observe only three fixed original metadata roles; no response body or target execution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import urllib.error
import urllib.request

REPOSITORY = 'taco-jpg/p196-algorithm'
PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/preflight_http_diagnostic'
PLAN_SHA = 'a2cf362791e5365ab3edd2ec445a0ade4f46db877e6a32537c36bd5d0be9d7ed'
ORIGINAL_HEAD = 'c6f710f8bd79d618e8d5a0665f108fba114cfe8c'
ORIGINAL_RUN = 51780042933
ROLES = (
    ('original_source_commit', 'git/commits/' + ORIGINAL_HEAD),
    ('original_run', 'actions/runs/' + str(ORIGINAL_RUN)),
    ('original_source_run_listing', 'actions/runs?head_sha=' + ORIGINAL_HEAD + '&per_page=100'),
)
NUMERIC_HEADERS = (
    'x-ratelimit-limit', 'x-ratelimit-remaining', 'x-ratelimit-used',
    'x-ratelimit-reset', 'retry-after',
)

class DiagnosticRefusal(Exception):
    pass

def need(ok, label):
    if not ok:
        raise DiagnosticRefusal(label)

def emit(value):
    print('P196_JOINT_HTTP_DIAGNOSTIC ' + json.dumps(
        value, sort_keys=True, separators=(',', ':')), flush=True)

def checked(path, pin, expected_size=None):
    need(type(pin) is str and re.fullmatch('[0-9a-f]{64}', pin) is not None,
         'INVALID_PIN')
    for part in [path, *path.parents]:
        need(not part.is_symlink(), 'SOURCE_SYMLINK')
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and info.st_size <= 2 * 1024 * 1024,
         'SOURCE_TYPE_OR_SIZE')
    need(expected_size is None or info.st_size == expected_size, 'SOURCE_SIZE')
    with path.open('rb') as stream:
        raw = stream.read(2 * 1024 * 1024 + 1)
    need(len(raw) == info.st_size and hashlib.sha256(raw).hexdigest() == pin,
         'SOURCE_DIGEST')
    return raw

def load_json(path, pin):
    return json.loads(checked(path, pin))

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def numeric_headers(headers):
    selected = {}
    omitted = []
    for name in NUMERIC_HEADERS:
        values = headers.get_all(name, []) if headers is not None else []
        if len(values) == 1 and re.fullmatch(r'[0-9]{1,20}', values[0]) is not None:
            selected[name] = {'raw_decimal': values[0]}
        else:
            omitted.append(name)
    return selected, omitted

def observe(role, relative, token, opener):
    request = urllib.request.Request(
        'https://api.github.com/repos/' + REPOSITORY + '/' + relative,
        headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'}, method='GET')
    record = {'role': role, 'get_attempts': 1, 'http_status': None,
              'numeric_headers': {}, 'response_body_read_calls': 0,
              'redirects_followed': 0, 'automatic_retries': 0}
    try:
        with opener.open(request, timeout=60) as response:
            status = response.status
            need(type(status) is int and 100 <= status <= 599, 'HTTP_STATUS_TYPE')
            values, omitted = numeric_headers(response.headers)
        record.update({'http_status': status, 'transport': 'HTTP_RESPONSE',
                       'numeric_headers': values, 'headers_absent_or_rejected': omitted})
    except urllib.error.HTTPError as error:
        try:
            status = error.code
            need(type(status) is int and 100 <= status <= 599, 'HTTP_STATUS_TYPE')
            values, omitted = numeric_headers(error.headers)
            record.update({'http_status': status, 'transport': 'HTTP_ERROR_RESPONSE',
                           'numeric_headers': values, 'headers_absent_or_rejected': omitted})
        finally:
            error.close()
    except urllib.error.URLError:
        record['transport'] = 'URL_ERROR_WITHOUT_EXPORTED_DETAILS'
    except TimeoutError:
        record['transport'] = 'TIMEOUT_WITHOUT_EXPORTED_DETAILS'
    except OSError:
        record['transport'] = 'TRANSPORT_ERROR_WITHOUT_EXPORTED_DETAILS'
    except Exception:
        record['transport'] = 'LOCAL_PROBE_EXCEPTION_WITHOUT_EXPORTED_DETAILS'
    return record

def execute(package):
    need(sys.flags.optimize == 0 and not os.environ.get('PYTHONOPTIMIZE'),
         'NONOPTIMIZED_PYTHON_REQUIRED')
    env = os.environ
    need(env.get('GITHUB_ACTIONS') == 'true' and
         env.get('GITHUB_REPOSITORY') == REPOSITORY and
         env.get('GITHUB_EVENT_NAME') == 'push' and env.get('GITHUB_RUN_ATTEMPT') == '1',
         'FIRST_OWNED_PUSH_REQUIRED')
    workspace = Path(env['GITHUB_WORKSPACE']).resolve()
    expected = workspace / PACKAGE
    need(package == expected and package.resolve() == expected and not package.is_symlink(),
         'EXACT_CHECKOUT_PACKAGE_REQUIRED')
    plan = load_json(package / 'plan.json', PLAN_SHA)
    need(env.get('GITHUB_REF') == 'refs/heads/' + plan['branch'] and
         env.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + plan['workflow_path'] +
         '@refs/heads/' + plan['branch'], 'OWNED_BRANCH_WORKFLOW_REQUIRED')
    head, run_id = env.get('GITHUB_SHA', ''), env.get('GITHUB_RUN_ID', '')
    need(re.fullmatch('[0-9a-f]{40}', head) is not None and
         re.fullmatch('[1-9][0-9]{0,19}', run_id) is not None, 'ACTUAL_RUN_IDENTITY_REQUIRED')
    dispatch_path = package / 'dispatch.json'
    need(dispatch_path.is_file() and not dispatch_path.is_symlink(), 'BOUND_DISPATCH_REQUIRED')
    dispatch = json.loads(dispatch_path.read_bytes())
    need(dispatch['schema'] == plan['dispatch_schema'] and dispatch['mode'] == plan['dispatch_mode'] and
         dispatch['plan_sha256'] == PLAN_SHA and
         dispatch['original_source_commit'] == ORIGINAL_HEAD and
         type(dispatch['original_run_id']) is int and dispatch['original_run_id'] == ORIGINAL_RUN and
         re.fullmatch('[0-9a-f]{40}', dispatch['expected_parent']) is not None,
         'EXACT_DIAGNOSTIC_DISPATCH_REQUIRED')
    review = load_json(package / 'independent_execution_review.json',
                       dispatch['independent_review_sha256'])
    need(review['status'] == plan['required_review_status'] and
         review['reviewed_commit'] == dispatch['expected_parent'] and
         review['plan_sha256'] == PLAN_SHA and review['workflow_sha256'] == plan['workflow_sha256'] and
         review['original_failure_sha256'] == plan['original_failure_sha256'] and
         review['original_coordinator_sha256'] == plan['original_coordinator_sha256'] and
         type(review['maximum_get_attempts']) is int and review['maximum_get_attempts'] == 3 and
         type(review['response_body_read_calls']) is int and review['response_body_read_calls'] == 0,
         'EXACT_INDEPENDENT_REVIEW_REQUIRED')
    manifest = load_json(package / 'source_manifest.json', review['source_manifest_sha256'])
    need(manifest['schema'] == 'p196-joint-preflight-http-diagnostic-source-manifest-v1' and
         type(manifest['files']) is list and len(manifest['files']) == 11,
         'EXACT_SOURCE_MANIFEST_REQUIRED')
    expected_files = {
        'plan.json', 'probe_original_metadata.py', 'workflow.yml.draft',
        'history/original_failure.json', 'history/original_coordinator.py.txt',
        'history/original_stdout.txt', 'source_correspondence.json',
        'dispatch.unbound.json', 'review_request.json', 'source_checks.js', 'source_checks.json'}
    need({row['path'] for row in manifest['files']} == expected_files,
         'EXACT_SOURCE_FILE_SET_REQUIRED')
    for row in manifest['files']:
        checked(package / row['path'], row['sha256'], row['bytes'])
    checked(package / 'probe_original_metadata.py', review['script_sha256'])
    checked(workspace / plan['workflow_path'], plan['workflow_sha256'])
    failure = load_json(package / 'history/original_failure.json',
                        plan['original_failure_sha256'])
    checked(package / 'history/original_coordinator.py.txt', plan['original_coordinator_sha256'])
    checked(package / 'history/original_stdout.txt', plan['original_stdout_sha256'])
    need(failure['phase'] == 'SOURCE_AND_DISPATCH_PREFLIGHT' and failure['error_class'] == 'HTTPError',
         'EXACT_ORIGINAL_PREFLIGHT_FAILURE_REQUIRED')
    for key in ['target_source_compilations', 'metadata_freezer_invocations',
                'official_wrapper_invocations', 'old_import_compiles', 'old_proof_replays']:
        need(type(failure[key]) is int and failure[key] == 0, 'ORIGINAL_ZERO_TARGET_CALLS_REQUIRED')
    need(plan['roles'] == [{'role': role, 'relative': relative} for role, relative in ROLES] and
         plan['maximum_get_attempts'] == 3 and plan['get_attempts_per_role'] == 1 and
         plan['request_timeout_seconds'] == 60 and
         plan['allowed_numeric_headers'] == list(NUMERIC_HEADERS),
         'EXACT_THREE_ROLE_SCOPE_REQUIRED')
    token = env.get('GH_TOKEN')
    need(type(token) is str and bool(token), 'READ_TOKEN_REQUIRED')
    evidence = package / 'execution_evidence'
    need(not evidence.exists() and not evidence.is_symlink(), 'NEVER_REPEAT_THIS_DIAGNOSTIC')
    evidence.mkdir()
    with (evidence / 'started.json').open('x') as stream:
        json.dump({'status': 'METADATA_OBSERVATION_STARTED',
                   'source_commit': head, 'run_id': int(run_id), 'maximum_get_attempts': 3}, stream)
        stream.write('\n')
    emit({'kind': 'BEGIN', 'schema': 'p196-joint-original-three-role-http-observation-v1',
          'diagnostic_source_commit': head, 'diagnostic_run_id': int(run_id),
          'original_source_commit': ORIGINAL_HEAD, 'original_run_id': ORIGINAL_RUN,
          'maximum_get_attempts': 3, 'response_body_read_calls': 0,
          'historical_http_status_not_inferred': True})
    opener = urllib.request.build_opener(NoRedirect)
    records, attempted = [], set()
    for role, relative in ROLES:
        need(role not in attempted and len(attempted) < 3, 'ONCE_PER_ROLE_REQUIRED')
        attempted.add(role)
        record = observe(role, relative, token, opener)
        records.append(record)
        emit({'kind': 'ROLE_OBSERVATION', **record})
    receipt = {'kind': 'END', 'status': 'THREE_ORIGINAL_METADATA_ROLES_OBSERVED',
               'diagnostic_source_commit': head, 'diagnostic_run_id': int(run_id),
               'original_source_commit': ORIGINAL_HEAD, 'original_run_id': ORIGINAL_RUN,
               'records': records, 'get_attempts': len(attempted),
               'response_body_read_calls': 0, 'redirects_followed': 0,
               'automatic_retries': 0, 'restoration_calls': 0, 'metadata_freezer_calls': 0,
               'compiler_calls': 0, 'checker_calls': 0, 'proof_calls': 0,
               'artifact_calls': 0, 'git_writes': 0,
               'historical_http_status_not_inferred': True, 'proof_acceptance': False}
    with (evidence / 'receipt.json').open('x') as stream:
        json.dump(receipt, stream, indent=2)
        stream.write('\n')
    emit(receipt)

def main():
    try:
        parser = argparse.ArgumentParser()
        parser.add_argument('--package', type=Path, required=True)
        args = parser.parse_args()
        execute(args.package.absolute())
    except DiagnosticRefusal as error:
        label = error.args[0] if len(error.args) == 1 else 'FIXED_REFUSAL'
        if type(label) is not str or re.fullmatch('[A-Z_]{1,80}', label) is None:
            label = 'FIXED_REFUSAL'
        emit({'kind': 'REFUSED', 'status': 'DIAGNOSTIC_REFUSED_WITHOUT_RETRY',
              'fixed_label': label, 'no_automatic_retry': True, 'proof_acceptance': False})
        raise SystemExit(2)
    except BaseException:
        emit({'kind': 'INCOMPLETE', 'status': 'LOCAL_DIAGNOSTIC_INCOMPLETE',
              'error_details_exported': False, 'no_automatic_retry': True,
              'proof_acceptance': False})
        raise SystemExit(1)

if __name__ == '__main__':
    main()
