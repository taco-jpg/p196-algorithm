from pathlib import Path
import ast, copy, hashlib, json, shutil

HERE = Path(__file__).resolve().parent
BASE = Path('/home/agent/uniform_six_r92_handoff_repair_0001/retry_gate')
OUT = HERE / 'packet'
INPUTS = HERE / 'inputs'
SOURCE = Path('/workspace/scratch/cap-middle-future-scalar-repair-0002/packet')
BASE_COMMIT = '5d30f4d7dba96fd78d3503aaa46517cead258865'
SOURCE_COMMIT = 'fd85cae74af3213bac48facd8d774a18b9191a06'
SOURCE_ROOT = 'research/checkpoints/f86-middle-support-future-scalar-isolation-repair-20261225'
SOURCE_READBACK = 'ec1e5fa38157c75c7c85c4db9e4e7d817207cefd'
ISSUANCE_COMMIT = 'ef1838b6c8d10438543d645a66da56b2763c108b'
FAILURE_COMMIT = '5935cec9f2654bfc6739e278cff18c0b812541a6'
OLD_STEM = 'f86-middle-eleven-twelve-through-seventeen-r92-custody-native'
NEW_STEM = 'f86-middle-scalar-isolation-through-seventeen-r98-native'

def fp(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(), 'mode': '100644'}

def readj(path):
    return json.loads(path.read_bytes())

def put(name, raw):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw if isinstance(raw, bytes) else raw.encode())

def js(name, value):
    put(name, json.dumps(value, ensure_ascii=False, indent=2) + '\n')

def archive(name):
    put('history/r92_gate/' + name, (BASE / name).read_bytes())

def replace_one(text, before, after, name, ops):
    assert text.count(before) == 1, (name, 'before is not unique')
    assert before != after, name
    result = text.replace(before, after)
    assert result.count(after) == 1, (name, 'after is not unique')
    ops.append({'name': name, 'before': before, 'after': after, 'count': 1})
    return result

def assignment(text, key, value, ops):
    node = next(n for n in ast.parse(text).body if isinstance(n, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == key for t in n.targets))
    return replace_one(text, ast.get_source_segment(text, node), key + ' = ' + repr(value), key, ops)

def main():
    issue = readj(INPUTS / 'PREPARATION_ISSUANCE.json')
    zero = readj(INPUTS / 'ZERO_CURRENT_ORIGINAL_LEDGER.json')
    claim = issue['task']
    assert zero['task'] == claim and claim['fence'] == 1
    review_descriptor = readj(INPUTS / 'MIDDLE_CURRENT_SOURCE_REVIEW_DESCRIPTOR.json')
    review_raw = (INPUTS / 'MIDDLE_CURRENT_SOURCE_REVIEW.json').read_bytes()
    review = json.loads(review_raw)
    assert fp(review_raw) == {k: review_descriptor[k] for k in fp(review_raw)}
    assert review['candidate']['commit'] == SOURCE_COMMIT
    assert review['status'] == 'PASS_UNCOMPILED' and review['compiled'] is False
    assert review['native_acceptance'] is False and review['new_object'] is None
    assert 'control_approval' not in review
    source_name = 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt'
    source_raw = (SOURCE / source_name).read_bytes()
    audit_raw = (SOURCE / 'draft/FullTypeAudit.lean.txt').read_bytes()
    assert fp(source_raw)['sha256'] == 'dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20'
    assert audit_raw == (BASE / 'targets/middle/FullTypeAudit.lean.txt').read_bytes()
    for role, raw in [('source', source_raw), ('audit', audit_raw)]:
        assert all(review[role][k] == v for k, v in fp(raw).items())
    OUT.mkdir(exist_ok=True)
    shutil.copytree(BASE, OUT, dirs_exist_ok=True)
    changed_config = ['TARGETS.json', 'ENDPOINTS.json', 'TARGET_ORIGINS.json', 'SOURCE_CURRENT_BINDINGS.json',
                      'ACTUAL_NATIVE_CLAIM.json', 'CURRENT_PROJECTION_CONTRACT.json', 'CONTROLLER_COMPOSITION.json',
                      'WORKFLOW_DELTA.json', 'CONTROL_REVIEW_REQUIREMENTS.json', 'FINALIZATION_CONTRACT.json',
                      'CURRENT_SCOPE_AND_PROVENANCE.json', 'ORIGINAL_ACQUISITION_LEDGER.json',
                      'ORIGINAL_INPUT_API_CONTRACT.json', 'README.json', 'BODY_BINDINGS.json', 'gate_pins.json']
    for name in changed_config + ['run_gate.py', 'WORKFLOW.yml', 'targets/middle/Source.lean.txt',
                                  'authority/middle/INDEPENDENT_SOURCE_REVIEW.json']:
        archive(name)
    put('issuance/PREPARATION_ISSUANCE.json', (INPUTS / 'PREPARATION_ISSUANCE.json').read_bytes())
    put('issuance/ZERO_CURRENT_ORIGINAL_LEDGER.json', (INPUTS / 'ZERO_CURRENT_ORIGINAL_LEDGER.json').read_bytes())
    for name in ['BOUND_AUTHORITY.json', 'CURRENT_ORIGINAL_LEDGER.json', 'FAILURE_SUMMARY.json']:
        put('history/r92_failure/' + name, (INPUTS / 'r92_failure' / name).read_bytes())
    for name in ['EXACT_PRIVATE_PROOF_DELTA.json', 'PUBLIC_TYPES.json', 'SOURCE_SCOPE.json',
                 'COMPONENT_TO_SOURCE_BINDING.json', 'FAILURE_AND_COST_SCOPE.json']:
        put('source_repair/' + name, (SOURCE / name).read_bytes())
    put('source_repair/SOURCE_READBACK.json', Path('/workspace/scratch/cap-middle-future-scalar-repair-0002/readback/SOURCE_READBACK.json').read_bytes())
    put('targets/middle/Source.lean.txt', source_raw)
    put('authority/middle/INDEPENDENT_SOURCE_REVIEW.json', review_raw)
    js('authority/middle/CURRENT_REVIEW_LOCATOR.json', review_descriptor)

    targets = readj(BASE / 'TARGETS.json')
    targets['targets'][0]['source_bytes'] = len(source_raw)
    targets['targets'][0]['source_sha256'] = fp(source_raw)['sha256']
    js('TARGETS.json', targets)
    endpoints = readj(BASE / 'ENDPOINTS.json')
    ep = endpoints['endpoints'][0]
    assert ep['complete_source_type'] == review['complete_source_type'] == review['full_type']
    assert ep['complete_literal_audit_type'] == review['complete_literal_audit_type'] == review['full_literal_type']
    old_telescope = ep['public_telescope']
    old_text = old_telescope['text'] if isinstance(old_telescope, dict) else old_telescope
    new_telescope = review['public_telescope']
    new_text = new_telescope['text'] if isinstance(new_telescope, dict) else new_telescope
    assert old_text == new_text
    ep['public_telescope'] = new_telescope
    ep['review_endpoint'] = review['endpoint']
    js('ENDPOINTS.json', endpoints)
    bindings = readj(BASE / 'SOURCE_CURRENT_BINDINGS.json')
    authority = bindings['source_authorities'][0]
    authority.update(candidate=review['candidate'], source=review['source'], audit=review['audit'],
                     status=review['status'], compiled=False, expected_native_acceptance=False,
                     public_telescope=new_telescope, review_endpoint=review['endpoint'],
                     review_source_scope=review['exact_source_scope'])
    authority['genuine_review'] = {'commit': review_descriptor['commit'],
                                  'file': 'authority/middle/INDEPENDENT_SOURCE_REVIEW.json', **fp(review_raw)}
    bindings['qualification'] += ' Current Middle uses the independently reviewed fd85 private-body repair; its old db6e review and null acceptance field remain exact under history/r92_gate. Five other authorities remain unchanged.'
    js('SOURCE_CURRENT_BINDINGS.json', bindings)
    origins = readj(BASE / 'TARGET_ORIGINS.json')
    origins[0] = {k: authority[k] for k in origins[0]}
    js('TARGET_ORIGINS.json', origins)
    js('ACTUAL_NATIVE_CLAIM.json', claim)

    controller_before = (BASE / 'run_gate.py').read_text()
    controller = controller_before
    ops = []
    for key, value in [('TASK', claim['taskId']), ('BRANCH', issue['branch']), ('WORKFLOW_PATH', issue['workflow_path']),
                       ('EXACT_CLAIM', claim), ('EXACT_TARGETS', targets['targets']),
                       ('EXACT_AUTHORITIES', bindings['source_authorities'])]:
        controller = assignment(controller, key, value, ops)
    back = controller
    for op in reversed(ops):
        assert back.count(op['after']) == 1
        back = back.replace(op['after'], op['before'])
    assert back == controller_before
    put('run_gate.py', controller)
    js('CONTROLLER_COMPOSITION.json', {'schema': 1, 'baseline': {'commit': BASE_COMMIT,
       'file': 'history/r92_gate/run_gate.py', **fp(controller_before.encode())}, 'current': fp(controller.encode()),
       'operations': ops, 'inverse_exact': True, 'all_function_bodies_unchanged': True,
       'native_unit_unchanged': True, 'prior_actual_R92_custody_correction_unchanged': True,
       'historical_composition': 'history/r92_gate/CONTROLLER_COMPOSITION.json'})
    wf_before = (BASE / 'WORKFLOW.yml').read_text()
    wf = wf_before
    wf_ops = []
    assert wf.count(OLD_STEM) == 7 and NEW_STEM not in wf
    wf = wf.replace(OLD_STEM, NEW_STEM)
    wf_ops.append({'name': 'distinct_route', 'before': OLD_STEM, 'after': NEW_STEM, 'count': 7})
    old_pair = repr({'bytes': 104128, 'sha256': '27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57'})
    new_pair = repr({'bytes': len(source_raw), 'sha256': fp(source_raw)['sha256']})
    wf = replace_one(wf, old_pair, new_pair, 'Middle_source_projection_pair', wf_ops)
    back = wf
    for op in reversed(wf_ops):
        assert back.count(op['after']) == op['count']
        back = back.replace(op['after'], op['before'])
    assert back == wf_before
    put('WORKFLOW.yml', wf)
    js('WORKFLOW_DELTA.json', {'schema': 1, 'baseline': {'commit': BASE_COMMIT,
       'file': 'history/r92_gate/WORKFLOW.yml', **fp(wf_before.encode())}, 'current': fp(wf.encode()),
       'operations': wf_ops, 'inverse_exact': True, 'runtime_hydration_unchanged': True,
       'native_limits_unchanged': True, 'archive_algorithm_and_39_paths_unchanged': True,
       'historical_delta': 'history/r92_gate/WORKFLOW_DELTA.json'})
    projection = readj(BASE / 'CURRENT_PROJECTION_CONTRACT.json')
    old_matches = [name for name, v in projection['text_targets'].items() if v == ast.literal_eval(old_pair)]
    assert len(old_matches) == 1
    projection['text_targets'][old_matches[0]] = ast.literal_eval(new_pair)
    js('CURRENT_PROJECTION_CONTRACT.json', projection)

    req = readj(BASE / 'CONTROL_REVIEW_REQUIREMENTS.json')
    req['native_task'] = claim
    req['reviewer'] = 'Root64 independent current source/control/context review; prior original and activation ownership disclosed.'
    req['author'] = 'Cap current private-body source repair and bounded R98 bindings; previous R92 independent control role disclosed.'
    req['current_review_scope'] += ['one reviewed private Middle body and all six target/authority/projection joins',
       'distinct R98 task/route, unchanged actual R92 custody argument shape and separate two closed attempts']
    js('CONTROL_REVIEW_REQUIREMENTS.json', req)
    final = readj(BASE / 'FINALIZATION_CONTRACT.json')
    final.update(route=issue['branch'], workflow_path=issue['workflow_path'], native_task=claim['taskId'], native_fence=claim['fence'])
    js('FINALIZATION_CONTRACT.json', final)
    old_failure = readj(INPUTS / 'r92_failure/CURRENT_ORIGINAL_LEDGER.json')
    scope = readj(BASE / 'CURRENT_SCOPE_AND_PROVENANCE.json')
    scope.update(native_issuance_commit=ISSUANCE_COMMIT, frozen_claim=claim, source_edits=1,
                 previous_failed_attempt=readj(INPUTS / 'r92_failure/BOUND_AUTHORITY.json')['identity'],
                 current_repair=SOURCE_COMMIT, current_repair_readback=SOURCE_READBACK,
                 current_Middle_review=review_descriptor['commit'], current_full_module_compiled=False)
    scope['schema_qualifications'] = [x for x in scope['schema_qualifications'] if not x.startswith('Middle genuine')]
    scope['schema_qualifications'] += ['Historical Middle native_acceptance:null stays archived; current reviewed Middle is false.',
       'The isolated scalar object is checked evidence only, not a compiled full target or accepted dependency.',
       'The prior Middle OOM had no declaration or tactic locator; no measured full-module improvement is claimed.']
    scope['closed_original_ledger'] = {'commit': FAILURE_COMMIT, 'file': 'history/r92_failure/CURRENT_ORIGINAL_LEDGER.json', **fp((INPUTS / 'r92_failure/CURRENT_ORIGINAL_LEDGER.json').read_bytes())}
    js('CURRENT_SCOPE_AND_PROVENANCE.json', scope)
    ledger = copy.deepcopy(zero)
    ledger.update(actual_head=None, actual_run=None, actual_job=None, new_objects=[],
                  prior_history='All prior original slots remain closed; no requests or successful verifier calls in this attempt.',
                  closed_previous_attempt=old_failure)
    js('ORIGINAL_ACQUISITION_LEDGER.json', ledger)
    api = readj(BASE / 'ORIGINAL_INPUT_API_CONTRACT.json')
    api['closed_previous_attempt'] = old_failure
    api['current_source_repair'] = {'commit': SOURCE_COMMIT, 'readback': SOURCE_READBACK, 'genuine_review': review_descriptor['commit'],
                                    'source': fp(source_raw), 'audit_unchanged': True, 'all_five_other_targets_unchanged': True}
    js('ORIGINAL_INPUT_API_CONTRACT.json', api)
    readme = readj(BASE / 'README.json')
    readme['purpose'] = 'Disabled R98 private Middle scalar repair over63 accepted objects, six complete endpoints and18 unchanged strict native stages.'
    readme['start_here'] = ['CURRENT_SCALAR_ISOLATION_AMENDMENT.json', 'CONTROLLER_COMPOSITION.json', 'WORKFLOW_DELTA.json',
                          'CURRENT_SCOPE_AND_PROVENANCE.json', 'CONTROL_REVIEW_REQUIREMENTS.json', 'FINALIZATION_CONTRACT.json', 'ORIGINAL_INPUT_API_CONTRACT.json']
    js('README.json', readme)
    js('CURRENT_SCALAR_ISOLATION_AMENDMENT.json', {'schema': 1, 'status': 'DISABLED_PENDING_GENUINE_CURRENT_CONTROLS_AND_ROOT_ACTIVATION',
       'baseline_disabled': BASE_COMMIT, 'failed_active': issue['prior_closed_head'], 'failed_original': FAILURE_COMMIT,
       'source_repair': SOURCE_COMMIT, 'source_readback': SOURCE_READBACK, 'genuine_source_review': review_descriptor,
       'issuance_commit': ISSUANCE_COMMIT, 'claim': claim, 'scope': scope['scope'], 'limits': req['required_limits'],
       'all_five_other_targets_and_six_audits_unchanged': True, 'accepted63_unchanged': True,
       'runtime_helpers_native3921_and_original_verifier19311_unchanged': True,
       'historical_author_reports': ['AUTHOR_DATA_CHECKS.json', 'CURRENT_RETRY_DATA_CHECKS.json', 'repair/R92_CALL_ARGUMENT_DATA_CHECKS.json'],
       'current_author_report': 'R98_CURRENT_DATA_CHECKS.json', 'current_source_validator': 'The unchanged validate_sources function consumes current EXACT_AUTHORITIES and SOURCE_CURRENT_BINDINGS with the new genuine Middle receipt.',
       'current_original_counts': {'artifact': 0, 'job_log': 0, 'compact_decoder': 0, 'verifier': 0, 'native': 0},
       'activation': False, 'current_new_objects': [], 'current_native_result': None,
       'current_review_schema_qualification': 'The genuine Root source receipt has no control_approval field. Its compiled/native_acceptance fields are false and new_object is null. Current controls remain independently pending; no absent field is invented.',
       'source_measurement_qualification': 'Checked isolated scalar only; actual whole Middle OOM hotspot is unknown and full target remains uncompiled.'})
    config_names = [n for n in changed_config if n not in ('BODY_BINDINGS.json', 'gate_pins.json')]
    js('R98_CONFIG_DELTA.json', {'schema': 1, 'baseline_commit': BASE_COMMIT,
       'files': {n: {'before_file': 'history/r92_gate/' + n, 'before': fp((BASE / n).read_bytes()), 'after': fp((OUT / n).read_bytes())} for n in config_names},
       'derived_maps': ['BODY_BINDINGS.json', 'gate_pins.json'],
       'inverse_method': 'Use the exact archived body for each changed configuration; controller/workflow have complete literal inverses. All other baseline bodies remain exact or have explicit source/review replacements.'})
    put('BUILD_R98_GATE.py', Path(__file__).read_bytes())
    print(json.dumps({'controller': fp(controller.encode()), 'workflow': fp(wf.encode()), 'source': fp(source_raw),
                      'controller_operations': len(ops), 'workflow_operation_groups': len(wf_ops), 'status': 'DISABLED_UNSEALED_MAPS'}, indent=2))

if __name__ == '__main__':
    main()
