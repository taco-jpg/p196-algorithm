#!/usr/bin/env python3
"""Inspect authenticated K3 failure receipts and sources without executing retained code."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
EXACT = Path('/home/agent/f86_k3_repair1_actual_51717616201/original_byte_audit_0001/exact_members')
BOOT = EXACT / 'r64-k3-bootstrap'
EVIDENCE = EXACT / 'r64-k3-two-consumers-repair1/evidence'

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(path.read_text())

def need(value, message):
    if not value:
        raise RuntimeError(message)

def module_path(module, suffix):
    return module.replace('.', '/') + suffix

def main():
    pins = read(BOOT / 'gate_pins.json')
    need((BOOT / 'gate_pins.json').read_bytes() == (ROOT / 'activated/gate_pins.json').read_bytes(), 'Activated pins differ')
    need(sha(BOOT / 'gate_pins.json') == '811bcf55b5f5395400eb0f1feb36debaae63ae0a7ec82049f467633d23400acd', 'Wrong activated pin hash')
    for name, expected in pins['files'].items():
        need(sha(BOOT / name) == expected, 'Frozen input mismatch: ' + name)
    for name in ('WORKFLOW.yml', 'INDEPENDENT_CONTROL_REVIEW.json'):
        need((BOOT / name).read_bytes() == (ROOT / 'activated' / name).read_bytes(), 'Activated control mismatch: ' + name)
    run = read(EVIDENCE / 'run.json')
    need(run['source_commit'] == 'd2d1813ac0df4463f64330bf56e6bee464824c39', 'Wrong actual source')
    need(run['pins_sha256'] == sha(BOOT / 'gate_pins.json'), 'Wrong actual pin binding')
    need(run['status'] == 'failed' and run['targets'] == [], 'Unexpected final target status')
    need(run['native_processes_started'] == run['native_launch_attempts'] == len(run['stages']) == 1, 'Unexpected actual stage count')
    stage = run['stages'][0]
    need(stage['module'] == pins['targets'][0]['module'] and stage['stage'] == 'compile', 'Unexpected first stage')
    need(stage['returncode'] == 124 and stage['timeout'] is True and stage['status'] == 'failed', 'Unexpected first failure')
    log = EVIDENCE / stage['log']
    need(log.stat().st_size == 0 and sha(log) == stage['log_sha256'], 'Actual empty log binding differs')
    need(run['failure'] == 'Actual stage failure: K3NotNineHeadRefinement.compile', 'Wrong failure statement')
    need(stage['seconds'] >= 1200 and pins['limits'] == {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}, 'Resource binding differs')
    need(stage['command'][1:6] == ['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'], 'Compiler flags differ')
    need(run['version_probes'] == 0 and run['canonical_activation'] is False, 'Unexpected extra activity')
    old = read(BOOT / pins['closure']['file'])
    extra = read(BOOT / pins['additional_imports']['file'])
    old_intake = read(EVIDENCE / 'imports/intake.json')
    extra_intake = read(EVIDENCE / 'additional-inputs/intake.json')
    need(len(old['imports']) == 207 and len(extra['imports']) == 5, 'Authority counts differ')
    need(old_intake['status'] == extra_intake['status'] == 'passed', 'An intake did not pass')
    need(old_intake['native_commands_run'] == extra_intake['native_commands_run'] == 0, 'Old native work was recorded')
    need(extra_intake['original207_receipt_unchanged'] is True, 'Original intake preservation failed')
    need(sha(EVIDENCE / 'imports/intake.json') == run['intake_sha256'], 'Original intake hash differs')
    need(sha(EVIDENCE / 'additional-inputs/intake.json') == run['additional_intake_sha256'], 'Extra intake hash differs')
    all_rows = old['imports'] + extra['imports']
    expected_objects = {module_path(r['module'], '.olean'):r['object']['sha256'] for r in all_rows}
    need(len(expected_objects) == 212 and len(run['accepted_import_links']) == 212, 'Combined object scope differs')
    need(run['accepted_import_snapshot'] == old_intake['object_snapshot'], 'Original snapshot differs')
    need(run['additional_import_snapshot'] == extra_intake['snapshot'], 'Extra snapshot differs')
    need(run['accepted_import_snapshot'] | run['additional_import_snapshot'] == expected_objects, 'Original object authority differs')
    need({k:v['object_sha256'] for k,v in run['accepted_import_links'].items()} == expected_objects, 'Actual object-link hashes differ')
    for label, authority, intake in [('imports',old,old_intake),('additional-inputs',extra,extra_intake)]:
        actual = {r['module']:r for r in intake['modules']}
        need(len(actual) == len(authority['imports']), 'Repeated or missing intake module')
        for row in authority['imports']:
            name = row['module']; observation = actual[name]
            source = EVIDENCE / label / module_path(name, '.lean')
            need(sha(source) == row['source']['sha256'] == observation['source_sha256'], 'Source hash differs: ' + name)
            need(source.stat().st_size == row['source']['bytes'] == observation['source_bytes'], 'Source bytes differ: ' + name)
            need(row['object']['sha256'] == observation['object_sha256'] and row['object']['bytes'] == observation['object_bytes'], 'Object receipt differs: ' + name)
            need(row['imports'] == observation['imports'], 'Import list differs: ' + name)
            if label == 'imports':
                need(row['original_acceptance'] == observation['original_acceptance'], 'Original trace/key semantics changed: ' + name)
            else:
                need(row['replay_key'] == observation['original_replay_key'] and row['trace'] == observation['original_trace'], 'Extra trace/key semantics changed: ' + name)
    graph = {r['module']:[n for n in r['imports'] if n.startswith(tuple(old['project_prefixes']))] for r in all_rows}
    for target in pins['targets']:
        name = target['module']; graph[name] = target['source_imports']
        source = EXACT / 'r64-k3-two-consumers-repair1/lean' / module_path(name, '.lean')
        audit = EXACT / 'r64-k3-two-consumers-repair1/lean/Audits' / (name.split('.')[-1]+'.lean')
        need(sha(source) == target['source_sha256'] and source.read_bytes() == (BOOT / target['source_file']).read_bytes(), 'New source differs')
        need(sha(audit) == target['audit_sha256'] and audit.read_bytes() == (BOOT / target['audit_file']).read_bytes(), 'New audit source differs')
    need(graph == run['source_graph'] and len(graph) == 214, '214-node exact source graph differs')
    for check in (run['latest_postcheck'], run['failure_postcheck'], stage['postcheck']):
        need(check['status'] == 'passed' and check['accepted_import_count'] == check['actual_link_count'] == 212, 'Postcheck scope differs')
        need(check['new_object_hashes'] == {} and check['failures'] == [], 'Postcheck recorded changed/new objects')
    for check in (run['runtime_inventory_before_native'],run['failure_runtime_postcheck'],stage['postcheck']['runtime']):
        need(check['status'] == 'passed' and check['declared_records'] == 5145 and check['actual_entries'] == 5151 and check['declared_regular_files'] == 4672, 'Runtime inventory scope differs')
        need(check['expected_records_sha256'] == check['actual_records_sha256'] and check['missing'] == check['extra'] == check['changed'] == [], 'Runtime identity changed')
    byte_review = read(EXACT.parent / 'ORIGINAL_BYTE_REVIEW.json')
    need(byte_review['actual_exported_objects'] == [], 'Unexpected exported new object')
    original_keys_null = sum(r['original_acceptance'].get('replay_key') is None for r in old['imports'])
    original_traces_null = sum(r['original_acceptance'].get('trace_sha256') is None for r in old['imports'])
    result = {
        'schema':'p196-k3-actual-repair1-failure-review-v1',
        'status':'PASS_AUTHENTICATED_ACTUAL_FAILURE_NOT_ACCEPTANCE',
        'run_id':51717616201,'job_id':159876332300,'run_attempt':1,
        'source_commit':run['source_commit'],'artifact_id':17821769506,
        'original_artifact_sha256':byte_review['original']['sha256'],
        'original_artifact_bytes':byte_review['original']['bytes'],
        'inner_member_count':len(byte_review['inner_members']),
        'frozen_input_pins_checked':len(pins['files']),
        'first_failure':{'module':stage['module'],'stage':stage['stage'],'returncode':124,'timeout':True,'seconds':stage['seconds'],'log_bytes':0,'log_sha256':stage['log_sha256']},
        'actual_native_processes':1,'completed_targets':0,'new_objects':0,
        'official_replay_started':False,'imported_audit_started':False,'second_module_started':False,
        'old_source_bytes_independently_checked':212,'original207_objects_and_keys_match_authority':True,
        'extra5_objects_and_keys_match_authority':True,'source_graph_nodes':214,
        'original207_null_replay_keys_preserved':original_keys_null,
        'original207_null_trace_hashes_preserved':original_traces_null,
        'accepted_import_and_runtime_postchecks':'ACTUAL_RETAINED_RECEIPTS_PASSED',
        'new_source_and_audit_bytes_exact':True,
        'scope_limits':['The empty compiler output does not identify an internal theorem, line, or resource consumption profile.',
                        'Old raw object binaries and runtime binaries are intentionally absent from this evidence archive. Their actual before/after hashes are authenticated retained receipts matched against the unchanged source authority, not a new local hash of missing binaries.',
                        'No completed theorem, 2/2 acceptance, or downstream predecessor activation follows from this failed repair1 attempt.'],
        'proof_or_retained_code_executed_by_review':False,
        'original_archive_acquisitions':1,
        'run_receipt':{'bytes':(EVIDENCE/'run.json').stat().st_size,'sha256':sha(EVIDENCE/'run.json')},
        'controller_log':{'bytes':(EXACT/'r64-k3-two-consumers-repair1-controller.log').stat().st_size,'sha256':sha(EXACT/'r64-k3-two-consumers-repair1-controller.log')},
        'library_readback':read(ROOT/'LIBRARY_READBACK.json')
    }
    out=ROOT/'INDEPENDENT_ACTUAL_FAILURE_REVIEW.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'sha256':sha(out),'bytes':out.stat().st_size,'frozen_inputs':len(pins['files']),'old_sources_checked':212,'source_graph_nodes':214,'original_null_keys':original_keys_null,'original_null_traces':original_traces_null}))

if __name__ == '__main__':
    main()
