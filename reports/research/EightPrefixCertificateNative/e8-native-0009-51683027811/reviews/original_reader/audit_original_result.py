#!/usr/bin/env python3
"""Read original native9 evidence only; never import or invoke a proof/intake tool."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import traceback

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = ROOT / 'tooling/native9_result_audit_v1'
GATE = ROOT / 'recovery/hosted_native9_51683027811/original_output/history/e8-native-0009-51683027811'
ORIGINAL = '/home/runner/work/_temp/e8-hosted-native9/history/e8-native-0009-51683027811'
RUNTIME = '/home/runner/work/_temp/e8-hosted-native9/runtime'
EXPECTED_SHA = '79c29c5843c0589b161166e27f04709452bddd1e4408c0fec2e481de020b2aae'
ACTUAL_BINDINGS_SCHEMA = 'e8-native9-original-artifact-audit-bindings-v1'
PINS = {
 'gate_controller.py': 'b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5',
 'gate_utility.py': '3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9',
 'intake_source.py': 'b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
checked_files = {}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def safe_rel(rel):
    q = PurePosixPath(rel)
    assert not q.is_absolute() and '..' not in q.parts and str(q) == rel
    p = GATE / rel
    assert p.is_file() and not p.is_symlink(), rel
    assert p.resolve().is_relative_to(GATE.resolve()), rel
    return p

def raw(rel, expected=None):
    b = safe_rel(rel).read_bytes()
    h = sha(b)
    if expected is not None:
        assert h == expected, (rel, h, expected)
    checked_files[rel] = {'sha256': h, 'bytes': len(b)}
    return b

def manifest_read(rel, expected=None):
    assert rel in manifest, rel
    if expected is not None:
        assert manifest[rel] == expected, (rel, manifest[rel], expected)
    return raw(rel, manifest[rel])

def absolute_rel(path):
    assert path.startswith(ORIGINAL + '/'), path
    return path[len(ORIGINAL) + 1:]

def axiom_inventory(text):
    assert not re.search(r'\b(?:sorryAx|warning:|error:|panic|uncaught exception)\b', text), text
    found = {}
    for name, entries in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, flags=re.S):
        assert name not in found
        values = [v.strip() for v in entries.split(',') if v.strip()]
        assert len(values) == len(set(values)) and set(values) <= ALLOWED
        found[name] = values
    for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
        assert name not in found
        found[name] = []
    return found

def ranges_from_modules(modules, prefix):
    out = []
    for module in modules:
        match = re.fullmatch(re.escape(prefix) + r'Source(\d{6})Count(\d{6})', module)
        if match:
            start, count = map(int, match.groups())
            assert count > 0
            out.append({'module': module, 'start': start, 'count': count, 'end': start + count})
    return sorted(out, key=lambda row: row['start'])

def disjoint(rows, limit):
    rows = sorted(rows, key=lambda row: row['start'])
    assert all(0 <= row['start'] < row['end'] <= limit for row in rows)
    assert all(a['end'] <= b['start'] for a, b in zip(rows, rows[1:]))
    return sum(row['count'] for row in rows)

def main():
    global manifest
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--actual-bindings', required=True)
    parser.add_argument('--actual-bindings-sha256', required=True)
    args = parser.parse_args()
    binding_path = Path(args.actual_bindings).absolute()
    assert binding_path == binding_path.resolve() and binding_path.is_file() and not binding_path.is_symlink()
    binding_bytes = binding_path.read_bytes()
    assert re.fullmatch('[0-9a-f]{64}', args.actual_bindings_sha256)
    assert sha(binding_bytes) == args.actual_bindings_sha256
    actual = json.loads(binding_bytes)
    assert actual['schema'] == ACTUAL_BINDINGS_SCHEMA
    assert actual['status'] == 'ORIGINAL_ARTIFACT_RECOVERED'
    assert (actual['run_id'],actual['job_id'],actual['run_attempt']) == (51683027811,159762819859,1)
    assert actual['workflow_source_commit'] == 'f656df641a3ac774213c07ae742d928c9f52dd0b'
    assert actual['gate_directory'] == str(GATE)
    for name in ['master_sha256','gate_manifest_sha256','original_artifact_sha256']:
        assert re.fullmatch('[0-9a-f]{64}', actual[name])
    for name in ['gate_manifest_entries','original_artifact_id','original_artifact_bytes']:
        assert type(actual[name]) is int and actual[name] > 0
    MASTER_SHA, MANIFEST_SHA = actual['master_sha256'], actual['gate_manifest_sha256']
    eb = (OUT / 'EXPECTED_BINDINGS.json').read_bytes()
    assert sha(eb) == EXPECTED_SHA
    expected = json.loads(eb)
    manifest_bytes = raw('artifact_files.json', MANIFEST_SHA)
    manifest = json.loads(manifest_bytes)
    assert isinstance(manifest, dict) and len(manifest) == actual['gate_manifest_entries']
    assert all(isinstance(k, str) and re.fullmatch('[0-9a-f]{64}', v) for k,v in manifest.items())
    master = json.loads(manifest_read('execution.json', MASTER_SHA))
    plan = json.loads(manifest_read('source_pins.json', expected['source_plan_sha256']))
    context_bytes = manifest_read('native_context.json', master['native_context_sha256'])
    context = json.loads(context_bytes)
    summary = json.loads(manifest_read('target_summary.json'))
    for rel, pin in PINS.items():
        manifest_read(rel, pin)
    input_pins = expected['actual_original_input']
    input_plan = json.loads(manifest_read('accepted_input_source_pins.json', input_pins['source_plan_sha256']))
    input_receipt = json.loads(manifest_read('accepted_input_intake_receipt.json', input_pins['intake_receipt_sha256']))
    inputs = json.loads(manifest_read('accepted_input_modules.json', input_pins['modules_sha256']))
    assert len(inputs) == 316 and master['verified_import_bindings'] == inputs
    assert master['native_input_contract'] == plan['native_input'] == input_pins
    assert master['input_source_plan_sha256'] == input_pins['source_plan_sha256']
    assert master['input_intake_receipt_sha256'] == input_pins['intake_receipt_sha256']
    assert master['reused_source_object_pairs'] == summary['reused_source_object_pairs'] == 316
    assert master['schema'] == 'e8-native-prefix-certificate-gate-v1'
    assert master['execution_mode'] == plan['execution_mode'] == context['execution_mode'] == 'native'
    assert master['native_run_id'] == context['native_run_id'] == 'e8-native-0009-51683027811'
    assert master['native_context'] == context
    for field in ['source_commit', 'source_tree', 'source_plan_sha256']:
        assert master[field] == context[field] == expected[field]
    assert context['controller_sha256'] == PINS['gate_controller.py']
    assert context['source_bundle_base_commit'] == 'd788998ed6ac44d7ec5c3549ab48990e47ec417d'
    assert context['source_bundle_sha256'] == 'fe50601d56921a787f3fba7d60131cdd502cf57b4adb58e6cfbb848676f57cdd'
    if master.get('status') != 'passed' or master.get('proof_gate_status') != 'passed':
        # Preserve a terminal nonpass observation; this path grants no acceptance.
        # Detailed partial-prefix acceptance remains the original intake's task.
        observed = {'schema':'e8-native9-original-nonpass-observation-v1',
            'status':'NONPASS_OBSERVED_REQUIRES_SEPARATE_EVIDENCE_REVIEW',
            'actual_artifact_binding':actual,'master_sha256':MASTER_SHA,
            'manifest_sha256':MANIFEST_SHA,'original_terminal_status':master.get('status'),
            'proof_gate_status':master.get('proof_gate_status'),
            'completed_targets_reported_only':master.get('completed_targets'),
            'original_target_summary':summary,'acceptance_inferred_by_reader':False,
            'eligible_next_intake_count':None,'compiler_checker_or_intake_invoked':False}
        dest=OUT/'ORIGINAL_NONPASS_OBSERVATION.json'
        assert not dest.exists()
        dest.write_bytes((json.dumps(observed,indent=2,ensure_ascii=False)+'\n').encode())
        raise RuntimeError('Original native9 gate was not passed; no success audit issued')
    assert master['status'] == master['proof_gate_status'] == summary['status'] == summary['proof_gate_status'] == 'passed'
    for flag in ['existing_pairs_compilation', 'existing_pairs_replay', 'graph_query_invoked', 'normalization_export_invoked']:
        assert master[flag] is False
    assert master['source_and_object_inputs_unchanged'] is True
    assert master['p196_status'] == 'UNDECIDED'
    assert master['native_rank_outcome'] == 'UNKNOWN_SEPARATE_ATTEMPT'
    assert master['compiler_sha256'] == plan['runtime']['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert master['checker_sha256'] == plan['runtime']['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert master['checker_commit'] == plan['runtime']['checker_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert master['checker_tree'] == '2153faeae5e2e0fd2a8bc04bde47f0c81174dc20'
    assert plan['runner_sha256'] == PINS['gate_controller.py']
    assert plan['intake_sha256'] == PINS['intake_source.py']
    assert plan['utility_sha256'] == PINS['gate_utility.py']
    order = [x['module'] for x in expected['targets']]
    assert plan['target_order'] == master['completed_targets'] == order
    assert set(master['targets']) == set(master['new_source_bindings']) == set(plan['modules']) == set(order)
    assert len(order) == len(set(order)) == len(summary['targets']) == 200
    assert not set(order).intersection(inputs)
    assert summary['blocked_targets'] == []
    assert len(master['actions']) == 600
    assert master['new_endpoint_count'] == 200 and master['restored_endpoint_count'] == 0
    assert master['literal_data_targets'] == master['restoration_only_targets'] == []
    assert master['new_mathematical_modules_accepted'] == order
    assert master['restoration_modules_accepted'] == master['literal_data_modules_accepted'] == []
    prior_objects = {}
    results = []
    action_index = 0
    compiler = RUNTIME + '/lean-4.19.0-linux/bin/lean'
    checker = RUNTIME + '/bin/lean4checker'
    for i, exp in enumerate(expected['targets']):
        module = exp['module']
        pb = plan['modules'][module]
        assert pb == master['new_source_bindings'][module]
        assert pb['sha256'] == exp['source_sha256'] and pb['bytes'] == exp['source_bytes']
        assert pb['imports'] == exp['imports'] and pb['endpoints'] == exp['endpoints']
        assert pb['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE' and pb['new_mathematical_credit'] is True
        target_rel = f'target-{i}.json'
        target_bytes = manifest_read(target_rel)
        target = json.loads(target_bytes)
        assert target == master['targets'][module]
        assert target['module'] == module and target['status'] == 'passed' and target['stage'] == 'complete'
        assert target['endpoints'] == exp['endpoints']
        assert target['completed_predecessors'] == order[:i] and target['predecessor_objects'] == prior_objects
        assert target['source_sha256'] == exp['source_sha256']
        source_rel = 'payload/sources/' + module.replace('.', '/') + '.lean'
        object_rel = 'payload/lib/' + module.replace('.', '/') + '.olean'
        assert absolute_rel(target['source']) == source_rel
        assert absolute_rel(target['object']) == object_rel
        source_bytes = manifest_read(source_rel, exp['source_sha256'])
        object_bytes = manifest_read(object_rel, target['object_sha256'])
        assert len(source_bytes) == exp['source_bytes'] and len(object_bytes) > 0
        source = source_bytes.decode('utf-8')
        assert re.findall(r'^import ([A-Za-z0-9_.]+)$', source, flags=re.M) == exp['imports']
        assert all(name in inputs or name in prior_objects for name in exp['imports'])
        assert '#print axioms valid' in source
        assert re.findall(r'^namespace (\S+)$', source, flags=re.M) == [exp['endpoints'][0].rsplit('.',1)[0]]
        for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 12000000','set_option maxRecDepth 1000']:
            assert opt in source
        start, count = exp['range']['start'], exp['range']['count']
        assert pb['range'] == exp['range'] and pb['private_intervals'] == exp['private_intervals']
        assert exp['range']['depth'] == 2 and exp['range']['kind'] == 'source'
        assert re.search(rf'theorem valid\s*:\s*ValidRange NeutralNineCap\.EightBulkDepthTwoProduction\.sourceCheck {start} {count}\s*:=', source)
        private = exp['private_intervals']
        assert 1 <= len(private) <= 4 and count <= 1024
        cursor = start
        for part in private:
            assert part['start'] == cursor and 0 < part['count'] <= 256
            cursor += part['count']
        assert cursor == start + count
        printed_checks = [(int(a),int(b)) for a,b in re.findall(
            r'rangeCheck sourceCheck (\d+) (\d+)=true', source)]
        assert printed_checks == [(x['start'],x['count']) for x in private]
        assert source.count('decide +kernel') == len(private)
        for flag in ['source_unchanged','object_unchanged','strict_object_and_replayed_object_identical','object_unchanged_after_replay']:
            assert target[flag] is True
        audit_rel = f'AuditTarget{i}.lean'
        audit_text = manifest_read(audit_rel, target['audit_source_sha256']).decode('utf-8')
        assert audit_text == f'import {module}\n' + ''.join(f'#print axioms {ep}\n' for ep in exp['endpoints'])
        stage_details = {}
        for field, stem in [('build','strict-build'),('replay','official-same-object-replay'),('endpoint_audit','audit-imported-endpoints')]:
            stage = target[field]
            assert stage == master['actions'][action_index]
            action_index += 1
            assert stage == json.loads(manifest_read(f'{stem}-{i}.json'))
            assert stage['name'] == f'{stem}-{i}'
            assert stage['status'] == 'passed' and stage['exit_code'] == 0 and stage['wall_timeout'] is False
            assert stage['cpu_affinity'] == [0]
            assert stage['cpu_limit_seconds'] == 1200 and stage['wall_limit_seconds'] == 1210
            assert stage['address_space_limit_bytes'] == 8589934592 and stage['LEAN_NUM_THREADS'] == '1'
            assert stage['LEAN_PATH'] == ORIGINAL + '/payload/lib'
            assert stage['cwd'] == ORIGINAL + '/payload/sources'
            assert 0 <= stage['seconds'] < 1210
            assert 0 <= stage['cpu_user_seconds'] + stage['cpu_system_seconds'] < 1200
            expected_command = ([compiler,'-j1','-DwarningAsError=true','-o',target['object'],target['source']] if field == 'build' else
                [checker,module] if field == 'replay' else [compiler,'-j1','-DwarningAsError=true',ORIGINAL + '/' + audit_rel])
            assert stage['command'] == expected_command
            assert absolute_rel(stage['log']) == f'{stem}-{i}.log'
            log_bytes = manifest_read(f'{stem}-{i}.log', stage['log_sha256'])
            log = log_bytes.decode('utf-8')
            if field == 'replay':
                assert log == ''
            else:
                observed = axiom_inventory(log)
                reported = target['build_axioms' if field == 'build' else 'axioms']
                assert observed == reported and set(observed) == set(exp['endpoints'])
                assert all(set(v) <= ALLOWED for v in observed.values())
            stage_details[field] = {k:stage[k] for k in ['name','status','exit_code','seconds','cpu_user_seconds','cpu_system_seconds','log_sha256','cpu_affinity','cpu_limit_seconds','wall_limit_seconds','address_space_limit_bytes','LEAN_NUM_THREADS']}
        assert target['build_axioms'] == target['axioms']
        row = summary['targets'][i]
        assert row['module'] == module and row['status'] == 'passed' and row['accepted'] is True
        assert row['source_sha256'] == exp['source_sha256'] and row['object_sha256'] == target['object_sha256']
        assert row['receipt_sha256'] == sha(target_bytes) and row['axioms'] == target['axioms']
        assert row['exits'] == {'build':0,'replay':0,'endpoint_audit':0} and row['printed_endpoint_count'] == 1
        prior_objects[module] = target['object_sha256']
        results.append({'index':i,'module':module,'range':exp['range'],'source_sha256':exp['source_sha256'],'source_bytes':len(source_bytes),
          'object_sha256':target['object_sha256'],'object_bytes':len(object_bytes),'receipt_sha256':sha(target_bytes),'receipt_bytes':len(target_bytes),
          'status':'ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS','endpoints':exp['endpoints'],'axioms':target['axioms'],
          'stages':stage_details,'predecessor_count':i,'source_object_unchanged':True})
    base2 = ranges_from_modules(inputs,'P196.NeutralNineCap.DepthTwoProduction.')
    new2 = ranges_from_modules(order,'P196.NeutralNineCap.DepthTwoProduction.')
    base3 = ranges_from_modules(inputs,'P196.NeutralNineCap.DepthChainProduction.Depth3.')
    new3 = ranges_from_modules(order,'P196.NeutralNineCap.DepthChainProduction.Depth3.')
    assert len(base2) == 77 and disjoint(base2,219488) == 17088
    assert len(new2) == 200 and disjoint(new2,219488) == 202400
    assert disjoint(base2+new2,219488) == 219488
    assert len(base3) == 3 and disjoint(base3,78964) == 576
    assert new3 == []
    assert sum(len(x['private_intervals']) for x in expected['targets']) == 793
    report = {
      'schema':'periodic-gluing-native9-original-evidence-audit-v1',
      'status':'PASS_ORIGINAL_200_TARGET_600_STAGE_EVIDENCE_AUDIT_NO_EXECUTION',
      'original_gate_directory':str(GATE),'expectations_sha256':EXPECTED_SHA,'master_sha256':MASTER_SHA,'gate_manifest_sha256':MANIFEST_SHA,
      'gate_manifest_entries':len(manifest),'actual_artifact_binding':actual,'actual_binding_sha256':args.actual_bindings_sha256,'source_commit':master['source_commit'],'source_tree':master['source_tree'],
      'source_plan_sha256':master['source_plan_sha256'],'native_context_sha256':master['native_context_sha256'],
      'native_run_id':master['native_run_id'],'original_input':input_pins,
      'actual_terminal_status':master['status'],'accepted_new_modules':200,'accepted_new_endpoints':200,'successful_stages':600,
      'failed_targets':[],'skipped_targets':[],'prior_input_pairs':316,'eligible_pairs_for_separate_root_intake':516,
      'next_intake_invoked_by_reviewer':False,'next_intake_success_not_inferred':True,
      'same_object_binding':'Each original receipt, exact object bytes, replay argv/LEAN_PATH, post-replay unchanged flags, imported endpoint audit and all earlier target object pins match.',
      'runtime_pins':{k:master[k] for k in ['compiler_sha256','checker_sha256','checker_commit','checker_tree']},
      'controller_source_pins':PINS,'axiom_policy':sorted(ALLOWED),
      'coverage':{'D2_domain_count':219488,'D2_prior_intervals':base2,'D2_prior_indices':17088,
        'D2_new_intervals':new2,'D2_new_indices':202400,'D2_accepted_distinct_intervals':277,
        'D2_accepted_distinct_indices':219488,'D2_remaining_indices':0,
        'D2_full_range_assembly_not_inferred':True,'D2_new_private_decisions':793,
        'D3_domain_count':78964,'D3_prior_intervals':base3,'D3_new_intervals':[],
        'D3_accepted_distinct_indices':576,'D3_remaining_indices':78388},
      'targets':results,'checked_file_count':len(checked_files),'checked_files':checked_files,
      'preserved_historical_status':{'native_rank_outcome':master['native_rank_outcome'],'historical_attempts':master['historical_attempts']},
      'limitations':['This audit reads original records and new-target bytes; it does not execute the compiler, checker, intake, predicates, or graphs.',
        'Inherited 316 object bytes and runtime binaries were not rescanned; their exact original metadata and frozen receipt hashes were checked.',
        'No complete D2/D3 range theorem, HeadRigid7 certificate, full returning-cap exclusion, or P196 verdict is asserted.',
        'Original whole-output archive safety/CRC is supplied by the independent recovery lane; this audit checks only original small metadata and all new target evidence.'],
      'reviewer_observations':['This source-prepared reader grants a full success audit only after all original200 receipts and600 stages pass every retained check. A nonpass observation grants no acceptance.'],
      'compiler_checker_intake_predicate_graph_or_download_invoked':False,
    }
    destination = OUT/'ORIGINAL_RESULT_AUDIT.json'
    assert not destination.exists(), destination
    b = (json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode()
    destination.write_bytes(b)
    print(json.dumps({'status':report['status'],'path':str(destination),'sha256':sha(b),'bytes':len(b),'checked_file_count':len(checked_files),
      'accepted_new_modules':200,'successful_stages':600,'D2_accepted_distinct_indices':219488,'D3_new_targets':0},indent=2))

if __name__ == '__main__':
    try:
        main()
    except Exception:
        failure = traceback.format_exc()
        path = OUT/'AUDIT_READER_FAILURE.txt'
        with path.open('a') as f:
            f.write(failure+'\n')
        raise
