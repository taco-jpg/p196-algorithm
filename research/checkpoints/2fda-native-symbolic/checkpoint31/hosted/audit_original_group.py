"""Read original hosted evidence and accept only complete strict triples. No proof execution."""
import argparse
import hashlib
import json
import pathlib
import re
import zipfile

PLANS = {
    'closing': '051dc8a737a23fdd2448e7e2cfa4e68fb1e5b5f7574446517305230486f600ad',
    'remainder': '730e16a46718e1320410a35ba689906be5a2edec9c6ad571d9f947020e1ebf4b',
    'corridor': '2209cb7fc8f04bc68fe45eae4b5576c812b76a8b4c365819ac857e478ac86b00',
    'splice': '5bbf084fa05a848770578b1569a0230548b2ea93dd7d0b14a1d18c0c80f69e1d',
    'twelve_one': '36ec6c074842e397303061d37df9ac24019c8ce669b1e224a9fa9363e7968a4b',
    'fourteen_one': '591d0aa966df08bf5e1e7f44ed6d0670d833bdc6347ac13a4b49e797e9d3d4d3',
}
BASE = '_temp/p196-hosted-registry-recovery01/'
RUN = '51715795281'
COMMIT = '52268e27ab7a70d970efbad8a7ef7d4b67b93fca'
REGISTRY = '675da3ec9111bdb5af73d5cc6c6c396f31959adc30e71e6c898afd74838fe537'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_once(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, ('Existing bytes differ', str(path))
    else:
        path.write_bytes(data)
        path.chmod(0o444)

def main():
    ap = argparse.ArgumentParser()
    for name in ['zip', 'group', 'artifact_sha256', 'artifact_id', 'library_file_id', 'out']:
        ap.add_argument('--' + name.replace('_', '-'), required=True)
    args = ap.parse_args()
    archive = pathlib.Path(args.zip)
    assert digest(archive.read_bytes()) == args.artifact_sha256
    out = pathlib.Path(args.out)
    root = BASE + 'outputs/hosted_registry_recovery01_' + args.group + '_attempt01/'
    report = 'p196-algorithm/p196-algorithm/reports/research/TwoFdaRegistryRecovery01/' + RUN + '_1/' + args.group + '/'
    checked = {}
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        assert all(not n.startswith('/') and '..' not in pathlib.PurePosixPath(n).parts for n in z.namelist())
        def read(name, expected=None):
            data = z.read(name)
            h = digest(data)
            if expected is not None:
                assert h == expected, ('Hash mismatch', name, h, expected)
            checked[name] = {'sha256': h, 'bytes': len(data)}
            return data
        plan = json.loads(read(BASE + 'controls/plans/' + args.group + '.json', PLANS[args.group]))
        reg = json.loads(read(BASE + 'controls/ACCEPTED_PAIR_REGISTRY.json', REGISTRY))
        assert reg['count'] == len(reg['pairs']) == 299
        assert len({x['module'] for x in reg['pairs']}) == 299
        for pair in reg['pairs']:
            rel = pair['module'].replace('.', '/')
            read(root + 'payload/sources/' + rel + '.lean', pair['source_sha256'])
            read(root + 'payload/lib/' + rel + '.olean', pair['object_sha256'])
        master_bytes = read(root + 'strict-object-verification.json')
        master = json.loads(master_bytes)
        assert master['source_plan_sha256'] == PLANS[args.group]
        assert master['registry_sha256'] == REGISTRY and master['accepted_input_count'] == 299
        assert master['controller_sha256'] == plan['controller_sha256']
        assert master['strict_utility_sha256'] == plan['utility_sha256']
        for key in ['compiler_sha256', 'checker_sha256', 'checker_commit', 'strict_limits', 'target_order']:
            assert master[key] == plan[key], key
        assert master['existing_modules_recompiled'] is False
        assert master['existing_modules_replayed'] is False
        assert master['census_or_solver_invocations'] == 0
        assert master['all299_inputs_bound_to_root_registry'] is True
        assert master['all598_readonly_inputs_verified'] is True
        capture = json.loads(read(report + 'complete-prefix.json'))
        assert capture['run_id'] == RUN and capture['run_attempt'] == '1'
        assert capture['source_commit'] == COMMIT and capture['source_plan_sha256'] == PLANS[args.group]
        assert capture['original_master_status'] == master['status']
        assert capture['captured_complete_targets'] == master['completed_targets']
        assert capture['acceptance_claimed'] is False
        accepted = []
        prior_hashes = {}
        for idx, module in enumerate(master['completed_targets']):
            assert plan['target_order'][idx] == module
            target = plan['targets'][module]
            raw_receipt = read(root + f'target-{idx}.json')
            receipt = json.loads(raw_receipt)
            assert receipt == master['targets'][module]
            assert receipt['module'] == module and receipt['status'] == 'passed' and receipt['stage'] == 'complete'
            assert receipt['endpoints'] == target['endpoints']
            assert receipt['source_sha256'] == target['source_sha256']
            assert receipt['predecessor_objects'] == prior_hashes
            for flag in ['source_unchanged', 'object_unchanged', 'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical']:
                assert receipt[flag] is True
            src = read(root + 'payload/' + target['source'], target['source_sha256'])
            obj = read(root + 'payload/' + target['object'], receipt['object_sha256'])
            assert len(src) == target['source_bytes']
            assert read(BASE + 'controls/' + target['control_source']) == src
            audit = read(root + f'AuditTarget{idx}.lean', receipt['audit_source_sha256'])
            expected_audit = 'import ' + module + '\n' + ''.join('#print axioms ' + e + '\n' for e in target['endpoints'])
            assert audit.decode() == expected_audit
            stage_pins = []
            for field in ['build', 'replay', 'endpoint_audit']:
                stage = receipt[field]
                assert stage['status'] == 'passed' and stage['exit_code'] == 0 and stage['wall_timeout'] is False
                assert stage['cpu_limit_seconds'] == 1200 and stage['wall_limit_seconds'] == 1210
                assert stage['address_space_limit_bytes'] == 8589934592 and stage['LEAN_NUM_THREADS'] == '1'
                assert len(stage['cpu_affinity']) == 1
                if field != 'replay':
                    assert '-j1' in stage['command'] and '-DwarningAsError=true' in stage['command']
                else:
                    assert stage['command'][-1] == module
                raw_stage = read(root + stage['name'] + '.json')
                assert json.loads(raw_stage) == stage
                log = read(root + stage['name'] + '.log', stage['log_sha256'])
                if field != 'replay':
                    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log.decode())
                    ax = {name: [a.strip() for a in values.split(',') if a.strip()] for name, values in matches}
                    assert len(matches) == len(ax) == len(target['endpoints'])
                    assert set(ax) == set(target['endpoints'])
                    assert all(set(v) <= ALLOWED_AXIOMS for v in ax.values())
                    assert ax == receipt['build_axioms' if field == 'build' else 'axioms']
                    assert re.sub(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", '', log.decode()).strip() == ''
                write_once(out / (stage['name'] + '.json'), raw_stage)
                write_once(out / (stage['name'] + '.log'), log)
                stage_pins.append({'stage': field, 'receipt_sha256': digest(raw_stage), 'log_sha256': digest(log), 'exit_code': 0})
            write_once(out / 'payload' / target['source'], src)
            write_once(out / 'payload' / target['object'], obj)
            write_once(out / f'target-{idx}.json', raw_receipt)
            write_once(out / f'AuditTarget{idx}.lean', audit)
            accepted.append({'module': module, 'source_sha256': digest(src), 'object_sha256': digest(obj), 'source_path': str(out / 'payload' / target['source']), 'object_path': str(out / 'payload' / target['object']), 'endpoints': target['endpoints'], 'receipt_sha256': digest(raw_receipt), 'stages': stage_pins})
            prior_hashes[module] = digest(obj)
        for idx in range(len(accepted), len(plan['target_order'])):
            name = root + f'target-{idx}.json'
            if name in z.namelist():
                rec = json.loads(read(name))
                assert rec['status'] != 'passed' or rec.get('stage') != 'complete'
        write_once(out / 'ORIGINAL_MASTER.json', master_bytes)
        result = {'schema': 'p196.root-original-hosted-group-acceptance.v1', 'status': 'ACCEPT_COMPLETE_ORIGINAL_TRIPLES_ONLY', 'group': args.group, 'run_id': RUN, 'run_attempt': 1, 'source_commit': COMMIT, 'artifact_id': int(args.artifact_id), 'artifact_sha256': args.artifact_sha256, 'library_file_id': args.library_file_id, 'input_count': 299, 'input_registry_sha256': REGISTRY, 'all598_input_bytes_verified': True, 'plan_sha256': PLANS[args.group], 'original_master_sha256': digest(master_bytes), 'original_master_status_unchanged': master['status'], 'new_accepted_count': len(accepted), 'new_endpoint_count': sum(len(a['endpoints']) for a in accepted), 'accepted_pairs': accepted, 'original_failed_or_unattempted': [x for x in plan['target_order'] if x not in master['completed_targets']], 'proof_tool_invocations_by_this_audit': 0, 'checked_original_files': checked}
        body = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
        write_once(out / 'ROOT_ACCEPTANCE.json', body)
        print(json.dumps({k: result[k] for k in ['group', 'original_master_status_unchanged', 'new_accepted_count', 'new_endpoint_count', 'original_failed_or_unattempted']} | {'report_path': str(out / 'ROOT_ACCEPTANCE.json'), 'report_sha256': digest(body), 'report_bytes': len(body)}))

if __name__ == '__main__':
    main()
