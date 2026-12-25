#!/usr/bin/env python3
"""Bind the actual completed run without re-executing any Lean proof."""
from pathlib import Path, PurePosixPath
import copy, hashlib, json, re, zipfile

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
ARCHIVE = Path('/tmp/r89-preA-original.zip')
DEST = ROOT / 'accepted-51689211345'
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(('blob ' + str(len(b)) + '\0').encode() + b).hexdigest()
def write(name, value):
    p = DEST / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(value, indent=2) + '\n')

def main():
    data = ARCHIVE.read_bytes()
    assert len(data) == 12902753
    assert sha(data) == 'f06f8049bd542faccc5c66292729f76c4bfdc89e10c71bd8873f5625847c33f8'
    DEST.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(ARCHIVE) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) == 64 and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
        raw = {n: z.read(n) for n in names}
        result = json.loads(raw['result.json'])
        bindings = json.loads(raw['artifact-bindings.json'])
        assert bindings['status'] == result['status'] == 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'
        assert all(n in raw and sha(raw[n]) == h for n, h in bindings['files'].items())
        assert result['source_commit'] == 'f02c9f1e827e966aba6e53b0e202aec51b77ab51'
        assert result['accepted_import_count'] == 2 and result['new_endpoint_count'] == 1
        assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
        assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
        assert json.loads(raw['preflight.json'])['status'] == 'READY'
        runtime = json.loads(raw['runtime.json'])
        assert runtime == result['runtime']
        assert runtime['checker_source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
        assert runtime['checker_binary_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
        assert runtime['lean_binary_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
        assert not runtime['local_runtime_identity_substituted'] and runtime['cache_builds'] == 0
        plan = json.loads(raw['packet/plan.json'])
        assert raw['packet/plan.json'] == (ROOT / 'one-predecessor-gate/plan.json').read_bytes()
        assert len(result['targets']) == 1
        expected_modules = [{'module': plan['target'], 'source': plan['source'], 'audit': plan['audit'], 'endpoints': plan['endpoints']}]
        context_checks = validate_original_context(raw, result, plan)
        modules = []
        for index, (target, expected) in enumerate(zip(result['targets'], expected_modules), 1):
            module = target['module']
            assert module == expected['module']
            assert target['endpoints'] == expected['endpoints']
            assert target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
            mp = module.replace('.', '/')
            source = raw['work/sources/' + mp + '.lean']
            obj = raw['work/module-objects/' + mp + '.olean']
            audit = raw['work/audits/' + module.rsplit('.', 1)[1] + 'Audit.lean']
            assert source == (REPO / expected['source']['path']).read_bytes()
            assert audit == (REPO / expected['audit']['path']).read_bytes()
            assert sha(source) == expected['source']['sha256'] == target['source_sha256']
            assert sha(audit) == expected['audit']['sha256']
            assert sha(obj) == target['object_sha256']
            stages = target['stages']
            assert [s['stage'] for s in stages] == ['compile', 'replay', 'audit']
            prefix = '%02d-%s/' % (index, module.rsplit('.', 1)[1])
            for rec in stages:
                stage = rec['stage']
                assert json.loads(raw[prefix + stage + '.json']) == rec
                assert rec['status'] == 'PASSED' and rec['returncode'] == 0
                assert rec['object_sha256'] == sha(obj) and rec['object_bytes'] == len(obj)
                assert rec['limits']['threads'] == 1 and len(rec['limits']['cpu_affinity']) == 1
                assert rec['limits']['address_space_bytes'] == 8 * 1024**3
                assert rec['limits']['wall_seconds'] == rec['limits']['cpu_seconds'] == 1200
                for stream in ['stdout', 'stderr']:
                    b = raw[prefix + stage + '.' + stream + '.log']
                    assert sha(b) == rec[stream]['sha256'] and len(b) == rec[stream]['bytes']
                text = (raw[prefix + stage + '.stdout.log'] + raw[prefix + stage + '.stderr.log']).decode()
                if stage == 'replay':
                    assert 'replaying ' + module in text
                else:
                    assert all(flag in rec['command'] for flag in ['-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'])
                    found = {m.group(1): [a.strip() for a in m.group(2).split(',') if a.strip()] for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
                    assert found == rec['endpoint_axioms'] and set(found) == set(target['endpoints'])
                    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in found.values())
                if stage != 'compile':
                    assert rec['input_object_sha256'] == sha(obj)
            modules.append({'module': module, 'endpoints': target['endpoints'], 'source_bytes': len(source), 'source_sha256': sha(source), 'audit_bytes': len(audit), 'audit_sha256': sha(audit), 'object_bytes': len(obj), 'object_sha256': sha(obj), 'stages': stages, 'acceptance_kind': 'original_target_only_receipts', 'accepted_key': None, 'trace': None})
        target_objects = {'work/module-objects/' + m['module'].replace('.', '/') + '.olean' for m in modules}
        selected = [n for n in names if not n.startswith('packet/') and (not n.startswith('work/module-objects/') or n in target_objects)]
        assert len(selected) == 23
        for n in selected:
            p = DEST / n
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(raw[n])
        portable = DEST / 'proof-evidence.zip'
        with zipfile.ZipFile(portable, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
            for n in selected:
                out.writestr(copy.copy(z.getinfo(n)), raw[n])
        pd = portable.read_bytes()
        manifest = {'original_artifact_bytes': len(data), 'original_artifact_sha256': sha(data), 'original_members': len(names), 'portable_members': len(selected), 'members': [{'path': n, 'bytes': len(raw[n]), 'sha256': sha(raw[n]), 'portable': n in selected, 'omission_basis': None if n in selected else 'Unchanged producing packet or previously accepted dependency; original descriptor and immutable producing candidate preserve exact bytes.'} for n in names]}
        write('original-artifact-manifest.json', manifest)
        acceptance = {'status': 'ACCEPTED_ONE_MODULE_ONE_ENDPOINT', 'source_commit': result['source_commit'], 'run_id': 51689211345, 'job_id': 159783223042, 'artifact_id': 17809198662, 'modules': modules, 'result_sha256': sha(raw['result.json']), 'original_artifact_bytes': len(data), 'original_artifact_sha256': sha(data), 'original_members': len(names), 'portable_members': len(selected), 'portable_bytes': len(pd), 'portable_sha256': sha(pd), 'portable_git_blob': blob(pd), 'accepted_import_count': 2, 'old_dependency_compiles': 0, 'old_dependency_replays': 0, 'standard_axioms_only': True, 'p196_status': 'UNRESOLVED'}
        write('ACCEPTANCE.json', acceptance)
        write('intake-review.json', context_checks)
        print(json.dumps({k: acceptance[k] for k in ['status', 'source_commit', 'run_id', 'job_id', 'artifact_id', 'result_sha256', 'portable_members', 'portable_bytes', 'portable_sha256', 'portable_git_blob', 'accepted_import_count']}, indent=2))

def validate_original_context(raw, result, plan):
    """Original byte/receipt checks only; no controller or native invocation."""
    checked = []
    def req(name, ok):
        assert ok, name
        checked.append(name)
    module = 'P196.Prefix10176.OnePredecessorSixHeads'
    endpoint = module + '.physical_one_predecessor_six_heads'
    foundation = 'P196.Foundations.LychrelDigitSums'
    transport = 'P196.Prefix10171.Branch1279.PhysicalTransport'
    pref = json.loads(raw['preflight.json'])
    selected = json.loads(raw['packet/selected-inputs.json'])
    runtime = json.loads(raw['runtime.json'])
    binds = json.loads(raw['artifact-bindings.json'])
    req('all63_original_bindings', set(binds['files']) == set(raw) - {'artifact-bindings.json'})
    req('flat_original_plan', plan['target'] == module and plan['endpoints'] == [endpoint])
    req('frozen_source', plan['source']['sha256'] == 'c2b8204c9380fc21137e9d6f1f503c519132053a6ac5e806d78b00c52d936878')
    req('frozen_audit', plan['audit']['sha256'] == '6cda43c573f75fc4bee629c1bcd18044be45e411f87b3c4c11d1b4b546cd8344')
    req('plan_preflight_binding', sha(raw['packet/plan.json']) == pref['plan_sha256'])
    req('original20_selected', selected['member_count'] == pref['selected_member_count'] == len(selected['members']) == 20)
    req('original_two_imports', selected['accepted_modules'] == plan['accepted_project_modules'] == [foundation, transport])
    req('preflight_zero_native', pref['native_proof_executions'] == 0 and pref['materialized'] is True)
    req('preflight_target_scope', pref['targets'] == [module] and pref['endpoint_count'] == 1)
    wanted = set()
    for item in selected['members']:
        n = 'packet/accepted-inputs/' + item['archive_id'] + '/' + item['member']
        wanted.add(n)
        req('selected:' + n, len(raw[n]) == item['bytes'] and sha(raw[n]) == item['sha256'])
    req('exact_selected_scope', wanted == {n for n in raw if n.startswith('packet/accepted-inputs/')})
    req('selected_byte_count', sum(len(raw[n]) for n in wanted) == pref['selected_member_bytes'] == 18553012)
    req('same_dependency_records', result['dependencies'] == pref['dependencies'])
    req('dependency_order', [d['module'] for d in result['dependencies']] == [foundation, transport])
    for dep in result['dependencies']:
        for kind in ['source', 'object', 'trace']:
            path, h = dep[kind + '_path'], dep[kind + '_sha256']
            if path is None:
                req('null:' + dep['module'] + ':' + kind, h is None)
                continue
            key = 'packet/' + path.split('/one-predecessor-gate/', 1)[1]
            req('dependency:' + dep['module'] + ':' + kind, sha(raw[key]) == h)
            if kind in ['object', 'trace']:
                ext = '.olean' if kind == 'object' else '.trace'
                installed = 'work/module-objects/' + dep['module'].replace('.', '/') + ext
                req('unchanged_installed:' + dep['module'] + ':' + kind, raw[installed] == raw[key])
    fpre = 'packet/accepted-inputs/foundation_existing_tar/'
    frep = json.loads(raw[fpre + 'receipts/original92af.json'])
    fdep, tdep = result['dependencies']
    req('foundation_original_report_hash', sha(raw[fpre + 'receipts/original92af.json']) == fdep['acceptance']['receipt_sha256'] == '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d')
    req('foundation_original_pass', frep['status'] == 'passed' and frep['errors'] == [] and frep['toolchain'] == result['toolchain'])
    req('foundation_original_commit', frep['source_commit'] == fdep['acceptance']['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1')
    req('foundation_source_binding', frep['source_modules_sha256'][foundation] == fdep['source_sha256'])
    fkey = sha(result['toolchain'].encode() + raw[fpre + 'objects/P196/Foundations/LychrelDigitSums.olean'] + raw[fpre + 'objects/P196/Foundations/LychrelDigitSums.trace'])
    req('foundation_original_key', frep['phases']['kernel_replay']['status'] == 'passed' and frep['phases']['kernel_replay']['accepted_module_keys'][foundation] == fdep['acceptance']['accepted_key'] == fkey)
    tpre = 'packet/accepted-inputs/transport_portable/'
    tsum = json.loads(raw[tpre + 'evidence/summary.json'])
    targets = [t for t in tsum['targets'] if t['module'] == transport]
    req('transport_original_summary', len(targets) == 1 and tsum['status'] == 'PASSED_TARGET_ONLY' and tsum['source_commit'] == tdep['acceptance']['source_commit'] == '3495011088c1c02e29cb819702212b92821bf194')
    req('transport_summary_hash', sha(raw[tpre + 'evidence/summary.json']) == tdep['acceptance']['receipt_sha256'])
    req('transport_source_object', targets[0]['source_sha256'] == tdep['source_sha256'] and targets[0]['object_sha256'] == tdep['object_sha256'] and targets[0]['status'] == 'PASSED')
    req('transport_null_key_trace', tdep['trace_path'] is None and tdep['trace_sha256'] is None and tdep['acceptance']['accepted_key'] is None)
    for stage in ['compile', 'replay', 'audit']:
        rec = json.loads(raw[tpre + 'evidence/01-' + stage + '.json'])
        req('transport_original_' + stage, rec['returncode'] == 0)
        for stream in ['stdout', 'stderr']:
            req('transport_' + stage + '_' + stream, sha(raw[tpre + 'evidence/01-' + stage + '.' + stream]) == rec[stream + '_sha256'])
    req('transport_replay_scope', raw[tpre + 'evidence/01-replay.stdout'].decode() == 'replaying ' + transport + '\n')
    identity = pref['checker_identity']
    req('original_identity_receipt', pref['checker_identity_receipt_sha256'] == runtime['original_identity_receipt_sha256'] == '64b07629bb5a3150bf68b168ed707e1e684df2fb6a8e7816ad9113422982dc39')
    req('original_checker_sources', identity['tracked_changes'] == [] and identity['tracked_source_sha256'] == runtime['checker_source_hashes'])
    req('original_checker_binary', identity['source_commit'] == runtime['checker_source_commit'] and identity['binary_sha256'] == runtime['checker_binary_sha256'] and identity['binary_bytes'] == runtime['checker_binary_bytes'] == 154840392)
    req('original_checker_cache', identity['cache_key'] == runtime['checker_cache_key'] and identity['local_runtime_identity_substituted'] is False)
    req('official_toolchain', result['toolchain'] == plan['toolchain'] == runtime['toolchain'] == 'leanprover/lean4:v4.19.0')
    runner_repo = '/home/runner/work/p196-algorithm/p196-algorithm/'
    gate_root = runner_repo + 'research/checkpoints/serotine89-prefix10176/one-predecessor-gate/'
    external = {}
    for path, h in pref['packet_bindings'].items():
        if path.startswith(gate_root):
            req('packet_binding:' + path[len(gate_root):], sha(raw['packet/' + path[len(gate_root):]]) == h)
        else:
            external[path.removeprefix(runner_repo)] = h
    for kind in ['source', 'audit']:
        req('external_' + kind, external[plan[kind]['path']] == plan[kind]['sha256'])
    req('external_intake', external[plan['dependency_intake']['path']] == pref['dependencies_manifest_sha256'] == plan['dependency_intake']['sha256'])
    for archive in selected['archives'].values():
        req('external_archive:' + archive['repository_path'], external[archive['repository_path']] == archive['sha256'])
    req('external_identity', external['research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json'] == runtime['original_identity_receipt_sha256'])
    req('external_rules', external['research/checkpoints/serotine69-twozero-20261224/lean_source.py'] == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
    version = json.loads(raw['version.json'])
    req('version_original_record', version == result['version_probe'] and version['status'] == 'PASSED' and version['returncode'] == 0)
    req('version_command', version['command'] == [runtime['lean_binary'], '--version'])
    for stream in ['stdout', 'stderr']:
        data = raw['version.' + stream + '.log']
        req('version_' + stream, len(data) == version[stream]['bytes'] and sha(data) == version[stream]['sha256'])
    req('version_identity', raw['version.stdout.log'] == b'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n')
    req('setup_returncode', raw['toolchain-setup.returncode'].strip() == b'0')
    collection = json.loads(raw['collection.json'])
    req('collection_zero_execution', collection['status'] == result['status'] and collection['new_execution_by_collection'] == 0)
    target = result['targets'][0]
    evidence = '/home/runner/work/_temp/r89-one-predecessor-evidence'
    srcroot, objroot, auditroot = [evidence + '/work/' + n for n in ['sources', 'module-objects', 'audits']]
    mp = module.replace('.', '/')
    flags = ['-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
    commands = {
        'compile': [runtime['lean_binary'], *flags, '-R', srcroot, '-o', objroot + '/' + mp + '.olean', mp + '.lean'],
        'replay': [runner_repo + identity['binary_path_in_cache'], '-v', module],
        'audit': [runtime['lean_binary'], *flags, '-R', auditroot, auditroot + '/OnePredecessorSixHeadsAudit.lean']}
    limits = {'address_space_bytes': 8 * 1024**3, 'stack_bytes': 64 * 1024**2, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpu_affinity': [0], 'threads': 1}
    req('version_original_limits', version['limits'] == limits)
    for rec in target['stages']:
        req('exact_command:' + rec['stage'], rec['command'] == commands[rec['stage']])
        req('exact_environment:' + rec['stage'], rec['cwd'] == srcroot and rec['LEAN_PATH'] == objroot)
        req('exact_limits:' + rec['stage'], rec['limits'] == limits)
    req('exact_new_replay_scope', raw['01-OnePredecessorSixHeads/replay.stdout.log'].decode() == 'replaying ' + module + '\n')
    source = raw['work/sources/' + mp + '.lean']
    audit = raw['work/audits/OnePredecessorSixHeadsAudit.lean']
    req('source_git_binding', len(source) == plan['source']['bytes'] and blob(source) == plan['source']['git_blob'])
    req('audit_git_binding', len(audit) == plan['audit']['bytes'] and blob(audit) == plan['audit']['git_blob'])
    req('source_direct_import', re.findall(r'^import (\S+)', source.decode(), re.M) == [transport])
    req('audit_target_import', re.findall(r'^import (\S+)', audit.decode(), re.M) == [module])
    req('one_full_expected_type', len(re.findall(r'^example\b', audit.decode(), re.M)) == 1)
    req('all_eight_named_arguments', re.findall(r'\((\w+) := \w+\)', audit.decode()) == ['Z', 'A', 'V', 'L', 'hV', 'haZ', 'hZA', 'hHeads'])
    req('full_type_application', ':= by\n  exact ' + endpoint in audit.decode())
    req('target_axiom_query', re.findall(r'^#print axioms (\S+)', audit.decode(), re.M) == [endpoint])
    return {'status': 'ORIGINAL_RECEIPT_INTAKE_PASS', 'checks_passed': len(checked), 'checks': checked,
            'native_invocations': 0, 'external_writes': 0, 'selected_original_bindings': 20,
            'scope': 'Original artifact bytes and receipts only; no proof was rerun.'}

if __name__ == '__main__':
    main()
