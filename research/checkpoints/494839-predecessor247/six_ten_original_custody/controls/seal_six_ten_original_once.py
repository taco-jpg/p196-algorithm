from pathlib import Path
import re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint247/local_custody'
base = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth'
attempt = base / 'local_six_ten_attempt01'
cfg = json.loads((base / 'CONFIG.json').read_bytes())
ab = (base / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(ab)
gb = (attempt / 'RESULT.json').read_bytes(); result = json.loads(gb)
rb = (base / 'ACCEPTED_ORIGINALS.json').read_bytes(); accepted = json.loads(rb)
assert cfg['scope'] == {'subjects': 2, 'original_imports': 30, 'total_modules': 32, 'prints': 13, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
assert [x['pin']['git_blob'] for x in cfg['sources']] == ['cb14b5dc32549e928a5df2b7acfde70540ac6b82', '16dfecbb8c5b97b85dcd7500484cc2608df8c27a']
assert auth['fail_checks'] == 0 and auth['pass_checks'] == 69 and auth['global_result'] == pin(gb)
assert result['status'] == 'MIXED_OR_FAILURE' and result['pass_count'] == result['failure_count'] == 1
assert result['blocked_count'] == 0 and result['compiler_invocations'] == 2 and len(accepted) == 1
packet = Packet('six_ten_first_original')
for p in sorted(base.iterdir()):
    if p.is_file(): packet.copy(p.name, p)
for name in ['BATCH_CONSUMED.json', 'RESULT.json']: packet.copy('original/' + name, attempt / name)
outcomes, transports = [], []
for i, subject in enumerate(cfg['sources']):
    original = attempt / ('source_' + str(i))
    ob = (original / 'RESULT.json').read_bytes(); outcome = json.loads(ob)
    assert result['results'][i] == dict(outcome, result_pin=pin(ob))
    assert outcome['source'] == subject['pin'] and outcome['module'] == subject['module']
    assert outcome['compiler_invocations'] == 1 and outcome['limits'] == cfg['limits']
    assert outcome['old_source_replays'] == outcome['original_endpoint_requests'] == 0
    for name in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_' + str(i) + '/' + name, original / name)
    for name, field in [('SOURCE.lean.txt', 'source'), ('STDOUT.txt', 'stdout'), ('STDERR.txt', 'stderr')]:
        assert pin((original / name).read_bytes()) == outcome[field]
    if i == 0:
        assert outcome['status'] == 'PASS' and outcome['returncode'] == 0
        assert outcome['adoptable_object'] and outcome['standard_axioms_only'] and outcome['print_names_exact']
        assert len(outcome['printed_axioms']) == 9 and all(set(x['axioms']) <= ALLOW for x in outcome['printed_axioms'])
        row = accepted[0]
        assert row['module'] == outcome['module'] and row['authentication'] == pin(ab) and row['process'] == pin(ob)
        assert row['object'] == outcome['object'] == pin(Path(row['path']).read_bytes())
        assert Path(row['path']).stat().st_mode & 0o222 == 0
        transport = packet.transport('accepted_algebra', attempt.name, outcome['module'], outcome['source'],
                                     outcome['object'], outcome['compressed'], outcome['compressed_path'],
                                     {'original_result': pin(ob), 'authentication': pin(ab), 'accepted_rows': pin(rb), 'original_raw_verified': True})
        transports.append({'module': outcome['module'], 'object': outcome['object'], 'transport': transport})
    else:
        assert outcome['status'] == 'FAILURE' and outcome['returncode'] == 1 and outcome['object'] is None
        assert not outcome['adoptable_object'] and not outcome['standard_axioms_only']
        assert len(outcome['printed_axioms']) == 4
        assert all(set(x['axioms']) <= ALLOW for x in outcome['printed_axioms'][:2])
        assert all('sorryAx' in x['axioms'] for x in outcome['printed_axioms'][2:])
        assert '128:10: error: invalid' in (original / 'STDOUT.txt').read_text()
        assert not any(x['module'] == outcome['module'] for x in accepted)
    outcomes.append({'module': outcome['module'], 'source': outcome['source'], 'result': pin(ob),
                     'status': outcome['status'], 'elapsed_seconds': outcome['elapsed_seconds'],
                     'printed_axioms': outcome['printed_axioms'], 'object': outcome['object'],
                     'adoptable_object': outcome['adoptable_object']})
for control in [ROOT / 'runtime_pending/actual_continuation/prepare_six_ten_fifth_once.py',
                ROOT / 'runtime_pending/actual_continuation/authenticate_six_ten_fifth.py',
                ROOT / 'runtime_pending/checkpoint247/restore_root_six_ten_fifth_once.py', Path(__file__)]:
    packet.copy('controls/' + control.name, control)
    inverse = Path(str(control) + '.inverse.json')
    if inverse.exists(): packet.copy('controls/' + inverse.name, inverse)
root_copy = packet.copy('ROOT_ACCEPTED_IMPORT_COPY.json', ROOT / 'runtime_pending/checkpoint247/ROOT_SIX_TEN_FIFTH_CURRENT.json')
print(json.dumps(packet.finish({'scope': cfg['scope'], 'global_result': pin(gb), 'authentication': pin(ab),
                                'accepted_rows': pin(rb), 'outcomes': outcomes, 'object_transports': transports,
                                'accepted_objects': 1, 'accepted_audits': 9, 'failed_originals': 1, 'blocked_originals': 0,
                                'original_source_invocations': 2, 'accepted_source_replays': 0, 'root_import_copy': root_copy,
                                'qualification': 'Algebra accepted once. Actual original rejected at the exact equality cast; two sorryAx-bearing audits confer no acceptance. No actual object exists. A changed-source successor is separate.'})))
