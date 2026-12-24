from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, zipfile

ROOT = Path(__file__).resolve().parent
E = ROOT / 'evidence'
MODULE = 'P196Research13.BTenthFibreActual'
SOURCE = 'f81b4b27c83649380cc4636bae053117888f599928ca4329bd380b52d1b28273'
OBJECT = 'f8158330a615e0df7f5181861336b25a3f4669eaaa16c20cb046658807fd3631'
COMMIT = 'af2821655eec521d80166aa08bbf1a523f04dcbe'

def sha(d): return hashlib.sha256(d).hexdigest()
def file_info(p):
    d = p.read_bytes()
    return {'path': str(p.relative_to(ROOT)), 'bytes': len(d), 'sha256': sha(d)}
def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not pattern.sub('', text).strip()
    result = {}
    for match in pattern.finditer(text):
        assert match[1] not in result
        result[match[1]] = [x.strip() for x in (match[2] or '').split(',') if x.strip()]
    return result

archive = ROOT / 'artifact17801886145.zip'
assert archive.stat().st_size == 2314260
assert sha(archive.read_bytes()) == 'e3f21f3508f02d4bba0951740d37400cbb0dcbaf905bbb7bb8a021dffe5e3350'
r = json.loads((E / 'receipt.json').read_text())
p = json.loads((E / 'pins.json').read_text())
assert r['status'] == 'TENTH_FIBRE_ACTUAL_FINAL_GATE_PASSED' and r['phase'] == 'complete'
assert r['workflow_commit'] == COMMIT and int(r['workflow_run']) == 51667246299
assert int(r['workflow_attempt']) == 1
assert r['runner_sha256'] == sha((E / 'frozen_packet/runner.py').read_bytes()) == '56357bb735e4e54d195aedb686a2acb03cc613044f4bc739a8d3d0b3e6818854'
assert r['pins_sha256'] == sha((E / 'pins.json').read_bytes()) == 'be271864a7143d1231158b326396de0e8ebdca0ed5afb890331fed5d4981f67e'
assert p['preparation_hold'] is False and p['module_count'] == 1
assert len(p['modules']) == len(r['modules']) == 1
target, state = p['modules'][0], r['modules'][0]
assert target['module'] == state['module'] == MODULE
assert target['source_sha256'] == state['source_sha256'] == SOURCE
src = E / 'frozen_packet' / target['source_file']
obj = E / 'candidate_objects/P196Research13/BTenthFibreActual.olean'
assert sha(src.read_bytes()) == SOURCE and len(src.read_bytes()) == target['source_bytes'] == 11175
assert sha(obj.read_bytes()) == OBJECT
assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object'] is True
assert all(state[k] == OBJECT for k in ['object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit'])
assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', src.read_text())
assert r['native_processes_started'] == 3
assert all(r[k] == 1 for k in ['proof_module_compilations', 'mathematical_module_replays', 'imported_audit_compilations'])
assert r['dependency_replays'] == r['dependency_proof_compilations'] == r['accepted_research_native_stages_repeated'] == 0
assert r['prior_compilations_reused'] == 5
assert len(p['dependencies']) == len(r['accepted_dependencies']) == 79
assert r['accepted_dependencies'] == p['dependencies']
assert len(p['accepted_research_modules']) == len(r['accepted_research_objects']) == 5
accepted = {x['module']: x for x in p['accepted_research_modules']}
for row in r['accepted_research_objects']:
    pin = accepted[row['module']]
    assert row['source_sha256'] == pin['source_sha256']
    assert row['object_sha256'] == pin['object_sha256']
    assert row['current_native_stages'] == 0
assert len(p['accepted_dependency_universe']) == 91
assert r['prior_failed_execution_preserved']['aggregate_status'] == 'FAILED'
assert r['prior_failed_execution_preserved']['run_id'] == 51664353056
assert r['prior_failed_execution_preserved']['native_stages_repeated'] == 0
assert r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert r['runtime_reuse']['checker_source_commit'] == p['runtime']['checker_source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
assert r['runtime_reuse']['runtime_rebuilt'] is False and r['runtime_reuse']['checker_rebuilt'] is False
assert r['canonical_whole_project_pass'] is False and r['p196_proved_or_disproved'] is False
assert r['control_actual196_membership_claimed'] is False
assert r['all_requested_module_gates_passed'] is True
expected_names = [MODULE + '.' + name for name in re.findall(r'^theorem\s+([^\s:(]+)', src.read_text(), re.M)]
assert expected_names == target['audited_endpoints'] and len(expected_names) == 9
audit_source = E / 'frozen_packet' / target['audit_file']
assert audit_source.read_text() == 'import ' + MODULE + '\n' + ''.join('#print axioms ' + n + '\n' for n in expected_names)
assert len(r['steps']) == 3
stages = []
for phase, step in zip(['compile', 'replay', 'imported_audit'], r['steps']):
    label = '00_' + MODULE + '_' + phase
    assert step['label'] == label and step['status'] == 'PASSED'
    assert step['exit'] == 0 and step['wall_timeout'] is False
    assert step['limits'] == p['resource_limits'] == {'address_space_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'kernel_processes': 1}
    log = E / 'logs' / (label + '.log')
    assert sha(log.read_bytes()) == step['log_sha256']
    cmd = step['command']
    if phase == 'replay':
        assert len(cmd) == 2 and Path(cmd[0]).name == 'lean4checker' and cmd[1] == MODULE
    else:
        assert Path(cmd[0]).name == 'lean' and '-j1' in cmd and '-DwarningAsError=true' in cmd
    if phase == 'compile':
        assert '-o' in cmd and cmd[-1].endswith('P196Research13/BTenthFibreActual.lean')
    if phase == 'imported_audit':
        assert '-o' not in cmd
        findings = parse_axioms(log.read_text())
        assert findings == state['axioms'] and set(findings) == set(expected_names)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in findings.values())
    stages.append(dict(step, saved_log=file_info(log)))
intake = json.loads((E / 'packet_intake.json').read_text())
assert intake['status'] == 'EXACT_REVIEWED_PACKET_MATERIALIZED'
assert intake['archive_sha256'] == '50b4e40b5720ad55b96fbb38c8deb641c226c40ef0c845ef8a246e9875ff0e32'
assert intake['expected_manifest_sha256'] == '8de6a81f646196f68cbe62bd3911be51fdf6bbab279a9cd9e1f1d6aace5bd5b0'
run = json.loads((ROOT / 'run_metadata.json').read_text())
assert run['id'] == 51667246299 and run['head_sha'] == COMMIT and run['run_attempt'] == 1
assert run['status'] == 'completed' and run['conclusion'] == 'success'
artifact = json.loads((ROOT / 'artifact_metadata.json').read_text())[0]
assert artifact['id'] == 17801886145 and artifact['digest'] == 'sha256:' + sha(archive.read_bytes())
assert artifact['workflow_run']['head_sha'] == COMMIT
jobs = json.loads((ROOT / 'jobs_metadata.json').read_text())
assert len(jobs) == 1 and jobs[0]['id'] == 159710606423 and jobs[0]['conclusion'] == 'success'
with zipfile.ZipFile(archive) as z:
    for name in ['receipt.json', 'pins.json', 'packet_intake.json',
                 'candidate_objects/P196Research13/BTenthFibreActual.olean',
                 'frozen_packet/' + target['source_file'], 'frozen_packet/' + target['audit_file']]:
        assert z.read(name) == (E / name).read_bytes()
review = {'status': 'INDEPENDENT_EVIDENCE_AUDIT_PASSED',
    'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
    'run_id': 51667246299, 'job_id': 159710606423, 'source_commit': COMMIT,
    'module': MODULE, 'source': file_info(src), 'object': file_info(obj),
    'archive': file_info(archive), 'original_receipt': file_info(E / 'receipt.json'),
    'pins': file_info(E / 'pins.json'), 'stages': stages, 'axioms': state['axioms'],
    'audited_endpoint_count': 9, 'same_object_all_stages': True,
    'accepted_p196_imports': 79, 'accepted_research_imports': 5,
    'historical_metadata_universe_count': 91,
    'original_four_module_aggregate_preserved': 'FAILED',
    'accepted_native_stages_repeated': 0, 'audit_native_processes_started': 0,
    'canonical_whole_project_pass': False, 'p196_proved_or_disproved': False,
    'control_actual196_membership_claimed': False,
    'significance': 'Both exact coefficient-fibre controls now have all12 canonical rows, all11 original joins/carries/W3 guards, full mod11 and shifted-mod9 facts, and the final B8 middle word. Core first-palindrome-at11 and accepted BNine tail are reused. These are other seeds, not membership witnesses for orbit196.'}
(ROOT / 'acceptance_audit.json').write_text(json.dumps(review, indent=2) + '\n')
print(json.dumps({'status': review['status'], 'source_sha256': SOURCE, 'object_sha256': OBJECT,
    'object_bytes': obj.stat().st_size, 'receipt_sha256': review['original_receipt']['sha256'],
    'audit_sha256': sha((ROOT / 'acceptance_audit.json').read_bytes()), 'native_stages': '0/0/0',
    'audited_endpoints': 9, 'accepted_stages_repeated': 0}, indent=2))
