"""Independent byte/evidence review; no compiler, checker, network, or ref action."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'evidence'
SHA = lambda data: hashlib.sha256(data).hexdigest()
ARCHIVE_SHA = '46bbd6e171c0c1722b7ba39d4cb52d6539df3972848f5c9682c1967dc4c2fb03'
SOURCE_SHA = 'fd539c9c491e55f1364c998ad426ce7dadf953d70f2c91f89939d8dc7c0376dd'
OBJECT_SHA = '3ed927c5796eb2a448d80337be2275056b3722fc6d3424bb4676e67b7bf5c803'
MODULE = 'P196Research13.BTenthGrowthPrefixDefs'
ENDPOINTS = ['P196Research13.BTenthGrowthPrefix.' + name for name in
             ['next10_complete', 'reach10_mem', 'layer_four_empty', 'no_four_steps']]


def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    assert not pattern.sub('', text).strip()
    result = {}
    for match in pattern.finditer(text):
        assert match[1] not in result
        result[match[1]] = [x.strip() for x in (match[2] or '').split(',') if x.strip()]
    return result


archive = ROOT / 'artifact17800937214.zip'
assert archive.stat().st_size == 2857663 and SHA(archive.read_bytes()) == ARCHIVE_SHA
with zipfile.ZipFile(archive) as incoming:
    names = [m.filename for m in incoming.infolist() if not m.is_dir()]
    assert len(names) == len(set(names))
    for name in names:
        assert (EVIDENCE / name).read_bytes() == incoming.read(name), name

report_raw = (EVIDENCE / 'receipt.json').read_bytes()
pins_raw = (EVIDENCE / 'pins.json').read_bytes()
report, pins = json.loads(report_raw), json.loads(pins_raw)
assert report['status'] == 'FAILED'
assert report['phase'] == '01_P196Research13.BTenthGrowthPrefixActual_compile'
assert report['workflow_commit'] == 'af2821655eec521d80166aa08bbf1a523f04dcbe'
assert str(report['workflow_run']) == '51667246395' and str(report['workflow_attempt']) == '1'
assert report['pins_sha256'] == SHA(pins_raw)
assert report['runner_sha256'] == SHA((EVIDENCE / 'frozen_packet/runner.py').read_bytes())
for relative, expected in pins['prepared_files'].items():
    assert SHA((EVIDENCE / 'frozen_packet' / relative).read_bytes()) == expected, relative
assert report['native_processes_started'] == 4
assert report['proof_module_compilations'] == report['mathematical_module_replays'] == report['imported_audit_compilations'] == 1
assert report['all_requested_module_gates_passed'] is False
assert report['complete_certificate_verified'] is False
assert report['canonical_whole_project_pass'] is False
assert report['accepted_research_native_stages_repeated'] == 0
assert len(report['accepted_research_objects']) == 48
assert len(pins['dependencies']) == 91
assert report['runtime_reuse']['checker_sha256'] == pins['runtime']['checker_sha256']
assert report['runtime_reuse']['compiler_sha256'] == pins['runtime']['compiler_sha256']
assert report['runtime_reuse']['checker_source_commit'] == pins['runtime']['checker_source_commit']

target = pins['modules'][0]
state = report['modules'][0]
assert target['module'] == state['module'] == MODULE
source = (EVIDENCE / 'frozen_packet' / target['source_file']).read_bytes()
obj = (EVIDENCE / 'candidate_objects/P196Research13/BTenthGrowthPrefixDefs.olean').read_bytes()
assert SHA(source) == target['source_sha256'] == state['source_sha256'] == SOURCE_SHA
assert SHA(obj) == OBJECT_SHA and len(obj) == 147312
assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object']
assert all(state[k] == OBJECT_SHA for k in ['object_sha256_before_replay',
    'object_sha256_after_replay', 'object_sha256_after_audit'])
assert target['audited_endpoints'] == ENDPOINTS
audit_text = (EVIDENCE / 'frozen_packet' / target['audit_file']).read_text()
assert audit_text == 'import ' + MODULE + '\n' + ''.join('#print axioms ' + n + '\n' for n in ENDPOINTS)
stages = {s['label']: s for s in report['steps']}
assert len(stages) == len(report['steps']) == 4
passed_stages = []
for phase in ['compile', 'replay', 'imported_audit']:
    label = '00_' + MODULE + '_' + phase
    stage = stages[label]
    log = (EVIDENCE / 'logs' / (label + '.log')).read_bytes()
    assert stage['status'] == 'PASSED' and stage['exit'] == 0 and not stage['wall_timeout']
    assert stage['limits'] == pins['resource_limits'] and SHA(log) == stage['log_sha256']
    assert all(stage.get(k) for k in ['pid', 'cwd', 'environment', 'requested_at_utc', 'started_at_utc', 'finished_at_utc'])
    command = stage['command']
    if phase == 'replay':
        assert len(command) == 2 and Path(command[0]).name == 'lean4checker' and command[1] == MODULE
    else:
        assert Path(command[0]).name == 'lean' and '-j1' in command and '-DwarningAsError=true' in command
        assert ('-o' in command) == (phase == 'compile')
        if phase == 'compile':
            assert command[-1].endswith('/P196Research13/BTenthGrowthPrefixDefs.lean')
        else:
            findings = parse_axioms(log.decode())
            assert findings == state['axioms'] and set(findings) == set(ENDPOINTS)
            assert all(set(xs) <= {'propext', 'Classical.choice', 'Quot.sound'} for xs in findings.values())
            assert findings['P196Research13.BTenthGrowthPrefix.layer_four_empty'] == []
    passed_stages.append(stage)

failure = stages['01_P196Research13.BTenthGrowthPrefixActual_compile']
failure_log = (EVIDENCE / 'logs/01_P196Research13.BTenthGrowthPrefixActual_compile.log').read_bytes()
assert failure['status'] == 'FAILED' and failure['exit'] != 0 and SHA(failure_log) == failure['log_sha256']
assert b'True : Prop' in failure_log and b'rfl' in failure_log and b'sorryAx' in failure_log
assert len(report['modules']) == 2 and report['modules'][1]['status'] == 'STARTING'
assert not (EVIDENCE / 'candidate_objects/P196Research13/BTenthGrowthPrefixActual.olean').exists()

result = {
    'status': 'INDEPENDENT_ACCEPTED_DEFS_SUBRESULT_EVIDENCE_REVIEW_PASSED',
    'review_completed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'run_id': 51667246395, 'artifact_id': 17800937214,
    'source_commit': report['workflow_commit'], 'original_aggregate_status': 'FAILED',
    'original_failed_phase': report['phase'],
    'zip_sha256': ARCHIVE_SHA, 'zip_bytes': len(archive.read_bytes()),
    'all_regular_zip_members_match_extraction': len(names),
    'receipt_sha256': SHA(report_raw), 'pins_sha256': SHA(pins_raw),
    'runner_sha256': report['runner_sha256'],
    'accepted_module': MODULE, 'source_sha256': SOURCE_SHA, 'source_bytes': len(source),
    'object_sha256': OBJECT_SHA, 'object_bytes': len(obj),
    'same_object_across_three_passed_stages': True, 'passed_stages': passed_stages,
    'exact_imported_axioms': state['axioms'],
    'unaccepted_modules': ['P196Research13.BTenthGrowthPrefixActual', 'P196Research13.BDeltaOneTenthNongrowth'],
    'failed_adapter_log_sha256': SHA(failure_log),
    'scope': 'Only the four-column finite Reach10 obstruction is accepted. Its physical-row adapter and actual196 nongrowth consumer remain unaccepted.',
    'new_native_processes_started_by_review': 0, 'network_requests': 0, 'ref_mutations': 0,
    'p196_proved_or_disproved': False
}
(ROOT / 'accepted_defs_subresult.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'receipt_sha256': SHA((ROOT / 'accepted_defs_subresult.json').read_bytes()), 'accepted_modules': 1, 'endpoints': 4, 'native_processes': 0}))
