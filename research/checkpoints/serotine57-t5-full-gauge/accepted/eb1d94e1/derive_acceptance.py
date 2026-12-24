#!/usr/bin/env python3
"""Bind actual Common2 acceptance receipts using file and JSON checks only."""
from pathlib import Path
import hashlib
import json
import os

B = Path(__file__).resolve().parent
A = B / 'artifact'
E = A / '_temp/serotine57-t5-gauge-verification'
L = A / 'p196-algorithm/p196-algorithm/lean'
OLD = B.parents[1] / 'common1/execution/artifact/p196-algorithm/p196-algorithm/lean'
COMMIT = 'eb1d94e1319873e5721ca50a1e0bb0729fab2d0c'
RUN, JOB, ARTIFACT = 51665836028, 159705975097, 17800103506
NEW = 'P196.X07FiveReturnFullGauge.CommonExitWord'
GROUPS = {'X07FiveReturnFullGauge': 30, 'X07FiveReturnFullGaugeCommonExitWord': 4,
          'X07FiveReturnFullGaugeExit': 6, 'X07FiveReturnFullGaugeFastAbsorption': 7}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(p.read_text())
def save(p, x):
    p.parent.mkdir(parents=True, exist_ok=True)
    t = p.with_name(p.name + '.pending')
    t.write_text(json.dumps(x, indent=2, sort_keys=True) + '\n')
    os.replace(t, p)

assert sha(B / 'artifact.zip') == '7e05fb40150a614fb86edcbd99c3d409322f839faab719351644d63f52fb0103'
inventory = load(B / 'emitted-files.json')
assert len(inventory) == 107 and len({x['path'] for x in inventory}) == 107
assert {x['path'] for x in inventory} == {p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}
for x in inventory:
    p = A / x['path']
    assert not p.is_symlink() and p.stat().st_size == x['bytes'] and sha(p) == x['sha256']
assert sha(E / 'verification.json') == '293e5353f6fe8547bcc32a7316f5b5b677647de93d9e419f9853b89ad4f01a51'
assert sha(E / 'controls/packet/input-manifest.json') == 'ad02d98733b34e21b3a85e266c1c33eea84e47da552afb24301c0cd1afd5235f'
assert sha(E / 'controls/.github/workflows/serotine57-t5-gauge-verify.yml') == '4d7f64223955ebb03fb577114fb1d8864c5244c744ae89e498d0e8adc38799e8'
r = load(E / 'verification.json')
m = load(E / 'controls/packet/input-manifest.json')
pins = {x['path']: x for x in m['files']}
assert r['status'] == 'passed' and not r['errors'] and r['source_commit'] == COMMIT
assert r['mode'] == 'changed' and r['base'] == 'aac9239b7408b7cf26e9f2349c2da48ac94bc526'
assert r['toolchain'] == 'leanprover/lean4:v4.19.0' and set(r['allowed_axioms']) == ALLOWED
assert all(p['status'] == 'passed' for p in r['phases'].values())
assert r['phases']['build']['returncode'] == 0 and r['phases']['build']['selected_module_count'] == 8
k = r['phases']['kernel_replay']
assert (k['module_count'], k['accepted_unchanged_count'], k['requested_replay_count'],
        k['incomplete_count'], k['batch_size']) == (8, 7, 1, 0, 1)
assert not k['errors'] and r['phases']['axioms']['endpoint_entries_checked'] == 47
keys = k['accepted_module_keys']
assert set(keys) == set(m['selected_module_order']) == set(r['requested_build_modules'])
assert set(r['endpoint_audits']) == set(GROUPS) == set(r['requested_audit_projects'])
for group, count in GROUPS.items():
    p = E / 'controls/lean/registry.d' / (group + '.json')
    assert sha(p) == pins['lean/registry.d/' + group + '.json']['sha256']
    registry, audit = load(p)[group], r['endpoint_audits'][group]
    assert audit['requested'] == registry['endpoints'] and len(audit['requested']) == count
    assert set(audit['requested']) == set(audit['observed_axioms'])
    assert all(set(v) <= ALLOWED for v in audit['observed_axioms'].values())
assert r['verification_script_sha256'] == sha(E / 'controls/tools/verify.py') == '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert sha(E / 'controls/packet/reuse_imports.py') == '079f2ac45d168db76f82938ea0860e5bb9bb3a253849873bf7797a7bc20fcc88'
assert sha(E / 'controls/packet/reuse_seven.py') == 'dcdc61968b71e595d6720dfc453cb0a2a50e6e0dfc481e98948c9b20f22ab8f4'
runtime = load(E / 'runtime-receipt.json')
assert runtime['workflow_commit'] == COMMIT and runtime['workflow_run_id'] == str(RUN)
assert runtime['lean_binary']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert runtime['checker_binary']['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert runtime['checker_source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
assert runtime['install_provenance']['archive_sha256'] == '6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
assert runtime['install_provenance']['archive_bytes'] == 343842845
assert runtime['checker_build_log_sha256'] == sha(E / 'checker-build.log')
assert sha(E / 'controls/packet/accepted-seven-donor.json') == 'c3da0b94de1a2a675593755f7b7c0a5d49a873da3d942821963ae3d1aa4a6b30'
donor = load(E / 'controls/packet/accepted-seven-donor.json')
old38, old7 = donor['old38_keys'], donor['accepted_seven_keys']
assert len(old38) == 38 and len(old7) == 7 and all(keys[n] == v for n, v in old7.items())
for sub, status in [('import-intake', 'ACCEPTED_IMPORT_ARTIFACT_INSTALLED'),
                    ('import-postcheck', 'INSTALLED_IMPORT_IDENTITIES_UNCHANGED'),
                    ('seven-intake', 'ACCEPTED_SEVEN_INSTALLED'),
                    ('seven-postcheck', 'ACCEPTED_SEVEN_IDENTITIES_UNCHANGED')]:
    x = load(E / sub / 'accepted-intake.json')
    assert x['status'] == status and not x['errors'] and not x['native_invocations']
    assert x['old_dependency_builds'] == 0 and x['old_dependency_replays'] == 0
    if sub.startswith('import'):
        assert x['fresh_accepted_keys'] == old38 and x['module_count'] == 38
    else:
        assert x['accepted_seven_keys'] == old7 and x['preserved_old_module_count'] == 45
ledger = load(L / '.lake/kernel-replay-ok.json')
assert len(ledger) == 46 and ledger == old38 | keys
sources, files = {}, {}
for module in m['selected_module_order']:
    stem = module.replace('.', '/')
    paths = [L / (stem + '.lean')]
    paths += [L / '.lake/build/lib/lean' / (stem + s) for s in ['.olean', '.trace', '.ilean', '.olean.hash', '.ilean.hash']]
    paths += [L / '.lake/build/ir' / (stem + s) for s in ['.c', '.c.hash']]
    sources[module] = sha(paths[0])
    assert sources[module] == r['source_modules_sha256'][module] == pins['lean/' + stem + '.lean']['sha256']
    actual_key = hashlib.sha256(r['toolchain'].encode() + paths[1].read_bytes() + paths[2].read_bytes()).hexdigest()
    assert actual_key == keys[module]
    files[module] = [{'path': p.relative_to(A).as_posix(), 'bytes': p.stat().st_size, 'sha256': sha(p)} for p in paths]
    if module in old7:
        for p in paths: assert p.read_bytes() == (OLD / p.relative_to(L)).read_bytes()
assert sources[NEW] == '5a0252a4e2aa693cd302f3c2d9a9722974fa69f49a43eed87d71ab5053c12217'
assert keys[NEW] == '216f52e640a591050f26c2407099229889fb3bffe28e57b577c95dc5a2a84229'
log = (E / 'verification.log').read_text()
assert '[kernel replay] 8 module(s); 7 unchanged since lean4checker last accepted them; 1 to re-check' in log
assert '[kernel replay] 1 module(s) re-checked by lean4checker' in log
outcomes = load(B / 'terminal-metadata.json')['jobs']['jobs'][0]
assert outcomes['conclusion'] == 'success' and all(s['conclusion'] == 'success' for s in outcomes['steps'])
base = {'source_commit': COMMIT, 'run_id': RUN, 'job_id': JOB, 'artifact_id': ARTIFACT,
        'artifact_zip_sha256': sha(B / 'artifact.zip'), 'canonical_report_sha256': sha(E / 'verification.json'),
        'runtime_receipt_sha256': sha(E / 'runtime-receipt.json'), 'data_intake_native_invocations': 0}
save(B / 'binding-validation.json', base | {'status': 'RAW_ACCEPTANCE_BINDINGS_VERIFIED',
    'source_hashes': sources, 'accepted_keys': keys, 'fresh_keys': {NEW: keys[NEW]},
    'ledger': ledger, 'module_files': files, 'old45_preserved': True})
save(B / 'accepted-ledger.json', ledger)
intake = base | {'status': 'EXACT_ONE_FRESH_COMMON_EXIT_WORD_ACCEPTANCE_INTAKE_PASSED',
    'artifact_root': str(A), 'emitted_file_count': 107, 'manifest_sha256': sha(E / 'controls/packet/input-manifest.json'),
    'workflow_sha256': sha(E / 'controls/.github/workflows/serotine57-t5-gauge-verify.yml'),
    'selected_module_count': 8, 'new_module_count': 1, 'audited_endpoint_count': 47, 'new_endpoint_count': 4,
    'accepted_unchanged_count': 7, 'fresh_replay_count': 1, 'incomplete_count': 0, 'complete_ledger_count': 46,
    'new_accepted_keys': {NEW: keys[NEW]}, 'all_selected_accepted_keys': keys, 'selected_source_hashes': sources,
    'old45_ledger_preserved': True, 'old38_identity_postcheck': 'PASSED', 'old7_identity_postcheck': 'PASSED',
    'all_old7_emitted_bytes_unchanged': True, 'all_generated_auxiliaries_retained': True,
    'old_dependency_builds': 0, 'old_dependency_official_replays': 0,
    'phase_status': {name: value['status'] for name, value in r['phases'].items()},
    'scope': 'Four CommonExitWord endpoints accepted over45 unchanged accepted inputs. Unrestricted P196 and subsequent IncomingFourCore work remain outside this acceptance.'}
save(B / 'terminal-intake.json', intake)
f = files[NEW]
save(B / 'receipts' / (NEW + '.json'), base | {
    'schema': 'p196-hosted-fresh-continuation-acceptance-v1',
    'status': 'COMPILED_OFFICIALLY_REPLAYED_IMPORTED_AXIOMS_AUDITED', 'module': NEW,
    'toolchain': r['toolchain'], 'source_sha256': sources[NEW], 'olean_sha256': f[1]['sha256'],
    'trace_sha256': f[2]['sha256'], 'accepted_key': keys[NEW], 'files': f,
    'audited_endpoints': r['endpoint_audits']['X07FiveReturnFullGaugeCommonExitWord']['observed_axioms']})
timing, run = load(B / 'run-timing.json'), load(B / 'run-metadata.json')
save(B / 'execution-cost-observables.json', {'status': 'ACTUAL_API_OBSERVATIONS', 'run_id': RUN, 'job_id': JOB,
    'created_at': run['created_at'], 'run_started_at': run['run_started_at'], 'updated_at': run['updated_at'],
    'run_duration_ms': timing['run_duration_ms'], 'billable_api_payload': timing['billable'], 'dollar_cost': None,
    'resource_limits_are_not_measured_usage': True, 'local_native_proof_executions': 0})
for name in ['terminal-intake.json', 'accepted-ledger.json', 'receipts/' + NEW + '.json', 'binding-validation.json']:
    print(name, sha(B / name))
