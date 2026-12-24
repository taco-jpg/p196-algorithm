"""Preserve original fixed-control receipts. Never invoke Lean or recompute orbits."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import zipfile

ROOT = Path(__file__).resolve().parent
PRODUCT = ROOT.parent.parent
SOURCE = Path('/tmp/p196-r1-ci-51656861380/artifact')
ORIGINAL = SOURCE.parent / 'original-artifact.zip'
PRIOR = ROOT.parent / 'ci51655356793'
COMMIT = 'af487802282936794c71f98f3f6205f9e442ba4d'
BASE = 'cd1bd530d7239813beba5a57e336c58ba12b22cf'
NEW = 'P196.Direct196Nongrowth.PostGrowthSecondControls'
NAMES = ['exact_orbit', 'first_palindrome_five', 'canonical_history',
         'actual_carry_clock', 'post_growth_columns', 'post_growth_first_palindrome_four']
ENDPOINTS = ['Direct196Nongrowth.PostGrowthSecondControls.' + x for x in NAMES]
sha = lambda b: hashlib.sha256(b).hexdigest()

original_bytes = ORIGINAL.read_bytes()
assert sha(original_bytes) == 'ad8ae08a1a74963274803e16fd40bdf121b2dab7c7578d24bffe56f45aec15ef'
ab = json.loads((SOURCE / 'artifact-bindings.json').read_text())
assert ab['source_commit'] == COMMIT and str(ab['run_id']) == '51656861380'
assert str(ab['run_attempt']) == '1' and len(ab['files']) == 191
assert set(ab['missing']) <= {'lean/lakefile.lean'}
with zipfile.ZipFile(ORIGINAL) as z:
    infos = z.infolist()
    assert len(infos) == 192 and all(not x.is_dir() for x in infos)
    assert len({x.filename for x in infos}) == 192
    assert set(z.namelist()) == set(ab['files']) | {'artifact-bindings.json'}
    for info in infos:
        assert not Path(info.filename).is_absolute() and '..' not in Path(info.filename).parts
        data = z.read(info.filename)
        assert data == (SOURCE / info.filename).read_bytes(), info.filename
        if info.filename != 'artifact-bindings.json':
            expected = ab['files'][info.filename]
            assert len(data) == expected['bytes'] and sha(data) == expected['sha256'], info.filename

rb = (SOURCE / 'r1-direct196-verification.json').read_bytes()
assert sha(rb) == 'a8eb9a1f8c1a5e48794f68a419886f32602dc0bdcf53f03371f4aa70d2f3f5ec'
r = json.loads(rb)
assert r['status'] == 'passed' and r['errors'] == []
assert r['source_commit'] == COMMIT and r['base'] == BASE and r['mode'] == 'changed'
assert r['toolchain'] == 'leanprover/lean4:v4.19.0'
assert all(x['status'] == 'passed' and not x.get('errors', []) for x in r['phases'].values())
assert r['phases']['build']['selected_module_count'] == 14 and r['phases']['build']['returncode'] == 0
assert r['phases']['axioms']['endpoint_entries_checked'] == 60
replay = r['phases']['kernel_replay']
assert replay['accepted_unchanged_count'] == 13 and replay['requested_replay_count'] == 1
assert replay['module_count'] == 14 and replay['incomplete_count'] == 0
reg = json.loads((SOURCE / 'lean/registry.d/Direct196Nongrowth.json').read_text())['Direct196Nongrowth']
modules = reg['modules']
assert len(modules) == len(set(modules)) == 14
assert len(reg['endpoints']) == len(set(reg['endpoints'])) == 60
assert set(r['requested_build_modules']) == set(modules)
assert r['requested_audit_projects'] == ['Direct196Nongrowth']
lb = (SOURCE / 'lean/.lake/kernel-replay-ok.json').read_bytes()
ledger = json.loads(lb)
assert set(ledger) == set(replay['accepted_module_keys']) == set(modules)
pb = (PRIOR / 'accepted-module-bindings.json').read_bytes()
prior = json.loads(pb)
assert len(prior) == 13 and set(modules) - set(prior) == {NEW}
pa = json.loads((PRIOR / 'ACCEPTANCE.json').read_text())
assert sha((PRIOR / 'accepted-targets.zip').read_bytes()) == pa['accepted_targets_archive']['sha256']
old_endpoints = {e for v in prior.values() for e in v['endpoints']}
assert len(old_endpoints) == 54 and old_endpoints <= set(reg['endpoints'])
assert set(reg['endpoints']) - old_endpoints == set(ENDPOINTS)
observed = r['endpoint_audits']['Direct196Nongrowth']['observed_axioms']
assert set(observed) == set(reg['endpoints'])
assert all(set(observed[e]) == {'propext', 'Quot.sound'} for e in ENDPOINTS)
new_source = SOURCE / ('lean/' + NEW.replace('.', '/') + '.lean')
assert re.findall(r'^#print axioms\s+(\S+)', new_source.read_text(), re.MULTILINE) == NAMES
assert all(reg['endpoint_modules'][e] == NEW for e in ENDPOINTS)

bindings, unchanged = {}, {}
with zipfile.ZipFile(PRIOR / 'accepted-targets.zip') as z:
    for module in modules:
        stem = module.replace('.', '/')
        paths = {'source': 'lean/' + stem + '.lean',
                 'object': 'lean/.lake/build/lib/lean/' + stem + '.olean',
                 'trace': 'lean/.lake/build/lib/lean/' + stem + '.trace'}
        data = {kind: (SOURCE / path).read_bytes() for kind, path in paths.items()}
        key = sha(r['toolchain'].encode() + data['object'] + data['trace'])
        assert key == replay['accepted_module_keys'][module] == ledger[module]
        assert sha(data['source']) == r['source_modules_sha256'][module]
        ep = {e: observed[e] for e in reg['endpoints'] if reg['endpoint_modules'][e] == module}
        b = {kind + '_sha256': sha(value) for kind, value in data.items()}
        b.update({kind + '_bytes': len(value) for kind, value in data.items()})
        b.update(original_report_and_ledger_key=key, endpoints=ep,
                 accepted_unchanged_from_previous_gate=module in prior)
        bindings[module] = b
        if module in prior:
            for kind, path in paths.items():
                assert data[kind] == z.read(path), (module, kind)
                assert sha(data[kind]) == prior[module][kind + '_sha256']
            assert key == prior[module]['original_report_and_ledger_key']
            assert ep == prior[module]['endpoints']
            unchanged[module] = {kind + '_sha256': sha(value) for kind, value in data.items()}

run_bytes = (ROOT / 'hosted_run.json').read_bytes()
run = json.loads(run_bytes)
assert run['id'] == 51656861380 and run['head_sha'] == COMMIT
assert run['status'] == 'completed' and run['conclusion'] == 'success' and run['run_attempt'] == 1
job = (ROOT / 'job.log').read_bytes()
workflow = (SOURCE / '.github/workflows/research-r1-direct196-verify.yml').read_text()
logged_command = 'timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r1-direct196-verification.json" 2>&1 | tee "$RUNNER_TEMP/r1-direct196-verification.log"'
assert logged_command.encode() in job and logged_command in workflow
assert ('BASE_COMMIT: ' + BASE) in workflow
command = logged_command.replace('"$BASE_COMMIT"', BASE)

def keep(name):
    if name in {'r1-direct196-verification.json', 'r1-direct196-verification.log',
                'artifact-bindings.json', 'lean/registry.d/Direct196Nongrowth.json',
                'lean/.lake/kernel-replay-ok.json', 'lean/lean-toolchain',
                'lean/lakefile.toml', 'lean/lake-manifest.json', 'tools/verify.py',
                'tools/lean_source.py', '.github/workflows/research-r1-direct196-verify.yml'}:
        return True
    if name.startswith('research/checkpoints/serotine1-nongrowth/triple_product/'):
        return True
    return any(name.startswith(p) for p in ('lean/P196/Direct196Nongrowth/',
        'lean/.lake/build/lib/lean/P196/Direct196Nongrowth/',
        'lean/.lake/build/ir/P196/Direct196Nongrowth/'))

selected = sorted(name for name in set(ab['files']) | {'artifact-bindings.json'} if keep(name))
archive = ROOT / 'accepted-targets.zip'
with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name in selected:
        z.write(SOURCE / name, name)
    z.write(ROOT / 'job.log', 'original-hosted-job.log')
with zipfile.ZipFile(archive) as z:
    assert set(z.namelist()) == set(selected) | {'original-hosted-job.log'}
    assert all(z.read(name) == (SOURCE / name).read_bytes() for name in selected)
    assert z.read('original-hosted-job.log') == job
for src, dst in [('r1-direct196-verification.json', 'official-report.json'),
                 ('r1-direct196-verification.log', 'official-verifier.log'),
                 ('artifact-bindings.json', 'artifact-bindings.json')]:
    shutil.copyfile(SOURCE / src, ROOT / dst)
(ROOT / 'accepted-module-bindings.json').write_text(json.dumps(bindings, indent=2, sort_keys=True) + '\n')

prior_evidence = {}
prior_dir = ROOT / 'prior-spacer-evidence'
prior_dir.mkdir(exist_ok=True)
for name in ['independent_acceptance_review.json', 'verify_artifact.py']:
    original = (PRIOR / name).read_bytes()
    (prior_dir / name).write_bytes(original)
    assert (prior_dir / name).read_bytes() == original
    prior_evidence[name] = dict(original_path=str((PRIOR / name).relative_to(PRODUCT)),
        retained_path='prior-spacer-evidence/' + name, sha256=sha(original), bytes=len(original),
        scope='Existing final spacer evidence retained unchanged, with zero new control-proof credit.')
(prior_dir / 'index.json').write_text(json.dumps(prior_evidence, indent=2, sort_keys=True) + '\n')

controls = json.loads((SOURCE / 'research/checkpoints/serotine1-nongrowth/triple_product/two_second_controls.json').read_text())['controls']
assert [x['seed'] for x in controls] == [9900010052900001, 9000010052900001]
digit_sums = []
for c, expected in zip(controls, [36, 27]):
    digits = [int(x) for x in str(c['seed'])]
    assert sum(digits) == expected
    digit_sums.append(dict(label=c['label'], seed=c['seed'], decimal_digits=digits,
                          digit_sum=expected, seed_mod9=expected % 9))

review = dict(schema='p196-r1-fixed-controls-original-receipt-identity-v1',
    status='ORIGINAL_CI_ACCEPTANCE_INDEPENDENTLY_BOUND', reviewer='/root/triple_scalar',
    source_commit=COMMIT, base_commit=BASE, run_id=51656861380, job_id=159676261914,
    artifact_id=17797330719, run_attempt=1,
    original_artifact_sha256=sha(original_bytes), original_artifact_bytes=len(original_bytes),
    original_entries_checked=192, original_binding_entries_checked=191,
    all_extracted_original_entries_identical=True, all_original_binding_sizes_and_hashes_match=True,
    original_report_sha256=sha(rb), original_ledger_sha256=sha(lb),
    original_verifier_log_sha256=sha((SOURCE / 'r1-direct196-verification.log').read_bytes()),
    original_job_log_sha256=sha(job), original_run_json_sha256=sha(run_bytes), logged_command=logged_command, command_environment={'BASE_COMMIT': BASE},
    accepted_keys_checked=14, previous_unchanged_modules=13,
    unchanged_source_object_trace_bytes=unchanged,
    key_formula='SHA256(toolchain UTF-8 bytes || original .olean bytes || original .trace bytes)',
    key_matches_original_report_and_original_ledger=True, prior_bindings_sha256=sha(pb),
    cached_official_acceptances=13, fresh_official_replays=1, incomplete_replays=0,
    registered_imported_endpoint_count=60, preserved_old_endpoint_count=54,
    new_endpoint_count=6, new_endpoint_axioms={e: observed[e] for e in ENDPOINTS},
    new_module_bindings=bindings[NEW], selected_archive_member_count=len(selected) + 1,
    all_selected_archive_members_match_actual_inputs=True,
    prior_independent_spacer_evidence=prior_evidence, fixed_seed_digit_sum_limitation=digit_sums,
    scope='Receipt identity only. Digit sums describe only the two named fixed seeds; no new all-time orbit196 or predecessor claim.',
    native_Lean_commands_launched=0, reviewer_kernel_replays=0, orbit_recomputations=0,
    seed_searches=0, proof_source_edits=0, original_ledger_modified=False,
    prior_spacer_evidence_modified=False, mismatches=[], script_sha256=sha(Path(__file__).read_bytes()))
(ROOT / 'independent_acceptance_review.json').write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')

metadata = dict(status='ACCEPTED_CANONICAL_CHANGED_SOURCE_GATE', p196='UNRESOLVED',
    source_commit=COMMIT, base=BASE, run_id=51656861380, job_id=159676261914,
    run_attempt=1, artifact_id=17797330719,
    original_artifact_sha256=sha(original_bytes), original_artifact_bytes=len(original_bytes),
    original_artifact_entries=192, original_bound_entries=191, original_report_sha256=sha(rb),
    original_log_sha256=sha((SOURCE / 'r1-direct196-verification.log').read_bytes()),
    original_job_log_sha256=sha(job), command=command, logged_command=logged_command, command_environment={'BASE_COMMIT': BASE},
    selected_modules=14, new_source_modules=1, fresh_kernel_replays=1,
    inherited_canonical_replays=13, incomplete_replays=0, audited_endpoints=60,
    new_endpoints=6, new_endpoint_names=ENDPOINTS,
    allowed_axioms=r['allowed_axioms'], observed_new_endpoint_axioms=['propext', 'Quot.sound'],
    accepted_targets_archive=dict(file='accepted-targets.zip', members=len(selected) + 1,
                                  sha256=sha(archive.read_bytes()), bytes=archive.stat().st_size),
    archive_scope='Exact selected target sources, objects, traces, original receipts, configuration 和 source packets, plus the original hosted job log. Full original artifact:192 entries. Six external imports retain earlier exact acceptance evidence.',
    new_mathematics='Two fixed ordinary seeds: first palindrome at5, canonical widths 16 then17, carry clock 10000, post-growth outer 1/second 0 or 1, 和 first palindrome four steps from each actual post-growth integer.',
    actual_scope='Original ordinary decimal histories of the two fixed seeds only. No predecessor, occurrence in orbit196, or all-time avoidance claim.',
    fixed_seed_digit_sum_limitation=digit_sums, prior_independent_spacer_evidence=prior_evidence,
    independent_review=dict(file='independent_acceptance_review.json', sha256=sha((ROOT / 'independent_acceptance_review.json').read_bytes())),
    main_activation='Pending clean integration with original accepted Adjacency project; this is not a main acceptance claim.',
    source_ownership='Unchanged; every proof-source byte is retained from the original CI artifact.')
(ROOT / 'ACCEPTANCE.json').write_text(json.dumps(metadata, indent=2, sort_keys=True) + '\n')

readme = f'''# Accepted fixed post-growth second0/1 controls

P196 remains **UNRESOLVED**. This checkpoint preserves a successful canonical changed-source gate.

Source {COMMIT}, base {BASE}, run 51656861380, job 159676261914, artifact 17797330719. The unchanged verifier selected 14 modules, reused 13 earlier exact replay acceptances, freshly replayed one new object, 和 audited 60 registered endpoints. All six new endpoints use only propext 和 Quot.sound.

## Mathematical scope

The fixed seeds are 9900010052900001 (second-zero) 和 9000010052900001 (second-one). The six accepted endpoints establish the exact original six-state orbit table, first palindrome at step 5, canonical widths 16 followed by five 17s, complete terminal-carry clock 10000, post-growth outer 1/second 0 or 1, 和 first palindrome four steps from each actual post-growth integer.

The endpoints in Direct196Nongrowth.PostGrowthSecondControls are exact_orbit, first_palindrome_five, canonical_history, actual_carry_clock, post_growth_columns, 和 post_growth_first_palindrome_four.

The actual decimal digit sums of these seeds are 36 和 27; both named seeds are 0 modulo 9. This is a limitation of the fixed controls. It adds no all-time orbit196 statement, occurrence claim, or predecessor claim. Original source-only comments remain unchanged; the later original canonical report supplies acceptance.

## Exact retained evidence

All 192 original ZIP entries match the extracted files 和 all 191 size/hash bindings match. All fourteen keys match the exact toolchain/object/trace bytes, original report, 和 original replay ledger. The thirteen earlier sources, objects, traces, keys, 和 endpoint axioms are unchanged from ci51655356793.

accepted-targets.zip has {len(selected) + 1} actual selected entries. It retains the fourteen source/object/trace groups, original ledger, complete original report, verifier/job logs, configuration, 和 source packets. It is a selected archive, not the complete original artifact. SHA256: {sha(archive.read_bytes())}.

Original artifact SHA256: {sha(original_bytes)}. Original report SHA256: {sha(rb)}. The report is preserved verbatim as official-report.json 和 inside the archive under its original name.

The previous final independent spacer audit JSON 和 audit script are separately retained unchanged in prior-spacer-evidence/, with origins/hashes in its index. They receive zero new control-proof credit.

ACCEPTANCE.json, accepted-module-bindings.json, 和 independent_acceptance_review.json retain exact commands, identities, bindings, scope, 和 counts. preserve_acceptance.py performs receipt preservation only. This operation launched zero Lean processes, recomputed zero trajectories, 和 performed zero seed searches.

## Continuation

The mirrored-six separator 和 newly reported nonzero-control drafts remain outside this fourteen-module gate. Main activation awaits clean integration with the original Adjacency owner. Proof-source ownership is unchanged.
'''
(ROOT / 'README.md').write_text(readme)
current_path = PRODUCT / 'CURRENT.json'
current = json.loads(current_path.read_text())
assert current['latest_accepted_source'] in {BASE, COMMIT}
current.update(latest_accepted_source=COMMIT, accepted_run=51656861380,
    accepted_modules=14, accepted_unique_endpoints=60, new_control_endpoints=6,
    main_activation=metadata['main_activation'], latest_acceptance='integration/ci51656861380/ACCEPTANCE.json')
if current.get('next_source') == 'PostGrowthSecondControls.lean.txt':
    for field in ['next_source', 'next_modules', 'next_endpoints', 'next_status']:
        current.pop(field, None)
current['pending_sources_outside_this_acceptance'] = [
    dict(path='drafts/TripleProductSixSeparation.lean.txt', endpoints=3, status='SOURCE_COMPLETE_UNCOMPILED'),
    dict(path='../P196/Direct196Nongrowth/PostGrowthSecondNonzeroControls.lean.txt',
         status='REPORTED_SOURCE_COMPLETE_UNCOMPILED; acceptance not asserted here'),
]
current_path.write_text(json.dumps(current, indent=2) + '\n')
print(json.dumps(dict(status='preserved', original_entries=192, matched_bindings=191,
    accepted_keys=14, unchanged_prior_modules=13, fresh_official_replays=1,
    archive=metadata['accepted_targets_archive'],
    acceptance_sha256=sha((ROOT / 'ACCEPTANCE.json').read_bytes()),
    review_sha256=sha((ROOT / 'independent_acceptance_review.json').read_bytes()),
    module_bindings_sha256=sha((ROOT / 'accepted-module-bindings.json').read_bytes()),
    current_sha256=sha(current_path.read_bytes())), indent=2))
