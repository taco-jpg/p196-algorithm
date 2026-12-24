from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
GATE = ROOT / 'artifact/gate'
sha = lambda b: hashlib.sha256(b).hexdigest()
gitsha = lambda b: hashlib.sha1(('blob ' + str(len(b)) + '\0').encode() + b).hexdigest()
load = lambda p: json.loads(p.read_text())
checks = []

def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)

archive = ROOT / 'artifact17800857807.zip'
ab = archive.read_bytes()
check('original ZIP full recorded digest and byte count', len(ab) == 6962650 and sha(ab) == '1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4')
artifact_metadata = next(x for x in load(ROOT / 'workflow_artifacts.json')['artifacts'] if x['id'] == 17800857807)
check('saved actual GitHub artifact metadata', artifact_metadata['digest'] == 'sha256:' + sha(ab) and artifact_metadata['size_in_bytes'] == len(ab) and artifact_metadata['workflow_run']['id'] == 51667924997 and artifact_metadata['workflow_run']['head_sha'] == '5c91efaa8a89c92c6259fc3d3906b508b424cdac')
inventory = []
with zipfile.ZipFile(archive) as z:
    entries = [x for x in z.infolist() if not x.is_dir()]
    check('96 unique original ZIP members', len(entries) == len({x.filename for x in entries}) == 96)
    for e in entries:
        p = PurePosixPath(e.filename)
        check('safe member: ' + e.filename, not p.is_absolute() and '..' not in p.parts and '\\' not in e.filename)
        b = z.read(e)
        check('exact original member: ' + e.filename, (ROOT / 'artifact' / p).read_bytes() == b)
        inventory.append({'path': e.filename, 'bytes': len(b), 'sha256': sha(b), 'git_blob_sha': gitsha(b)})

rb = (GATE / 'receipt.json').read_bytes(); r = json.loads(rb)
pb = (GATE / 'pins.json').read_bytes(); pins = json.loads(pb)
check('actual receipt identity', sha(rb) == 'ef267b5acca03d1997c262990f36c0e0a7a71fa6233ec9117859d4e28603b689')
check('actual workflow identity', r['workflow_run'] == '51667924997' and r['workflow_commit'] == '5c91efaa8a89c92c6259fc3d3906b508b424cdac')
check('clock-only terminal PASS', r['status'] == 'R70_CLOCK_GATE_PASSED' and r['all_requested_module_gates_passed'] and r['profile'] == 'clock' and r['candidate_module_count'] == r['audited_declaration_count'] == 1)
check('exact gate pins', sha(pb) == r['pins_sha256'])
check('all17 frozen packet bindings', len(pins['prepared_files']) == 17 and all(sha((GATE / 'frozen_packet' / p).read_bytes()) == h for p, h in pins['prepared_files'].items()))
check('actual runner identity', sha((GATE / 'frozen_packet' / r['runner_file']).read_bytes()) == r['runner_sha256'])

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
axre = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
def axioms(s):
    rows = [(x.group(1), [a.strip() for a in (x.group(2) or '').split(',') if a.strip()]) for x in axre.finditer(s)]
    check('unique imported axiom names', len(rows) == len(dict(rows)))
    return dict(rows)

steps = {s['label']: s for s in r['steps']}
check('exactly12 native stages', len(steps) == len(r['steps']) == 12)
last_end = None
for s in r['steps']:
    check('actual exit0: ' + s['label'], s['exit'] == 0 and s['status'] == 'PASSED')
    check('original log binding: ' + s['label'], sha((GATE / 'logs' / (s['label'] + '.log')).read_bytes()) == s['log_sha256'])
    check('native limits: ' + s['label'], s['limits'] == {'address_space_bytes': 8589934592, 'cpu_seconds': 600, 'kernel_processes': 1, 'stack_bytes': 67108864, 'wall_seconds': 600})
    if last_end is not None:
        check('sequential stages: ' + s['label'], last_end <= s['started_at_utc'])
    last_end = s['finished_at_utc']

def fresh(row, spec, prefix, object_dir):
    m = row['module']; b = (GATE / 'frozen_packet' / spec['source_file']).read_bytes()
    ob = (GATE / object_dir / Path(*m.split('.')).with_suffix('.olean')).read_bytes()
    check('exact source: ' + m, len(b) == spec['source_bytes'] and sha(b) == spec['source_sha256'] == row['source_sha256'])
    check('same emitted/replayed/audited object: ' + m, row['same_object'] and sha(ob) == row['object_sha256_before_replay'] == row['object_sha256_after_replay'] == row['object_sha256_after_audit'])
    check('module accepted: ' + m, row['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED')
    st = {k: steps[prefix + '_' + k] for k in ['compile', 'replay', 'imported_audit']}
    cmd = st['compile']['command']; stem = m.replace('.', '/')
    check('strict compile target: ' + m, '-j1' in cmd and '-DwarningAsError=true' in cmd and '-o' in cmd and cmd[-1].endswith('/' + stem + '.lean') and cmd[cmd.index('-o') + 1].endswith('/' + stem + '.olean'))
    check('exact nonempty checker target: ' + m, len(st['replay']['command']) == 2 and st['replay']['command'][1] == m and st['replay']['command'][0].endswith('/runtime/lean4checker'))
    ax = axioms((GATE / 'logs' / (prefix + '_imported_audit.log')).read_text())
    check('complete actual axiom audit: ' + m, set(ax) == set(spec['audited_endpoints']) and ax == row['axioms'] and all(set(a) <= allowed for a in ax.values()))
    harness = (GATE / 'frozen_packet' / spec['audit_file']).read_text()
    check('exact imported harness target: ' + m, harness.splitlines()[0] == 'import ' + m and set(re.findall(r'^#print axioms (\S+)', harness, re.M)) == set(spec['audited_endpoints']))
    return {'module': m, 'source_sha256': sha(b), 'source_bytes': len(b), 'object_sha256': sha(ob), 'object_bytes': len(ob), 'axioms': ax, 'stage_exits': [st[k]['exit'] for k in ['compile', 'replay', 'imported_audit']], 'commands': {k: v['command'] for k, v in st.items()}}

target = fresh(r['modules'][0], pins['modules'][0], 'clock_00_P196Research70.BDeltaOneClockResidue', 'candidate_objects')
original_source = (ROOT / 'artifact/release_check/frozen_packet' / pins['modules'][0]['source_file']).read_bytes()
check('original intended theorem source unchanged', original_source == (GATE / 'frozen_packet' / pins['modules'][0]['source_file']).read_bytes() and sha(original_source) == 'f6a68fb67ea8d487ec4e8062df9b20a859440780b0f53ff71439b1503cd19bdf' and gitsha(original_source) == '509c2fb34e4ebc5ab5b5fb0688ce77e23229bae9')
full92 = load(GATE / 'original_metadata/accepted_full92af/verification.json')
check('original full92af acceptance', full92['status'] == 'passed' and not full92['errors'])
specs = {s['module']: s for s in pins['legacy_modules']}; recovered = []
for row in r['legacy_modules']:
    if row['status'] != 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED':
        continue
    m = row['module']; s = specs[m]
    check('original legacy source/key: ' + m, full92['source_modules_sha256'][m] == s['source_sha256'] and full92['phases']['kernel_replay']['accepted_module_keys'][m] == s['accepted_kernel_key'])
    check('legacy has no new mathematical credit: ' + m, row['new_mathematical_credit'] is False)
    prefix = next(x['label'][:-8] for x in r['steps'] if x['label'].endswith(m + '_compile'))
    recovered.append(fresh(row, s, prefix, 'legacy_objects'))
check('3 unchanged recoveries/40 original endpoint audits', len(recovered) == 3 and sum(len(x['axioms']) for x in recovered) == 40)
c = r['legacy_cache_restore']
check('recorded standard cache action no match', c['status'] == 'STANDARD_CACHE_ACTION_NO_MATCH' and c['action'] == 'actions/cache/restore@v4' and c['action_outcome'] == 'success' and c['recovery_authorized_by_actual_no_match'] and not c['connector_cache_api_used'])

tp = pins['accepted_temporal_carrier']; tb = (GATE / 'frozen_packet' / tp['file']).read_bytes()
check('exact original Temporal carrier', len(tb) == tp['bytes'] and sha(tb) == tp['sha256'] and gitsha(tb) == tp['git_blob'])
td = {}
with zipfile.ZipFile(GATE / 'frozen_packet' / tp['file']) as z:
    for kind, spec in tp['members'].items():
        b = z.read(spec['path']); td[kind] = b
        check('Temporal original member: ' + kind, len(b) == spec['bytes'] and sha(b) == spec['sha256'])
temporal = next(x for x in r['legacy_modules'] if x['module'] == tp['module'])
tk = sha(pins['toolchain'].encode() + td['object'] + td['trace'])
check('Temporal original accepted key', tk == temporal['accepted_kernel_key'] == specs[tp['module']]['accepted_kernel_key'])
check('Temporal0 new native stages', (GATE / 'legacy_objects/P196/Agent119EightFamilies/TemporalResidues.olean').read_bytes() == td['object'] and not temporal['recompiled'] and not temporal['replayed'] and temporal['imported_audit_compilations'] == 0 and not any('TemporalResidues' in s['label'] for s in r['steps']))

before = r['dependency_snapshot_before_native']; after = r['dependency_snapshot_after_native']
removed = sorted(set(before) - set(after)); changed = sorted(k for k in before if k in after and before[k] != after[k]); added = sorted(set(after) - set(before))
check('all241 original bindings unchanged', len(before) == 241 and len(after) == 247 and not removed and not changed)
check('exact6 recovered additions', added == sorted(x['module'].replace('.', '/') + ext for x in recovered for ext in ['.lean', '.olean']))
a6 = load(GATE / 'original_metadata/accepted_A6/verification.json'); g12 = load(GATE / 'original_metadata/accepted_Gate12/direct196-e764-verification.json')
a6_ledger = load(GATE / 'original_metadata/accepted_A6/kernel-replay-ok.json')
a6_binding = load(GATE / 'original_metadata/accepted_A6/native_replay_ledger_binding.json')
check('A6 original complete ledger binding', a6_binding['status'] == 'EXACT_OFFICIAL_LEDGER_COPY' and a6_binding['entries_created_or_modified'] is False and a6_binding['ledger_sha256'] == sha((GATE / 'original_metadata/accepted_A6/kernel-replay-ok.json').read_bytes()) and a6_binding['report_sha256'] == sha((GATE / 'original_metadata/accepted_A6/verification.json').read_bytes()))
expected_before = {}
for row in r['accepted_dependencies']:
    sr = next(x for x in row['files'] if x['path'].endswith('.lean'))
    old = a6 if row['evidence'] == 'A6 original ledger' else g12
    keys = a6_ledger if row['evidence'] == 'A6 original ledger' else old['phases']['kernel_replay']['accepted_module_keys']
    check('original accepted dependency: ' + row['module'], old['status'] == 'passed' and old['source_modules_sha256'][row['module']] == sr['sha256'] and keys[row['module']] == row['accepted_kernel_key'])
    for f in row['files']:
        key = f['path'].removeprefix('lean/'); expected_before[key] = f['sha256']
        check('original snapshot binding: ' + key, before.get(key) == f['sha256'])

origin = Path('/workspace/scratch/37786516200e/p196_formalizer70/verification/results/r13_51662260380/artifact')
components = []
for row in r['accepted_components']:
    m = row['module']; directory = GATE / 'component_provenance/accepted_R13_r13_647' / row.get('evidence_prefix', '')
    crb = (directory / 'receipt.json').read_bytes(); cr = json.loads(crb)
    expected = row.get('evidence_receipt_sha256', pins['accepted_R13']['artifacts']['r13_647']['receipt_sha256'])
    check('original component receipt: ' + m, sha(crb) == expected)
    old = next(x for x in cr['modules'] if x['module'] == m)
    check('component PASS within retained failed aggregate: ' + m, cr['status'] == 'FAILED' and old['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and old['same_object'])
    ob = (GATE / 'accepted_component_objects' / Path(*m.split('.')).with_suffix('.olean')).read_bytes(); sb = (origin / row['source_file']).read_bytes()
    check('exact original component source/object: ' + m, len(sb) == row['source_bytes'] and sha(sb) == row['source_sha256'] == old['source_sha256'] and len(ob) == row['object_bytes'] and sha(ob) == row['object_sha256'] == old['object_sha256_before_replay'] == old['object_sha256_after_replay'] == old['object_sha256_after_audit'])
    cs = {s['label']: s for s in cr['steps']}
    for kind, label in row['steps'].items():
        s = cs[label]
        check('original component native stage: ' + label, s['exit'] == 0 and s['status'] == 'PASSED' and sha((directory / (label + '.log')).read_bytes()) == s['log_sha256'])
    ax = axioms((directory / (row['steps']['imported_audit'] + '.log')).read_text())
    check('original component imported audit: ' + m, ax == old['axioms'] == row['axioms'] and all(set(a) <= allowed for a in ax.values()))
    expected_before[m.replace('.', '/') + '.lean'] = sha(sb); expected_before[m.replace('.', '/') + '.olean'] = sha(ob)
    components.append({'module': m, 'source_sha256': sha(sb), 'object_sha256': sha(ob), 'receipt_sha256': sha(crb), 'original_run': cr['workflow_run'], 'original_commit': cr['workflow_commit'], 'original_audits': len(ax), 'new_native_stages': 0})
for ext, kind in [('.lean', 'source'), ('.olean', 'object'), ('.trace', 'trace')]:
    expected_before[tp['module'].replace('.', '/') + ext] = sha(td[kind])
check('complete before namespace matches accepted inputs', before == expected_before)

runtime = load(GATE / 'runtime_provenance/execution.json'); manifest = load(GATE / 'runtime_provenance/MANIFEST.json')
rfb = (GATE / 'runtime_provenance/runtime-files.json').read_bytes(); rf = json.loads(rfb); rp = pins['runtime']; rr = r['runtime_reuse']
check('runtime original manifest', sha((GATE / 'runtime_provenance/MANIFEST.json').read_bytes()) == rp['manifest_sha256'])
check('runtime original files identity', sha(rfb) == rp['runtime_files_sha256'] == manifest['files']['runtime-files.json']['sha256'])
check('runtime original execution identity', sha((GATE / 'runtime_provenance/execution.json').read_bytes()) == manifest['files']['execution.json']['sha256'])
check('official compiler/checker identity bindings', runtime['compiler_sha256'] == rr['compiler_sha256'] == rp['compiler_sha256'] == rf['compiler_sha256'] and runtime['checker_sha256'] == rr['checker_sha256'] == rp['checker_sha256'] == manifest['files']['runtime/lean4checker']['sha256'] and runtime['checker_commit'] == rr['checker_source_commit'] == rp['checker_source_commit'])
check('original checker source bundle', sha((GATE / 'runtime_provenance/lean4checker-source.bundle').read_bytes()) == rr['checker_bundle_sha256'] == rp['checker_bundle_sha256'])
check('official4.19 runtime reused', not rr['runtime_rebuilt'] and not rr['checker_rebuilt'] and runtime['compiler_version'] == 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)')
check('new proof and recovery counts', r['native_processes_started'] == 12 and r['proof_module_compilations'] == r['mathematical_module_replays'] == 1 and r['legacy_recovery_compilations'] == r['legacy_recovery_replays'] == 3 and r['original_dependency_compilations'] == r['original_dependency_replays'] == r['accepted_research_dependency_compilations'] == r['accepted_research_dependency_replays'] == 0)
check('scientific scope boundaries', not r['canonical_whole_project_pass'] and not r['p196_proved_or_disproved'] and not r['padded_middle_acceptance_claimed'] and not r['aggregate_R13_acceptance_claimed'] and not r['legacy_new_mathematical_credit'])

archive_summary = {'artifact_id': 17800857807, 'bytes': len(ab), 'sha256': sha(ab), 'git_blob_sha': gitsha(ab), 'member_count': 96}
review = {'schema': 'p196-r70-clock-independent-original-evidence-review-v1', 'status': 'ORIGINAL_SCOPED_ACCEPTANCE_CONFIRMED', 'reviewer': '/root/canonical_integration', 'review_native_processes_started': 0,
 'original_workflow_run': r['workflow_run'], 'original_workflow_commit': r['workflow_commit'], 'original_archive': archive_summary,
 'receipt': {'bytes': len(rb), 'sha256': sha(rb), 'git_blob_sha': gitsha(rb)}, 'target': target, 'legacy_recoveries': recovered, 'legacy_audit_count': 40,
 'temporal_original_reuse': {'source_sha256': sha(td['source']), 'object_sha256': sha(td['object']), 'trace_sha256': sha(td['trace']), 'accepted_key': tk, 'new_native_stages': 0},
 'dependency_snapshots': {'before_count': 241, 'after_count': 247, 'changed': changed, 'removed': removed, 'added': added, 'all_original_bindings_unchanged': True, 'whole_dictionary_equality': before == after},
 'original_research_components': components, 'runtime_identity': rr, 'successful_checks': len(checks),
 'check_names': [x for x in checks if not x.startswith(('safe member:', 'exact original member:', 'original snapshot binding:', 'original accepted dependency:'))],
 'verification_scope': 'One new clock endpoint plus3 unchanged legacy recoveries. Temporal and2 original researcher13 components reused. No whole-project, padded-middle or P196 resolution claim.',
 'audit_qualification': 'The clock imported harness contains only #print axioms. Intended type is bound by unchanged1971-byte sourcef6; no explicit expected-type example is claimed.',
 'runtime_qualification': 'Current run identities match preserved original runtime receipt, manifest, file list and checker source bundle. Review invoked no compiler/checker.'}
(ROOT / 'original_member_inventory.json').write_text(json.dumps({'schema': 'original-artifact-member-inventory-v1', 'archive': archive_summary, 'files': inventory}, indent=2) + '\n')
(ROOT / 'independent_review.json').write_text(json.dumps(review, indent=2) + '\n')
print(json.dumps({'status': review['status'], 'checks': len(checks), 'review_sha256': sha((ROOT / 'independent_review.json').read_bytes()), 'review_bytes': (ROOT / 'independent_review.json').stat().st_size, 'inventory_sha256': sha((ROOT / 'original_member_inventory.json').read_bytes()), 'archive': archive_summary, 'target_source_sha256': target['source_sha256'], 'target_object_sha256': target['object_sha256'], 'target_axioms': target['axioms'], 'dependency_snapshots': review['dependency_snapshots']}, indent=2))
