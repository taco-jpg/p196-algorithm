"""Offline audit of original spacer CI artifacts; no Lean or network invocation."""
import hashlib, io, json, re, zipfile
from pathlib import Path

HERE = Path(__file__).parent
NEW = Path('/tmp/p196-r1-ci-51655356793')
OLD = Path('/tmp/p196-r1-ci-51652366751')
PREFIX = 'research/checkpoints/serotine1-nongrowth/triple_product/'
COMMIT = 'cd1bd530d7239813beba5a57e336c58ba12b22cf'
BASE = '43a57dce326e4b088564bf00740f4cee1aa8398e'
SHA = lambda b: hashlib.sha256(b).hexdigest()

def archive(path, expected):
    raw = path.read_bytes()
    assert SHA(raw) == expected
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        ns = z.namelist()
        assert len(ns) == len(set(ns))
        assert all(not n.startswith('/') and '..' not in Path(n).parts for n in ns)
        return {n: z.read(n) for n in ns}

archive_sha = '7703641289e43dc6bb6ce7ff5c831afcd62181a3f5d86e25174627c61509fdf5'
a = archive(NEW/'original-artifact.zip', archive_sha)
b = archive(OLD/'original-artifact.zip', '5c4010737920303137f7a4f8567670c246af5acffda39f008ec9db3cc7dc9e3c')
binding = json.loads(a['artifact-bindings.json'])
assert len(a) == 170 and len(binding['files']) == 169
assert set(a) == set(binding['files']) | {'artifact-bindings.json'}
assert binding['missing'] == ['lean/lakefile.lean'] and 'lean/lakefile.toml' in a
assert binding['source_commit'] == COMMIT and binding['run_id'] == '51655356793' and binding['run_attempt'] == '1'
for n, row in binding['files'].items():
    assert len(a[n]) == row['bytes'] and SHA(a[n]) == row['sha256'], n
assert {str(p.relative_to(NEW/'artifact')) for p in (NEW/'artifact').rglob('*') if p.is_file()} == set(a)
for n, raw in a.items():
    assert (NEW/'artifact'/n).read_bytes() == raw
assert SHA(a[PREFIX+'spacer_candidate.zip']) == '7edbb28255b087103a99f03787a55784edb62479f930424352d7f6e7beccc887'
assert SHA(a[PREFIX+'spacer_candidate_inputs.json']) == '897ea07414a889cde157aef64c837e286a8cb6e965e1ebbb527dfa93f280bf71'
with zipfile.ZipFile(io.BytesIO(a[PREFIX+'spacer_candidate.zip'])) as z:
    assert z.read('candidate-inputs.json') == a[PREFIX+'spacer_candidate_inputs.json']
    meta = json.loads(z.read('candidate-inputs.json'))
    assert set(z.namelist()) == set(meta['files']) | {'candidate-inputs.json'}
    for n, row in meta['files'].items():
        assert z.read(n) == a[n] and SHA(a[n]) == row['sha256'] and len(a[n]) == row['bytes']
for n in ['canonical_candidate.zip', 'canonical_candidate_inputs.json']:
    assert a[PREFIX+n] == b[PREFIX+n]
assert SHA(a[PREFIX+'canonical_candidate.zip']) == 'df89a3760d3088b4090e86a2777a63dea4f06b7005882037ec03e02b52085933'
old_meta = json.loads(b[PREFIX+'canonical_candidate_inputs.json'])
assert SHA(a['r1-direct196-verification.json']) == '35d41c90c998fe08341e443088f507f342592ed2f84f36a9e710f6cffabe50a6'
r = json.loads(a['r1-direct196-verification.json'])
prior = json.loads(b['r1-direct196-verification.json'])
assert SHA(b['r1-direct196-verification.json']) == meta['accepted_base']['report_sha256'] == '6aef9c3df24ed3708c7a58911bf7e7b6f3ba855f5eb5cd972699f0397e87adc5'
assert r['status'] == prior['status'] == 'passed' and not r['errors']
assert r['source_commit'] == COMMIT and r['base'] == prior['source_commit'] == BASE and r['mode'] == 'changed'
toolchain = a['lean/lean-toolchain'].decode().strip()
assert r['toolchain'] == toolchain == 'leanprover/lean4:v4.19.0'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(r['allowed_axioms']) == allowed
old_modules, new_modules = set(meta['accepted_source_pins']), set(meta['source_pins'])
assert len(old_modules) == 11 and len(new_modules) == 2 and not old_modules & new_modules
modules = old_modules | new_modules
assert old_modules == set(prior['requested_build_modules']) == set(old_meta['source_pins'])
assert set(r['requested_build_modules']) == modules and r['requested_audit_projects'] == ['Direct196Nongrowth']
for phase in r['phases'].values():
    assert phase['status'] == 'passed' and not phase.get('errors', [])
assert r['phases']['build']['returncode'] == 0 and r['phases']['build']['selected_module_count'] == 13
kr = r['phases']['kernel_replay']
assert kr['module_count'] == 13 and kr['requested_replay_count'] == 2 and kr['accepted_unchanged_count'] == 11 and kr['incomplete_count'] == 0
assert kr['batch_size'] == r['kernel_replay_batch_size'] == 1
ledger = json.loads(a['lean/.lake/kernel-replay-ok.json'])
old_ledger = json.loads(b['lean/.lake/kernel-replay-ok.json'])
assert set(ledger) == set(kr['accepted_module_keys']) == modules and set(old_ledger) == old_modules
module_bindings = {}
for m in sorted(modules):
    row = (meta['accepted_source_pins'] if m in old_modules else meta['source_pins'])[m]
    src = a[row['path']]
    stem = 'lean/.lake/build/lib/lean/' + m.replace('.', '/')
    obj, trace = a[stem+'.olean'], a[stem+'.trace']
    assert SHA(src) == row['sha256'] == r['source_modules_sha256'][m]
    key = SHA(toolchain.encode() + obj + trace)
    assert key == ledger[m] == kr['accepted_module_keys'][m]
    if m in old_modules:
        assert src == b[row['path']] and obj == b[stem+'.olean'] and trace == b[stem+'.trace']
        assert key == old_ledger[m] == prior['phases']['kernel_replay']['accepted_module_keys'][m]
    module_bindings[m] = {'source_sha256':SHA(src),'object_sha256':SHA(obj),'trace_sha256':SHA(trace),'accepted_key':key,'unchanged_from_first_accepted_gate':m in old_modules}
reg = json.loads(a['lean/registry.d/Direct196Nongrowth.json'])['Direct196Nongrowth']
old_reg = json.loads(b['lean/registry.d/Direct196Nongrowth.json'])['Direct196Nongrowth']
eps = reg['endpoints']
assert len(eps) == len(set(eps)) == len(reg['endpoint_modules']) == 54
assert set(reg['endpoint_modules']) == set(eps) and set(reg['endpoint_modules'].values()) == set(reg['modules']) == modules
assert eps[:46] == old_reg['endpoints'] and all(reg['endpoint_modules'][e] == m for e,m in old_reg['endpoint_modules'].items())
new_eps = {e for row in meta['source_pins'].values() for e in row['endpoints']}
assert set(eps[46:]) == new_eps and len(new_eps) == 8
assert set(r['endpoint_audits']) == {'Direct196Nongrowth'}
aud = r['endpoint_audits']['Direct196Nongrowth']
assert aud['requested'] == eps and set(aud['observed_axioms']) == set(eps) and r['phases']['axioms']['endpoint_entries_checked'] == 54
for e, axioms in aud['observed_axioms'].items():
    assert len(axioms) == len(set(axioms)) and set(axioms) <= allowed, e
print('Primary artifact bindings, source pins, 13 keys and 54 endpoint audits checked.')

# Imported project dependencies retain their original, pre-existing acceptances.
intake_path = Path('/workspace/scratch/07e75ec900ea/triple_product/intake.json')
intake_raw = intake_path.read_bytes()
assert SHA(intake_raw) == '5871ac373c847abc5ea5d022ee6da23fb73954a42ff316661c470dc8cfc89a5e'
intake = json.loads(intake_raw)
external = {m:row for m,row in intake['modules'].items() if not m.startswith('P196.Direct196Nongrowth.')}
assert len(external) == 6
external_bindings = {}
original_reports = {}
for receipt in ['receipts/upstream/active_full_92af_verification.json', 'receipts/r10/official-report.json']:
    rec = intake['preserved_receipts'][receipt]
    raw = Path(rec['preserved_path']).read_bytes()
    assert len(raw) == rec['bytes'] and SHA(raw) == rec['sha256']
    original_reports[receipt] = json.loads(raw)
for m,row in sorted(external.items()):
    acc = row['acceptance']
    report_name = acc.get('report') or acc['original_receipts']['official-report.json']
    original = original_reports[report_name]
    stem = 'lean/.lake/build/lib/lean/' + m.replace('.', '/')
    source_path = 'lean/' + m.replace('.', '/') + '.lean'
    src, obj, trace = a[source_path], a[stem+'.olean'], a[stem+'.trace']
    key = SHA(toolchain.encode() + obj + trace)
    assert SHA(src) == row['source_sha256'] == original['source_modules_sha256'][m]
    assert SHA(obj) == row['object_sha256'] and SHA(trace) == acc['original_trace_sha256']
    assert key == acc['original_accepted_module_key'] == original['phases']['kernel_replay']['accepted_module_keys'][m]
    assert src == b[source_path] and obj == b[stem+'.olean'] and trace == b[stem+'.trace']
    assert m not in ledger
    external_bindings[m] = {'source_sha256':SHA(src), 'object_sha256':SHA(obj), 'trace_sha256':SHA(trace), 'original_accepted_key':key, 'original_report':report_name, 'original_report_sha256':intake['preserved_receipts'][report_name]['sha256'], 'original_source_commit':original['source_commit'], 'fresh_replay_claimed':False, 'present_in_current_13_module_ledger':False}
all_modules = modules | set(external)
assert len(all_modules) == 19
for m in sorted(all_modules):
    lib = 'lean/.lake/build/lib/lean/' + m.replace('.', '/')
    ir = 'lean/.lake/build/ir/' + m.replace('.', '/')
    source_path = 'lean/' + m.replace('.', '/') + '.lean'
    assert all(lib+ext in a for ext in ['.olean','.olean.hash','.ilean','.ilean.hash','.trace'])
    assert all(ir+ext in a for ext in ['.c','.c.hash'])
    for line in a[source_path].decode().splitlines():
        if line.startswith('import '):
            for imp in line.removeprefix('import ').split('--')[0].split():
                assert not imp.startswith('P196.') or imp in all_modules, (m,imp)

# Exact controls, genuine cache restoration, and official output correspondence.
control_pins = {
    'tools/verify.py':'825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
    'tools/lean_source.py':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
    'lean/lakefile.toml':'e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647',
    'lean/lean-toolchain':'55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea',
    PREFIX+'hosted_spacer_preflight.py':'d97bfca8129fde5c6c9704a3fc2ca0f119b2c6e9ea40780535f4c40ac6214d34',
    PREFIX+'collect_hosted_spacer_evidence.py':'e4edca252f04ed1af5e3d07365310b266da9aaa3c867cfd45ea30a42f1e32401',
    '.github/workflows/research-r1-direct196-verify.yml':'dc4daabf285f2b32b37c6303557f048de6d99ee11c8c73ed0bb5739a09db11c3'}
for n,h in control_pins.items():
    assert SHA(a[n]) == h, n
for n in ['tools/verify.py','tools/lean_source.py','lean/lakefile.toml','lean/lean-toolchain','lean/lake-manifest.json']:
    assert a[n] == b[n], n
assert r['verification_script_sha256'] == control_pins['tools/verify.py']
assert r['verification_support_sha256'] == {'lean_source.py':control_pins['tools/lean_source.py']}
assert r['compiler_version'] == 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)'
workflow = a['.github/workflows/research-r1-direct196-verify.yml'].decode()
for text in ['contents: read','BASE_COMMIT: '+BASE,'EXPECTED_PARENT: '+BASE,'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','ulimit -v 8388608','ulimit -t 1200','timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT"','cancel-in-progress: false','include-hidden-files: true']:
    assert text in workflow, text
log = a['r1-direct196-verification.log'].decode()
assert SHA(a['r1-direct196-verification.log']) == '541f2fbbac07ae6864f2134ab3de6938410b09bc80f323020e2da3264d7cd41c'
for text in ['2 new/changed Lean file(s), 0 removed module(s); building 13 module(s); auditing 1 project(s)', '[kernel replay] 13 module(s); 11 unchanged since lean4checker last accepted them; 2 to re-check', '[kernel replay] 2 chunk(s) of up to 1 modules, 1 at a time', '[axioms] 54 endpoints checked', 'ALL CHECKS PASSED (changed files only, against '+BASE+')']:
    assert text in log, text
assert 'sorryAx' not in log
# Official imported audit results are retained in the JSON report. The unchanged
# verifier does not echo that entire subprocess output into its concise log.
# Compare every visible build-time print, including all eight new endpoints.
visible_build_axioms = {}
for hit in re.finditer(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    endpoint = hit.group(1)
    if endpoint in aud['observed_axioms']:
        visible_build_axioms[endpoint] = [x.strip() for x in (hit.group(2) or '').split(',') if x.strip()]
        assert visible_build_axioms[endpoint] == aud['observed_axioms'][endpoint], endpoint
assert new_eps <= set(visible_build_axioms)
for dest,src in [('official-report.json','r1-direct196-verification.json'), ('official-verifier.log','r1-direct196-verification.log'), ('artifact-bindings.json','artifact-bindings.json')]:
    assert (HERE/dest).read_bytes() == a[src]
job_raw = (HERE/'job.log').read_bytes()
assert SHA(job_raw) == 'ec57f471bef4af2294f524591fe6ec8c0667a1d151732a2fd4a237dfca4c5940'
job = job_raw.decode()
cache_key = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-'+BASE+'-51652366751-1'
assert 'Cache restored from key: '+cache_key in job
assert '[kernel replay] 13 module(s); 11 unchanged since lean4checker last accepted them; 2 to re-check' in job
assert '[axioms] 54 endpoints checked' in job
run = json.loads((HERE/'hosted_run.json').read_bytes())
assert run['id'] == 51655356793 and run['head_sha'] == COMMIT and run['run_attempt'] == 1
assert run['status'] == 'completed' and run['conclusion'] == 'success'

# A separate base-ref recreation run reused all old acceptances. It is no new credit.
duplicate_raw = (HERE/'duplicate-base-recreation-job.log').read_bytes()
assert SHA(duplicate_raw) == 'b0b7cdb2ad6cb07dd7258968c80b63e0d518835e12b8121beadf2df443a4f297'
duplicate_log = duplicate_raw.decode()
assert '[kernel replay] 11 module(s); 11 unchanged since lean4checker last accepted them; 0 to re-check' in duplicate_log
assert '[axioms] 46 endpoints checked' in duplicate_log
assert duplicate_raw != job_raw
duplicate_run = json.loads((HERE/'duplicate-base-recreation-run.json').read_bytes())
assert duplicate_run['id'] == 51655353873 and duplicate_run['head_sha'] == BASE
assert duplicate_run['status'] == 'completed' and duplicate_run['conclusion'] == 'success'

review = {
    'schema':'p196-independent-artifact-review-v1',
    'status':'passed',
    'review_method':'Offline comparison of original uploaded archive, extracted members, saved original reports, original object and trace bytes, frozen source packets, unchanged verifier output, and original dependency receipts. No Lean, kernel, native, CI or network command is invoked by this audit script.',
    'source_commit':COMMIT, 'base_commit':BASE,
    'run_id':51655356793, 'run_attempt':1, 'job_id':159671602359, 'artifact_id':17796256798,
    'artifact_path':str(NEW/'original-artifact.zip'), 'artifact_sha256':archive_sha,
    'artifact_bytes':(NEW/'original-artifact.zip').stat().st_size,
    'archive_member_count':len(a), 'checked_binding_count':len(binding['files']),
    'all_extracted_members_byte_identical':True, 'missing_optional_file':binding['missing'],
    'actual_Lake_configuration_present':'lean/lakefile.toml',
    'original_report_sha256':SHA(a['r1-direct196-verification.json']),
    'original_verifier_log_sha256':SHA(a['r1-direct196-verification.log']),
    'original_job_log_sha256':SHA(job_raw),
    'original_run_json_sha256':SHA((HERE/'hosted_run.json').read_bytes()),
    'script_sha256':SHA(Path(__file__).read_bytes()), 'toolchain':toolchain,
    'key_formula':'SHA256(UTF8(toolchain.strip()) || exact original .olean bytes || exact original .trace bytes)',
    'selected_modules':13, 'new_source_builds_reported_by_actual_log':2,
    'fresh_official_replays_in_original_CI':2, 'unchanged_cached_official_acceptances':11,
    'all_old_eleven_sources_objects_and_traces_byte_identical_to_first_gate':True,
    'original_ledger_has_exactly_13_current_project_keys':True,
    'genuine_cache_key_restored':cache_key,
    'registered_and_imported_endpoint_count':54,
    'old_endpoint_count_preserved':46, 'new_endpoint_count':8,
    'visible_build_prints_matching_official_import_audit':len(visible_build_axioms),
    'allowed_axioms':sorted(allowed), 'endpoint_owners':reg['endpoint_modules'],
    'observed_imported_axioms':aud['observed_axioms'],
    'current_module_bindings':module_bindings,
    'original_dependency_intake_path':str(intake_path),
    'original_dependency_intake_sha256':SHA(intake_raw),
    'six_external_dependencies':external_bindings, 'project_import_closure_count':19,
    'all_19_modules_preserve_real_source_olean_ilean_trace_hash_sidecars_and_c_output':True,
    'protected_control_hashes':control_pins,
    'verifier_parser_Lake_toolchain_manifest_unchanged_from_first_gate':True,
    'new_spacer_packet_sha256':SHA(a[PREFIX+'spacer_candidate.zip']),
    'new_spacer_manifest_sha256':SHA(a[PREFIX+'spacer_candidate_inputs.json']),
    'original_eleven_source_packet_sha256':SHA(a[PREFIX+'canonical_candidate.zip']),
    'registry_sha256':SHA(a['lean/registry.d/Direct196Nongrowth.json']),
    'duplicate_base_recreation_run':{
        'run_id':51655353873,'source_commit':BASE,'status':'completed','conclusion':'success',
        'cached_acceptances':11,'fresh_replays':0,'imported_endpoint_count':46,
        'job_log_sha256':SHA(duplicate_raw),
        'credit':'No new source or theorem acceptance; retained separately as duplicate transport evidence.'
    },
    'native_commands_launched':[], 'new_kernel_replays_performed_by_reviewer':0,
    'ledger_created_or_modified_by_reviewer':False, 'mismatches':[],
    'scope_limits':[
        'This review confirms artifact identity and correspondence to original official verifier acceptance; it is not another kernel execution.',
        'The complete 54 imported axiom results are checked in the official JSON; the concise verifier log includes their total plus only a suffix of build diagnostics.',
        'The original report global registry and source-tree digests describe the complete hosted checkout; the selected artifact does not reconstruct that entire tree.',
        'The six inherited dependency keys are checked against their original official reports and exact object/trace bytes. They are absent from the current 13-key ledger; no keys were added.',
        'The accepted theorems concern local and coherent profile restrictions. This record does not claim a proof or disproof of the full P196 conjecture.',
        'The product-only eighteen-nine-eighteen witness is not asserted to be an ordinary 196 orbit realization.'
    ]
}
assert review['artifact_bytes'] == 7253878
out = HERE/'independent_acceptance_review.json'
out.write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':review['status'],'review':str(out),'review_sha256':SHA(out.read_bytes()),'script_sha256':review['script_sha256'],'members':170,'bindings':169,'accepted_keys':13,'imported_endpoints':54,'original_external_keys':6,'native_commands_launched':0},indent=2))
