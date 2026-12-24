"""Preserve original accepted CI evidence; no Lean or graph execution."""
import hashlib
import json
from pathlib import Path
import shutil
import zipfile

ROOT = Path(__file__).resolve().parent
SOURCE = Path('/tmp/p196-r1-ci-51655356793/artifact')
sha = lambda b: hashlib.sha256(b).hexdigest()
report_bytes = (SOURCE / 'r1-direct196-verification.json').read_bytes()
assert sha(report_bytes) == '35d41c90c998fe08341e443088f507f342592ed2f84f36a9e710f6cffabe50a6'
report = json.loads(report_bytes)
assert report['status'] == 'passed' and report['errors'] == []
registry = json.loads((SOURCE / 'lean/registry.d/Direct196Nongrowth.json').read_text())['Direct196Nongrowth']
modules = registry['modules']
assert len(modules) == 13 and len(registry['endpoints']) == 54
replay = report['phases']['kernel_replay']
assert replay['accepted_unchanged_count'] == 11 and replay['requested_replay_count'] == 2
ledger = json.loads((SOURCE / 'lean/.lake/kernel-replay-ok.json').read_text())
bindings = {}
for module in modules:
    stem = module.replace('.', '/')
    src = (SOURCE / ('lean/' + stem + '.lean')).read_bytes()
    obj = (SOURCE / ('lean/.lake/build/lib/lean/' + stem + '.olean')).read_bytes()
    trace = (SOURCE / ('lean/.lake/build/lib/lean/' + stem + '.trace')).read_bytes()
    key = sha(report['toolchain'].encode() + obj + trace)
    assert key == replay['accepted_module_keys'][module] == ledger[module]
    assert sha(src) == report['source_modules_sha256'][module]
    bindings[module] = dict(source_sha256=sha(src), source_bytes=len(src),
        object_sha256=sha(obj), object_bytes=len(obj), trace_sha256=sha(trace),
        original_report_and_ledger_key=key,
        endpoints={e: report['endpoint_audits']['Direct196Nongrowth']['observed_axioms'][e]
                   for e in registry['endpoints'] if registry['endpoint_modules'][e] == module})

def keep(name):
    if name in {'r1-direct196-verification.json', 'r1-direct196-verification.log',
                'artifact-bindings.json', 'lean/registry.d/Direct196Nongrowth.json',
                'lean/.lake/kernel-replay-ok.json', 'lean/lean-toolchain',
                'lean/lakefile.toml', 'lean/lake-manifest.json', 'tools/verify.py',
                'tools/lean_source.py', '.github/workflows/research-r1-direct196-verify.yml'}:
        return True
    if name.startswith('research/checkpoints/serotine1-nongrowth/triple_product/'):
        return True
    return any(name.startswith(p) for p in
               ('lean/P196/Direct196Nongrowth/',
                'lean/.lake/build/lib/lean/P196/Direct196Nongrowth/',
                'lean/.lake/build/ir/P196/Direct196Nongrowth/'))

selected = sorted(str(p.relative_to(SOURCE)) for p in SOURCE.rglob('*')
                  if p.is_file() and keep(str(p.relative_to(SOURCE))))
archive = ROOT / 'accepted-targets.zip'
with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name in selected:
        z.write(SOURCE / name, name)
    z.write(ROOT / 'job.log', 'original-hosted-job.log')
    z.write(ROOT / 'duplicate-base-recreation-job.log', 'duplicate-base-recreation-job.log')
for src, dst in [('r1-direct196-verification.json', 'official-report.json'),
                 ('r1-direct196-verification.log', 'official-verifier.log'),
                 ('artifact-bindings.json', 'artifact-bindings.json')]:
    shutil.copyfile(SOURCE / src, ROOT / dst)
(ROOT / 'accepted-module-bindings.json').write_text(json.dumps(bindings, indent=2, sort_keys=True) + '\n')
metadata = dict(
    status='ACCEPTED_CANONICAL_CHANGED_SOURCE_GATE', p196='UNRESOLVED',
    source_commit='cd1bd530d7239813beba5a57e336c58ba12b22cf',
    base='43a57dce326e4b088564bf00740f4cee1aa8398e', run_id=51655356793,
    job_id=159671602359, run_attempt=1, artifact_id=17796256798,
    original_artifact_sha256='7703641289e43dc6bb6ce7ff5c831afcd62181a3f5d86e25174627c61509fdf5',
    original_artifact_bytes=7253878, original_report_sha256=sha(report_bytes),
    original_log_sha256=sha((SOURCE / 'r1-direct196-verification.log').read_bytes()),
    command='timeout 1200 python3 tools/verify.py --changed 43a57dce326e4b088564bf00740f4cee1aa8398e --report-json "$RUNNER_TEMP/r1-direct196-verification.json"',
    selected_modules=13, new_source_modules=2, fresh_kernel_replays=2,
    inherited_canonical_replays=11, incomplete_replays=0, audited_endpoints=54,
    new_endpoints=8, allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    accepted_targets_archive=dict(file='accepted-targets.zip', members=len(selected)+2,
                                  sha256=sha(archive.read_bytes()), bytes=archive.stat().st_size),
    archive_scope='Exact selected target sources, objects, traces and original receipts. Full original artifact has170 files; six external dependencies retain previous exact acceptance receipts.',
    new_mathematics='Every complete three-layer low-guard product path excludes6,9^k,6 for every k. The same physical actual196 four-nongrowth-to-palindrome profile inherits the exclusion. Literal18,9,18 remains a graph path, so the analogous18 assertion would be false at this predicate scope.',
    actual_scope='Canonical original decimal orbit, all four actual terminal carries zero, and actual fourth palindrome; no all-time orbit196 avoidance follows.',
    duplicate_recreation=dict(run_id=51655353873, source_commit='43a57dce326e4b088564bf00740f4cee1aa8398e', status='completed/success', fresh_kernel_replays=0, inherited_replays=11, new_credit=0, cause='Creating the absent ref at an old accepted source emitted an unintended push. Browser cancellation transport unavailable. Original logs retained; future absent-ref creates use new reviewed candidate directly.'),
    main_activation='Pending clean integration with original accepted Adjacency project; this is not a main acceptance claim.')
(ROOT / 'ACCEPTANCE.json').write_text(json.dumps(metadata, indent=2, sort_keys=True) + '\n')
current = dict(p196='UNRESOLVED', latest_accepted_source=metadata['source_commit'],
               accepted_run=51655356793, accepted_modules=13, accepted_unique_endpoints=54,
               new_spacer_endpoints=8, earlier_product_endpoints=23,
               next_source='PostGrowthSecondControls.lean.txt', next_modules=1, next_endpoints=6,
               next_status='SOURCE_COMPLETE_UNCOMPILED', local019='withdrawn unused',
               main_activation=metadata['main_activation'])
(ROOT.parent.parent / 'CURRENT.json').write_text(json.dumps(current, indent=2) + '\n')
print(json.dumps(metadata, indent=2))
