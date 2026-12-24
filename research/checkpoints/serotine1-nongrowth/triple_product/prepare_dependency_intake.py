"""Materialize already accepted dependencies. This script never invokes Lean."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
BASE = Path('/workspace/scratch/07e75ec900ea')
REPO = BASE / 'p196'
OUT = BASE / 'triple_product'
OVERLAY = BASE / 'triple_product_lean_overlay'
OWN = REPO / 'research/checkpoints/serotine1-nongrowth'
R10 = Path('/workspace/scratch/8614d5bda595/p196')
R10_CI = R10 / 'research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51643971724'
R11 = Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit')
A6 = Path('/workspace/scratch/5c34843965bc/runtime-recovery/a6/direct196_A6_dependencies_17788453198.zip')
OLD_REPORT = Path('/workspace/scratch/e2a3b61ec171/p196-followup/docs/audit/active_full_92af_verification.json')
FOUNDATION_SOURCE = Path('/workspace/scratch/e2a3b61ec171/p196-followup/lean/P196/Foundations/LychrelDigitSums.lean')
FOUNDATION_CACHE = R10 / 'lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums'
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
EXPECTED_HEAD = 'eeef860bb2141c1f4587a66569a7df6cab7f3d79'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def real_directory(path):
    path.mkdir(parents=True, exist_ok=True)
    for p in (path, *path.parents):
        if p == BASE.parent:
            break
        assert not p.is_symlink(), f'directory symlink rejected: {p}'


def save_bytes(path, data):
    real_directory(path.parent)
    if path.exists():
        assert path.read_bytes() == data, f'conflicting existing file: {path}'
    else:
        with path.open('xb') as f:
            f.write(data)


receipts = {}


def preserve(origin, relative, *, link=False):
    origin = Path(origin)
    data = origin.read_bytes()
    destination = OUT / relative
    real_directory(destination.parent)
    if link and not destination.exists():
        assert not origin.is_symlink()
        os.link(origin, destination)
    else:
        save_bytes(destination, data)
    assert destination.read_bytes() == data
    receipts[relative] = {
        'original_path': str(origin),
        'preserved_path': str(destination),
        'sha256': sha(data),
        'bytes': len(data),
        'method': 'hardlink_unchanged_original' if link else 'byte_identical_copy',
    }
    return relative


def git_snapshot():
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=REPO, env=env)
    return {
        'head': git('rev-parse', 'HEAD').decode().strip(),
        'staged_raw_diff_sha256': sha(git('diff', '--cached', '--raw')),
        'tracked_status_sha256': sha(git('status', '--porcelain=v1', '-uno')),
    }


before = git_snapshot()
assert before['head'] == EXPECTED_HEAD
real_directory(OUT)
real_directory(OVERLAY)

spec = importlib.util.spec_from_file_location('accepted_lean_source_parser', REPO / 'tools/lean_source.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)

data = [
    ('P196.Actual196NongrowthAdjacency.Basic', '8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f', '261ea9044c0aa256a63dd7a5d4b6ff889b7a1bd0f99e8a97fefdff2d4a0f6962', 'r10'),
    ('P196.Actual196NongrowthAdjacency.Profiles', 'b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52', '6cc777bcb4d3fa84844b0d671830d0d9a449eb95fd324dd1124acfcd39e1061d', 'r10'),
    ('P196.Direct196Nongrowth.Scalar', 'b7d1b6d4c2ecd7e5d6b9d4ac57d1843a04691fc4f50fd58e34a63bad3d3f2d0f', '298ead360748d62d012732f1a92b3c37d531aec0df83ef4f2a330393b20cfb2f', 'root'),
    ('P196.Direct196Nongrowth.Profiles', '5c9d42ea30d9b9b4662ddd11aabc5808f5b8465ba1db2c18d28eae42878d9304', '55688a8faa9d431cc4850a48167e214642ffde6d3aa06872451616992a6a1aef', 'root'),
    ('P196.Direct196Nongrowth.Double', '6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd', 'dbb8d8b824abd95dea3ed927db964dc9ffac355ef1ebaed380f2184dd9003a43', 'root'),
    ('P196.Direct196Nongrowth.DoubleProfiles', '72ae2e7bb2a6491aa3eb7faacf80aabbc4e2089a2acbf24498c6b9f78c70a5ca', 'c848d36d3f1986016a46e14c42fa63c0a2ab597c5631d1ecb1553e2866a1de0c', 'root'),
    ('P196.Direct196Nongrowth.Triple', '645e3083b528e40b10d591c3380c97842be105b0f6dfc545d8a1111ffa8208e4', '697eed3668cb4506911d51504f579d030959f370e91ef4f45b9d22082bea1705', 'root_triple'),
    ('P196.Direct196Nongrowth.TripleProfiles', '52ab16942165a7018f5ee518aa9735e1bb6b770cd42c6e9652d054a532e14c31', '4ebd6d30cd23d02fc53768fdf811c00fb9fa3c726e3c690355c6a4856c671dba', 'r11'),
    ('P196.Direct196Nongrowth.Actual', '2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69', 'a1910825f66dd5d64283ec9669558c8e909d8d091992982689a953d78eb7cdf3', 'r11'),
    ('P196.Direct196Nongrowth.ActualFour', '70cc14413a2f3ef7e512f6ff32e7befb3ba053b093ff609a2f27880d0955d654', '570e2a7df2f9c602478ac93f8520b1e6900a934c3b1b70c02546d25c5b1a87fe', 'r11'),
    ('P196.Drafts.Agent3TwoHistory.InverseFibers', '64f4fa5df54d9365b1b3706eceeab3d3f358eb1040a95e3057ac4d9f82806b70', '8215bf2a1e8e5f0c0bcc82d5a7e615ff22fbf9d891bffb8cf210799bf4c32a55', 'a6'),
    ('P196.Drafts.Agent3PrefixContraction.PathCounts', '097bca055334f0e4e9f787dd6d4830347a5c53250e06a1ed06a2d1ebaa981919', '446cfabbe015829a29edef1a05057f4dffd6d7186d329fc6b81ce81e6c205315', 'a6'),
    ('P196.Drafts.Agent3TwoHistory.WordBridge', '1401131cf20bc9edf05af6f28f32fa3dcc83e17bf7660b3a403a8be184ac8659', '69421a532b29ab69db3e1c10fecc01276895f18996d23835c506eed1dfe9ed4b', 'a6'),
    ('P196.Foundations.LychrelDigitSums', 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57', 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4', 'foundation'),
]

modules = {}
for module, source_hash, object_hash, group in data:
    relative = Path(*module.split('.'))
    if group in ('r10', 'a6'):
        source = R10 / 'lean' / relative.with_suffix('.lean')
        obj = R10 / 'lean/.lake/build/lib/lean' / relative.with_suffix('.olean')
    elif group in ('root', 'root_triple'):
        source = OWN / relative.with_suffix('.lean')
        obj = OWN / relative.with_suffix('.olean')
    elif group == 'r11':
        source = R11 / relative.with_suffix('.lean')
        obj = R11 / relative.with_suffix('.olean')
    else:
        source = FOUNDATION_SOURCE
        obj = FOUNDATION_CACHE.with_suffix('.olean')
    source_data, object_data = source.read_bytes(), obj.read_bytes()
    assert sha(source_data) == source_hash, f'source identity changed: {module}'
    assert sha(object_data) == object_hash, f'object identity changed: {module}'
    frozen_source = OUT / 'sources' / relative.with_suffix('.lean')
    save_bytes(frozen_source, source_data)
    destination = OVERLAY / relative.with_suffix('.olean')
    real_directory(destination.parent)
    assert not obj.is_symlink()
    if not destination.exists():
        os.link(obj, destination)
    assert not destination.is_symlink()
    assert sha(destination.read_bytes()) == object_hash
    assert os.path.samestat(obj.stat(), destination.stat())
    modules[module] = {
        'source_sha256': source_hash,
        'object_sha256': object_hash,
        'source_bytes': len(source_data),
        'object_bytes': len(object_data),
        'source_origin': str(source),
        'object_origin': str(obj),
        'frozen_source_path': str(frozen_source),
        'overlay_object_path': str(destination),
        'object_materialization': 'hardlink_to_exact_accepted_object',
        'direct_imports': parser.imports(source_data.decode()),
        'prior_acceptance_group': group,
    }

old_report_ref = preserve(OLD_REPORT, 'receipts/upstream/active_full_92af_verification.json')
assert receipts[old_report_ref]['sha256'] == '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
old_report = read_json(OLD_REPORT)
assert old_report['status'] == 'passed'
old_keys = old_report['phases']['kernel_replay']['accepted_module_keys']
archive_ref = preserve(A6, 'receipts/upstream/direct196_A6_dependencies_17788453198.zip', link=True)
assert receipts[archive_ref]['sha256'] == 'a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1'
with zipfile.ZipFile(A6) as z:
    ledger_bytes = z.read('kernel-replay-ok.json')
    save_bytes(OUT / 'receipts/upstream/original_A6_kernel-replay-ok.json', ledger_bytes)
    ledger = json.loads(ledger_bytes)
    for module, record in modules.items():
        if record['prior_acceptance_group'] != 'a6':
            continue
        stem = 'lean/' + module.replace('.', '/')
        assert sha(z.read(stem + '.lean')) == record['source_sha256']
        object_data, trace_data = z.read(stem + '.olean'), z.read(stem + '.trace')
        assert sha(object_data) == record['object_sha256']
        key = sha(TOOLCHAIN.encode() + object_data + trace_data)
        assert key == ledger[module] == old_keys[module]
        assert old_report['source_modules_sha256'][module] == record['source_sha256']
        trace_relative = 'receipts/upstream/original-traces/' + module.replace('.', '/') + '.trace'
        save_bytes(OUT / trace_relative, trace_data)
        record['acceptance'] = {
            'kind': 'existing_canonical_kernel_acceptance',
            'report': old_report_ref,
            'source_commit': old_report['source_commit'],
            'artifact': archive_ref,
            'archive_source': stem + '.lean',
            'archive_object': stem + '.olean',
            'archive_trace': stem + '.trace',
            'original_trace_path': str(OUT / trace_relative),
            'original_trace_sha256': sha(trace_data),
            'original_accepted_module_key': key,
            'key_matched_original_report_and_archived_ledger': True,
            'new_replay_performed': False,
        }

foundation = modules['P196.Foundations.LychrelDigitSums']
with zipfile.ZipFile(A6) as z:
    foundation_trace_member = 'lean/P196/Foundations/LychrelDigitSums.trace'
    foundation_trace = z.read(foundation_trace_member)
    assert sha(z.read('lean/P196/Foundations/LychrelDigitSums.lean')) == foundation['source_sha256']
    assert sha(z.read('lean/P196/Foundations/LychrelDigitSums.olean')) == foundation['object_sha256']
foundation_key = sha(TOOLCHAIN.encode() + Path(foundation['overlay_object_path']).read_bytes() + foundation_trace)
assert foundation_key == old_keys['P196.Foundations.LychrelDigitSums'] == ledger['P196.Foundations.LychrelDigitSums']
assert old_report['source_modules_sha256']['P196.Foundations.LychrelDigitSums'] == foundation['source_sha256']
foundation_trace_ref = 'receipts/upstream/LychrelDigitSums.original.trace'
save_bytes(OUT / foundation_trace_ref, foundation_trace)
receipts[foundation_trace_ref] = {
    'original_archive_path': str(A6),
    'original_archive_member': foundation_trace_member,
    'preserved_path': str(OUT / foundation_trace_ref),
    'sha256': sha(foundation_trace),
    'bytes': len(foundation_trace),
    'method': 'byte_identical_original_archive_member',
}
foundation_reuse_ref = preserve(OWN / 'foundation_reuse.json', 'receipts/root/foundation_reuse.json')
foundation['acceptance'] = {
    'kind': 'existing_canonical_kernel_acceptance',
    'report': old_report_ref,
    'source_commit': old_report['source_commit'],
    'original_trace_receipt': foundation_trace_ref,
    'original_trace_sha256': sha(foundation_trace),
    'original_accepted_module_key': foundation_key,
    'reuse_receipt': foundation_reuse_ref,
    'key_matched_original_report_and_archived_ledger': True,
    'new_replay_performed': False,
}

r10_refs = {}
for filename in ('artifact-binding.json', 'official-report.json', 'original-ci-artifact.zip'):
    r10_refs[filename] = preserve(R10_CI / filename, 'receipts/r10/' + filename, link=filename.endswith('.zip'))
binding, report = read_json(R10_CI / 'artifact-binding.json'), read_json(R10_CI / 'official-report.json')
assert report['status'] == 'passed'
assert receipts[r10_refs['official-report.json']]['sha256'] == binding['report_sha256']
assert receipts[r10_refs['original-ci-artifact.zip']]['sha256'] == binding['artifact_sha256']
with zipfile.ZipFile(R10_CI / 'original-ci-artifact.zip') as z:
    assert z.read('_temp/r17-adjacency-verification.json') == (R10_CI / 'official-report.json').read_bytes()
    for module, record in modules.items():
        if record['prior_acceptance_group'] != 'r10':
            continue
        b = binding['module_bindings'][module]
        assert sha(z.read(b['archive_source'])) == record['source_sha256'] == b['source_sha256']
        obj, trace = z.read(b['archive_object']), z.read(b['archive_trace'])
        assert sha(obj) == record['object_sha256'] == b['object_sha256']
        assert sha(trace) == b['trace_sha256']
        key = sha(TOOLCHAIN.encode() + obj + trace)
        assert key == b['canonical_replay_key'] == report['phases']['kernel_replay']['accepted_module_keys'][module]
        record['acceptance'] = {
            'kind': 'existing_official_CI_same_object_acceptance',
            'original_receipts': r10_refs,
            'source_commit': report['source_commit'],
            'run_id': binding['run_id'],
            'artifact_id': binding['artifact_id'],
            'archive_source': b['archive_source'],
            'archive_object': b['archive_object'],
            'archive_trace': b['archive_trace'],
            'original_trace_sha256': sha(trace),
            'original_accepted_module_key': key,
            'new_replay_performed': False,
        }

own_manifest_ref = preserve(OWN / 'verification_manifest.json', 'receipts/root/verification_manifest.json')
own_manifest = read_json(OWN / 'verification_manifest.json')
assert receipts[own_manifest_ref]['sha256'] == '493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210'
audit_refs = [preserve(OWN / n, 'receipts/root/' + n) for n in own_manifest['imported_audits']]
for n in own_manifest['imported_audits']:
    assert read_json(OWN / n)['returncode'] == 0
for m in own_manifest['modules']:
    record = modules[m['module']]
    assert m['source_sha256'] == record['source_sha256']
    assert m['object_sha256'] == record['object_sha256']
    original_refs = {}
    for field in ('compile_receipt', 'official_replay_receipt'):
        filename = m[field]
        original_refs[field] = preserve(OWN / filename, 'receipts/root/' + filename)
        receipt = read_json(OWN / filename)
        assert receipt['returncode'] == 0
        for h in ('source_sha256', 'object_sha256'):
            if h in receipt:
                assert receipt[h] == record[h]
    record['acceptance'] = {
        'kind': 'existing_published_source_bound_manual_same_object_acceptance',
        'published_checkpoint_commit': '47acf2bdf443d84f8ba7bb4960ad210441a4765a',
        'manifest': own_manifest_ref,
        'original_receipts': original_refs,
        'imported_audit_receipts': audit_refs,
        'compile_command': read_json(OWN / m['compile_receipt'])['command'],
        'new_replay_performed': False,
        'native_cache_key_created': False,
    }

triple = modules['P196.Direct196Nongrowth.Triple']
triple_refs = {}
for kind, filename in (('compile', 'triple_compile.json'), ('replay', 'triple_official_replay.json'), ('imported_endpoint_audit', 'triple_imported_audit.json')):
    triple_refs[kind] = preserve(OWN / filename, 'receipts/root/' + filename)
    receipt = read_json(OWN / filename)
    assert receipt['returncode'] == 0
    for h in ('source_sha256', 'object_sha256'):
        if h in receipt:
            assert receipt[h] == triple[h]
triple['acceptance'] = {
    'kind': 'existing_source_bound_manual_same_object_acceptance',
    'original_receipts': triple_refs,
    'compile_command': read_json(OWN / 'triple_compile.json')['command'],
    'new_replay_performed': False,
    'native_cache_key_created': False,
}

r11_extra = {}
for n in ('upstream-triple-public-acceptance.json', 'actualtwo-dependency-binding.json', 'checked-five-module-manifest.json'):
    r11_extra[n] = preserve(R11 / 'verification' / n, 'receipts/r11/' + n)
for name in ('Actual', 'TripleProfiles', 'ActualFour'):
    module = 'P196.Direct196Nongrowth.' + name
    record = modules[module]
    stem = name.lower()
    if name == 'Actual':
        filenames = ['actual-compile.json', 'actual-replay-corrected.json', 'actual-import-audit.json']
    else:
        filenames = [stem + '-compile-001.json', stem + '-replay-001.json', stem + '-endpoint-audit-001.json']
    original_refs = []
    for filename in filenames:
        original_refs.append(preserve(R11 / 'verification' / filename, 'receipts/r11/' + filename))
        receipt = read_json(R11 / 'verification' / filename)
        exit_code = receipt.get('exit_code', receipt.get('compile_exit_code'))
        assert exit_code == 0
        for h in ('source_sha256', 'source_after_sha256', 'object_sha256'):
            if h in receipt:
                assert receipt[h] == record['source_sha256' if h.startswith('source') else h]
    compile_receipt = read_json(R11 / 'verification' / filenames[0])
    command = compile_receipt.get('command', compile_receipt.get('compile_command'))
    assert 'warningAsError' not in str(command)
    acceptance = {
        'kind': 'existing_source_bound_manual_same_object_acceptance',
        'original_receipts': original_refs,
        'compile_command': command,
        'warning_as_error_was_enabled': False,
        'new_replay_performed': False,
        'native_cache_key_created': False,
    }
    if name == 'Actual':
        acceptance['original_compile_receipt_status'] = compile_receipt['status']
        acceptance['final_acceptance_basis'] = 'corrected same-object replay exit 0 plus imported endpoint audit exit 0'
        acceptance['published_binding_receipt'] = r11_extra['checked-five-module-manifest.json']
    else:
        summary_filename = stem + '-verification.json'
        acceptance['summary_receipt'] = preserve(R11 / 'verification' / summary_filename, 'receipts/r11/' + summary_filename)
        summary = read_json(R11 / 'verification' / summary_filename)
        assert summary['source_sha256'] == record['source_sha256']
        assert summary['object_sha256'] == record['object_sha256']
        assert summary['status'] == 'COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED'
        for dependency in summary['direct_dependencies']:
            expected = modules[dependency['module']]
            assert dependency['source_sha256'] == expected['source_sha256']
            assert dependency['object_sha256'] == expected['object_sha256']
        for evidence in summary['evidence']:
            assert sha((R11 / evidence['path']).read_bytes()) == evidence['sha256']
    record['acceptance'] = acceptance

external = set()
for module, record in modules.items():
    for dependency in record['direct_imports']:
        if dependency.startswith('P196.'):
            assert dependency in modules, f'missing project dependency: {module} -> {dependency}'
        else:
            external.add(dependency)
assert external <= {'Init', 'Std'}
assert len(list(OVERLAY.rglob('*.olean'))) == 14
assert not any(p.is_symlink() for p in OVERLAY.rglob('*'))
after = git_snapshot()
assert before == after, 'canonical Git state changed while materializing independent intake'
intake = {
    'schema': 'p196-triple-product-existing-dependency-intake-v1',
    'status': 'all_14_project_dependencies_exact_source_object_and_prior_acceptance_bound',
    'purpose': 'Separate dependency overlay for the planned TripleProductComplete target; target absent and uncompiled.',
    'toolchain': TOOLCHAIN,
    'overlay_directory': str(OVERLAY),
    'project_module_count': len(modules),
    'external_standard_library_imports': sorted(external),
    'canonical_state_before': before,
    'canonical_state_after': after,
    'canonical_native_gate': '019 remains queued; this preparation did not start it',
    'native_commands_launched': [],
    'new_kernel_replays_performed': 0,
    'accepted_ledger_created_or_modified': False,
    'dependency_closure_complete': True,
    'directory_symlinks_present': False,
    'source_copy_policy': 'Exact independent source copies; peer sources remain unchanged.',
    'object_policy': 'Read-only reuse by hardlink; verify the recorded object hashes before a future target gate.',
    'original_key_formula': 'SHA256(UTF8(toolchain) || original_olean_bytes || original_trace_bytes)',
    'original_key_scope': 'Only keys already recorded in the original official reports are retained. Manual receipts do not receive native cache keys.',
    'missing_acceptance_or_source_bindings': [],
    'modules': modules,
    'preserved_receipts': receipts,
    'script_sha256': sha(Path(__file__).read_bytes()),
}
target = OUT / 'intake.json'
payload = json.dumps(intake, indent=2, sort_keys=True).encode() + b'\n'
save_bytes(target, payload)
print(json.dumps({
    'status': intake['status'],
    'intake': str(target),
    'intake_sha256': sha(payload),
    'modules': len(modules),
    'receipt_files': len(receipts),
    'overlay': str(OVERLAY),
    'canonical_head': after['head'],
    'native_commands_launched': 0,
}, sort_keys=True))
