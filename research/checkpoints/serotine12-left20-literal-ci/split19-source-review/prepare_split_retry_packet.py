from pathlib import Path
import ast
import base64
import hashlib
import json
import shutil
import subprocess
import sys

ROOT = Path('/workspace/scratch/a43c7950c7f3')
WORK = ROOT / 'lean-work'
STAGE = ROOT / 'certificate-ci-stage'
PACKET_REL = Path('research/checkpoints/serotine12-left20-literal-ci')
PACKET = STAGE / PACKET_REL
SPLIT = WORK / 'evidence/NineteenLiteralSplit'
FAILED = WORK / 'evidence/ci-run-51651576541'
BASE = '8de146372a0bdedcb4528087f7d92e80eec42ac0'
PARENT = '5ba14339a654cd9d65ab014ab88abe692dac0640'
TREE = 'cacf90fe3652d9c53cff941b557dfae84af797d2'
EXTRA_PARENT = '2b7a5aec5ab97147cba0322d704d7ed07af43612'
ARCHIVE = 'serotine12-left20-literal-51651576541-1.zip'
ARCHIVE_SHA = '2a713693cdf8411ac1bc44c2cb06179f196c184bd2943cd4327fee0b4e152fdf'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + '\n')

spec = json.loads((PACKET / 'inputs.json').read_text())
old_spec = WORK / 'split_retry_preparation_original_inputs.json'
if not old_spec.exists():
    shutil.copyfile(PACKET / 'inputs.json', old_spec)
else:
    spec = json.loads(old_spec.read_text())
assert spec['base'] == BASE
assert len(spec['all_existing_accepted_sources_unchanged']) == 125
for entry in spec['all_existing_accepted_sources_unchanged'].values():
    assert sha(STAGE / entry['path']) == entry['sha256'], entry['path']
for path, expected in spec['unchanged_policy_sha256'].items():
    assert sha(STAGE / path) == expected, path
helper_pins = {
    'run_verification.py': 'e3ad3c66d0e2f229f487e790b0448bb18cf1c6c44f66a6bf3674efa7cf99508c',
    'check_inputs.py': 'a39ae6955fc093839d2b5bc7c71ed0d0161a34313851323d47de3371c5a417f1',
}
for name, expected in helper_pins.items():
    assert sha(PACKET / name) == expected, name
workflow = STAGE / '.github/workflows/serotine12-left20-literal-ci.yml'
assert sha(workflow) == '2a487f2d12b19dd57f4685c09bc9c6d722aebaadf25c463a25e3e92c6ad59a0f'

manifest = json.loads((SPLIT / 'manifest.json').read_text())
assert manifest['module_count'] == 21 and manifest['endpoint_count'] == 24
modules = sorted(manifest['modules'])
new_sources = []
for module in modules:
    entry = manifest['modules'][module]
    source = Path(entry['path'])
    assert sha(source) == entry['source_sha256'], module
    relative = Path('lean') / Path(*module.split('.')).with_suffix('.lean')
    target = STAGE / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    new_sources.append(str(relative))
assert sha(STAGE / 'lean/P196/NeutralNineBoundaryClock/NineteenLiteral/Certificate.lean') == '1205cf5c12eee4aed8cba313748966aa20f9585634741eb7e571a1efc12bf7b1'
assert sha(STAGE / 'lean/P196/NeutralNineBoundaryClock/NineteenLiteral/Exclusion.lean') == '7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926'

old_registry = 'lean/registry.d/NeutralNineNineteenLiteralExclusion.json'
new_registry = 'lean/registry.d/NeutralNineNineteenLiteralCertificate.json'
(STAGE / old_registry).unlink(missing_ok=True)
shutil.copyfile(SPLIT / 'registry-fragment.json', STAGE / new_registry)
registry = json.loads((STAGE / new_registry).read_text())['NeutralNineNineteenLiteralCertificate']
assert sorted(registry['modules']) == modules
assert sorted(registry['roots']) == modules
assert len(registry['endpoints']) == len(set(registry['endpoints'])) == 24
assert set(registry['endpoint_modules']) == set(registry['endpoints'])
assert set(registry['endpoint_modules'].values()) == set(modules)

archive_map = []
def copy_record(source, relative):
    target = STAGE / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    assert sha(source) == sha(target)
    archive_map.append({'source': str(source), 'published_path': str(relative),
                        'sha256': sha(target), 'bytes': target.stat().st_size})

for source in sorted(SPLIT.rglob('*')):
    if not source.is_file() or '__pycache__' in source.parts:
        continue
    relative = source.relative_to(SPLIT)
    if relative.suffix == '.lean':
        relative = Path(str(relative) + '.txt')
    copy_record(source, PACKET_REL / 'split19-source-review' / relative)

failure_files = [ARCHIVE, 'artifact_metadata.json', 'input_check.json', 'inputs.json',
                 'job.log', 'local_failure_receipt.json', 'native_process_watchdog.json',
                 'verification.json', 'verification.log', 'wrapper_receipt.json']
assert sha(FAILED / ARCHIVE) == ARCHIVE_SHA
assert (FAILED / ARCHIVE).stat().st_size == 591433
for name in failure_files:
    copy_record(FAILED / name, PACKET_REL / 'ci-run-51651576541' / name)
for name in ['Certificate', 'Exclusion']:
    relative = Path('source/lean/P196/NeutralNineBoundaryClock/NineteenLiteral') / (name + '.lean.txt')
    copy_record(FAILED / relative, PACKET_REL / 'ci-run-51651576541' / relative)
copy_record(WORK / 'split_retry_baseline_receipt.json', PACKET_REL / 'split19-source-review/published-baseline-receipt.json')
copy_record(Path(__file__), PACKET_REL / 'split19-source-review/prepare_split_retry_packet.py')
save(PACKET / 'SPLIT_RETRY_ARCHIVE_MAP.json', archive_map)

sys.path.insert(0, str(STAGE / 'tools'))
from lean_source import imports, strip
todo = modules[:]
closure = {}
while todo:
    module = todo.pop()
    if module in closure:
        continue
    relative = Path('lean') / Path(*module.split('.')).with_suffix('.lean')
    path = STAGE / relative
    assert path.is_file(), module
    closure[module] = {'path': str(relative), 'sha256': sha(path)}
    todo.extend(x for x in imports(strip(path.read_text())) if x.startswith('P196.'))
closure = dict(sorted(closure.items()))
assert len(closure) == 141
accepted = spec['all_existing_accepted_sources_unchanged']
reused = set(closure) - set(modules)
assert len(reused) == 120
for module in reused:
    assert closure[module] == accepted[module], module
review_closure = json.loads((SPLIT / 'source-closure.json').read_text())
assert set(closure) == set(review_closure)
for module, entry in closure.items():
    assert entry['sha256'] == review_closure[module]['source_sha256'], module

spec.update({
    'status': 'SPLIT_21_MODULE_LITERAL_CERTIFICATE_PENDING_NATIVE_GATE_TRANSPORT_BLOCKED',
    'P196_verdict': 'UNRESOLVED',
    'base': BASE,
    'branch': None,
    'source_parent': PARENT,
    'source_parent_tree': TREE,
    'additional_checkpoint_parent': EXTRA_PARENT,
    'scope': 'Nineteen separate fixed-coefficient all-76-phase original follows228 kernel decisions, symbolic full-domain assembly, and three unchanged physical exclusion consumers. All21 modules remain unverified. The accepted six modules are not reselected.',
    'target_modules': modules,
    'gate_only_new_modules': modules,
    'source_changes': 21,
    'registered_endpoint_count': 24,
    'new_lean_sources': new_sources,
    'source_closure': closure,
    'reused_dependency_source_hashes_matching_reference': 120,
    'native_attempt_status': 'Previous monolithic numerical certificate FAILED actual canonical build with INTERNAL PANIC: out of memory, run51651576541/job159659269985,43.049407393s. No new objects/replay/audit. Split21 candidate is SOURCE_ONLY_UNELABORATED; no new native process has run.',
    'numerical_certificate_status': 'SPLIT_CANDIDATE_PENDING_NATIVE_KERNEL_DECISION',
    'cache_scope_status': 'Exact key genuinely saved by accepted run51648398273. Both temporary refs and PR491 are retired. Current cache reachability is UNVERIFIED; no new cache hit is claimed.',
    'transport_status': 'BLOCKED_PENDING_GENUINE_COORDINATED_EXECUTION_ROUTE',
    'ci_event': None,
    'ci_base_branch': None,
    'checkout_ref': None,
    'historical_transport': {'workflow_path': '.github/workflows/serotine12-left20-literal-ci.yml',
        'pull_request': 491, 'source_branch': 'research/serotine12-left20-literal-ci-20261224',
        'base_branch': 'research/serotine9-neutral-left20-leaving-ci-20261224',
        'status': 'RETIRED_NO_ACTIVE_TRIGGER_AUTHORIZED', 'workflow_bytes_unchanged': True},
    'merge_policy': 'Immutable source/evidence publication only. No remote mutation or CI trigger authorized by this packet. Organizer must provide a genuine coordinated route before execution.',
    'previous_monolithic_failed_run': {'run_id': 51651576541, 'job_id': 159659269985,
        'artifact_id': 17794852382, 'source_commit': PARENT,
        'status': 'FAILED_NOT_ACCEPTED', 'diagnostic': 'INTERNAL PANIC: out of memory',
        'elapsed_seconds': 43.049407393, 'new_objects': 0, 'kernel_replay_performed': False,
        'endpoint_axiom_audit_performed': False, 'artifact_sha256': ARCHIVE_SHA,
        'evidence_directory': str(PACKET_REL / 'ci-run-51651576541')},
    'registry_migration': {'removed_pending_fragment': old_registry, 'new_fragment': new_registry,
        'reason': 'Replace one5-endpoint pending project with one21-module24-endpoint pending project; no duplicate endpoint ownership.'},
})
hashes = spec['file_sha256']
hashes.pop(old_registry, None)
for relative in new_sources + [new_registry]:
    hashes[relative] = sha(STAGE / relative)
for entry in archive_map:
    hashes[entry['published_path']] = entry['sha256']
hashes[str(PACKET_REL / 'SPLIT_RETRY_ARCHIVE_MAP.json')] = sha(PACKET / 'SPLIT_RETRY_ARCHIVE_MAP.json')
spec['file_sha256'] = dict(sorted(hashes.items()))
save(PACKET / 'inputs.json', spec)

# Intent-to-add only exposes the exact pending source delta to the unchanged input helper.
subprocess.run(['git', 'add', '--sparse', '-N', '--', *new_sources], cwd=STAGE, check=True)
for relative, expected in spec['unchanged_policy_sha256'].items():
    assert sha(STAGE / relative) == expected
for name, expected in helper_pins.items():
    assert sha(PACKET / name) == expected
for path in [PACKET / 'run_verification.py', PACKET / 'check_inputs.py', Path(__file__)]:
    ast.parse(path.read_text(), filename=str(path))
assert not list((PACKET / 'split19-source-review').rglob('*.lean'))
assert not list((PACKET / 'ci-run-51651576541').rglob('*.lean'))
save(WORK / 'split_retry_preparation_summary.json', {
    'status': 'PREPARED_SOURCE_ONLY_STATIC_CHECK_PENDING', 'stage_root': str(STAGE),
    'source_parent': PARENT, 'source_tree': TREE, 'additional_parent': EXTRA_PARENT,
    'verification_base': BASE, 'target_modules': modules, 'endpoint_count': 24,
    'source_closure': len(closure), 'unchanged_accepted_sources': len(accepted),
    'reused_accepted_imports': len(reused), 'policy_files_unchanged': 6,
    'helper_sha256': helper_pins, 'source_archive_files': len(archive_map),
    'native_invocations': 0, 'remote_mutations': 0,
    'transport_status': spec['transport_status'],
})
print(json.dumps({'prepared_targets': 21, 'endpoints': 24, 'actual_closure': len(closure),
                  'accepted_pins_unchanged': len(accepted), 'archived_files': len(archive_map),
                  'transport': spec['transport_status']}))
