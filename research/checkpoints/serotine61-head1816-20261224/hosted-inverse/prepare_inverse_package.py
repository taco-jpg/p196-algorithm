#!/usr/bin/env python3
"""Freeze the independent inverse gate without executing Lean or uploading data."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
FROZEN = Path('/tmp/r61-inverse-q9oq452d')
CHECKPOINT = BASE / 'inverse_checkpoint'
D64 = Path('/workspace/scratch/d64b00a14a2d')
RESTORED = Path('/workspace/scratch/p196_d64b_recovery_20261223/restored/sources')


def pin(path):
    return {'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'bytes': path.stat().st_size}


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def main():
    spec = importlib.util.spec_from_file_location('lean_source', HERE / 'lean_source.py')
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    initial = json.loads((FROZEN / 'manifest.json').read_text())
    continuation = json.loads((FROZEN / 'continuation_manifest.json').read_text())
    assert pin(FROZEN / 'manifest.json') == continuation['inherited_manifest']
    assert pin(FROZEN / 'continuation_manifest.json')['sha256'] == 'f83bfac517428ac309b3a6141386bace04b2039ac9162799deed9e68f15f119a'
    base_manifest = json.loads((BASE / 'hosted-repair1/manifest.json').read_text())
    pairs = {record['module']: record for record in base_manifest['accepted_dependencies']}
    target_root = CHECKPOINT / 'inverse'
    target_root.mkdir(parents=True, exist_ok=True)
    freezes = []
    for name in ['manifest.json', 'continuation_manifest.json']:
        shutil.copyfile(FROZEN / name, target_root / name)
        freezes.append({'path': 'inverse/' + name, **pin(target_root / name)})
    records = {}

    def add(module, source, relative, role, expected=None):
        if expected is not None:
            assert pin(source) == expected, module
        destination = CHECKPOINT / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        assert pin(source) == pin(destination)
        text = destination.read_text()
        clean = helper.strip(text)
        assert not list(helper.banned_matches(clean)) and not list(helper.meta_matches(clean)), module
        namespace = re.findall(r'^namespace\s+([\w.]+)\s*$', clean, re.M)
        assert len(namespace) == 1, module
        names = re.findall(r'^(?:(private|protected)\s+)?theorem\s+([\w\x27]+)\b', clean, re.M)
        assert len(names) == len(re.findall(r'\btheorem\b', clean)), module
        public = [namespace[0] + '.' + name for visibility, name in names if visibility != 'private']
        private = [namespace[0] + '.' + name for visibility, name in names if visibility == 'private']
        records[module] = {'module': module, 'checkpoint_source': relative,
                           'repository_source': base_manifest['source_checkpoint_prefix'] + '/' + relative,
                           'materialized_source': module.replace('.', '/') + '.lean',
                           'materialized_object': module.replace('.', '/') + '.olean',
                           'source': pin(destination), 'source_origin': str(source),
                           'imports': helper.imports(text), 'endpoints': public,
                           'private_helper_user_names': private,
                           'public_theorem_count': len(public), 'private_theorem_count': len(private),
                           'role': role, 'status': 'NOT_EXECUTED',
                           'private_helper_policy': 'Preserve private visibility. Full-module official replay checks every private proof; imported public endpoint audits include transitive private-helper axiom dependencies.'}
    old_order = ['P196.N228ClosingPrefix.Core', 'P196.N228ClosingPair1814.Scalar', 'P196.N228ClosingPair1814.Core']
    historical = {
        old_order[0]: {'sha256': '7d9c2dd2b4ff47c18f8382c837b05bfece0c7781f2bd82d31fc2c828de7b9cee', 'bytes': 705520},
        old_order[1]: {'sha256': 'd25e2d8b2b66d23240cbe86ad5ec614433ccc83930db5ddcb04a2d79e237d1d7'},
        old_order[2]: {'sha256': '7731b0babd9931ae060c446cf6535969bd6da854863157b829eb6529321130d0'}}
    for module in old_order:
        rel = module.replace('.', '/')
        add(module, RESTORED / (rel + '.lean'), 'inverse/accepted_dependencies/' + rel + '.lean.txt', 'existing_dependency_reconstruction')
        records[module]['historical_object_reference'] = {**historical[module], 'new_mathematical_credit': False}
    for freeze in [initial, continuation]:
        for name, expected in freeze['files'].items():
            if not name.endswith('.lean.txt'):
                continue
            module = 'P196.N228ClosingPair1816.' + name.removesuffix('.lean.txt')
            assert module not in records
            add(module, FROZEN / name, 'inverse/' + name, 'new_research', expected)
    assert len(records) == 13
    assert sum(len(r['endpoints']) for r in records.values() if r['role'] == 'new_research') == 44
    assert sum(len(r['private_helper_user_names']) for r in records.values() if r['role'] == 'new_research') == 22
    available = set(pairs)
    order = []

    def visit(module):
        if module in available:
            return
        assert module in records, 'Missing frozen dependency: ' + module
        for dep in records[module]['imports']:
            if dep.startswith('P196.'):
                visit(dep)
        order.append(module)
        available.add(module)

    for module in old_order:
        visit(module)
    for module in sorted(records):
        visit(module)
    assert order[:3] == old_order
    assert all(not module.startswith('P196.N228Head1816.') for module in order)
    provenance = HERE / 'provenance'
    provenance.mkdir(exist_ok=True)
    proof_files = {
        'closing_prefix_recovery.json': D64 / 'entry_construction/dependency_recovery/closing_prefix_core_recovery.completed.json',
        'closing_prefix_binding.json': D64 / 'closure_audit/root_prefix1817/closing_core_artifact_recovery_binding.json',
        'closing_prefix_build.json': D64 / 'entry_construction/verification_unique/P196_N228ClosingPrefix_Core.strict.build.json',
        'closing_prefix_replay.json': D64 / 'entry_construction/verification_unique/P196_N228ClosingPrefix_Core.strict.replay.json',
        'closing_pair1814_gate.json': D64 / 'closing_pair1814/formal_gate.json'}
    for name in ['Scalar', 'Core']:
        for stage in ['build', 'replay']:
            proof_files[f'closing_pair1814_{name}_{stage}.json'] = D64 / f'closing_pair1814/{name}.strict02.{stage}.json'
    extra_provenance = {}
    for name, source in proof_files.items():
        shutil.copyfile(source, provenance / name)
        assert pin(source) == pin(provenance / name)
        extra_provenance['provenance/' + name] = pin(provenance / name)
    prefix_proof = json.loads((provenance / 'closing_prefix_recovery.json').read_text())
    assert prefix_proof['source_sha256'] == records[old_order[0]]['source']['sha256']
    assert prefix_proof['recovered_olean_sha256'] == historical[old_order[0]]['sha256']
    for name, module in [('Scalar', old_order[1]), ('Core', old_order[2])]:
        build = json.loads((provenance / f'closing_pair1814_{name}_build.json').read_text())
        replay = json.loads((provenance / f'closing_pair1814_{name}_replay.json').read_text())
        assert build['exit_code'] == replay['exit_code'] == 0
        assert build['source_sha256'] == records[module]['source']['sha256']
        assert build['olean_sha256'] == historical[module]['sha256']
    manifest = dict(base_manifest)
    for name in ['source_checkpoint_manifest', 'source_checkpoint_commit', 'prior_failed_execution', 'dependency_compilations_requested', 'dependency_replays_requested']:
        manifest.pop(name, None)
    manifest.update(schema='p196-serotine61-independent-inverse-gate/v1',
        status='PREPARED_ONLY_NO_LEAN_EXECUTION',
        scope='Ten frozen N228ClosingPair1816 inverse modules plus three exact old-source dependency reconstructions. Independent of the new forward gate. Not a canonical repository gate.',
        inherited_initial_checkpoint_commit='bb8f2ddbeff8de4cb6f0a2a32e89a9b0904aeca8',
        source_checkpoint_manifests=freezes, new_module_count=10,
        new_theorem_endpoint_count=44, new_private_helper_count=22,
        reconstructed_dependency_count=3, accepted_dependency_compilations_requested=0,
        accepted_dependency_replays_requested=0, reconstruction_compilations_requested=3,
        ordered_targets=[records[module] for module in order], additional_provenance=extra_provenance,
        private_api_changes=False, native_preparation_processes=0,
        publication={'branch': 'research/serotine61-head1816-hosted',
                     'workflow_destination': '.github/workflows/serotine61-head1816-inverse.yml',
                     'package_destination': base_manifest['source_checkpoint_prefix'] + '/hosted-inverse'},
        controls={name: pin(HERE / name) for name in ['run_gate.py', 'setup_cgroup.py', 'lean_source.py', 'prepare_inverse_package.py']})
    manifest['bundle'] = dict(base_manifest['bundle'])
    manifest['bundle']['path'] = '../hosted/accepted_dependencies.tar.gz'
    manifest['bundle']['artifact_path'] = 'inputs/accepted_dependencies.tar.gz'
    manifest['bundle']['existing_git_blob'] = 'd1a35d3dbfa8edf26865ee2a202110e5959f7546'
    write_json(HERE / 'manifest.json', manifest)
    write_json(HERE / 'source_intake_manifest.json', {
        'status': 'EXACT_FROZEN_SOURCES_NO_NATIVE_EXECUTION',
        'local_checkpoint_root': str(CHECKPOINT),
        'publication_checkpoint_prefix': base_manifest['source_checkpoint_prefix'],
        'files': {str(path.relative_to(CHECKPOINT)): pin(path) for path in sorted(CHECKPOINT.rglob('*')) if path.is_file()},
        'new_modules': 10, 'new_public_theorems': 44, 'new_private_helpers': 22,
        'old_source_reconstructions': 3, 'original74_bundle_reused': True,
        'unfrozen_tailcarry_excluded': True, 'forward_dependencies': [],
        'native_processes': 0, 'remote_mutations': 0})
    print(json.dumps({'status': 'PREPARED_NO_NATIVE_EXECUTION', 'manifest': pin(HERE / 'manifest.json'),
                      'new_modules': 10, 'new_public_endpoints': 44, 'new_private_helpers': 22,
                      'old_reconstructions': 3, 'checkpoint_root': str(CHECKPOINT)}, indent=2))


if __name__ == '__main__':
    main()
