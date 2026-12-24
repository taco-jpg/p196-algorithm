#!/usr/bin/env python3
"""Freeze exact prior objects and source-only inputs. Never executes Lean."""
from __future__ import annotations

import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import tarfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
DONOR = Path('/workspace/scratch/ffba608bf883/native_closing_two_new2_0dj5qdry/work')
CHECKER_EXPORT = Path('/workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json')
OFFICIAL_RUNTIME = Path('/workspace/scratch/41adaf5a294f/toolchains/runtime_manifest.json')
SOURCE_HELPER = Path('/workspace/scratch/e2a3b61ec171/p196-followup/tools/lean_source.py')
COMMIT = 'bb8f2ddbeff8de4cb6f0a2a32e89a9b0904aeca8'
PREFIX = 'research/checkpoints/serotine61-head1816-20261224'


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''):
            h.update(b)
    return h.hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')


def pin(path):
    return {'sha256': sha(path), 'bytes': path.stat().st_size}


def main():
    prov = HERE / 'provenance'
    prov.mkdir(exist_ok=True)
    shutil.copyfile(SOURCE_HELPER, HERE / 'lean_source.py')
    spec = importlib.util.spec_from_file_location('lean_source', HERE / 'lean_source.py')
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    plan = json.loads((DONOR / 'plan.json').read_text())
    accepted = json.loads((prov / 'base213_manifest.json').read_text())
    assert sha(prov / 'base213_manifest.json') == '1659210ad8bc33c4dd348e6297b6a28efc5da909ab5c1031986e644034d62290'
    assert sha(prov / 'base213_COMPLETION.json') == '7b99589e2b3f9e551fe9d8fde0eae9c68638bdba606a76f9e250eb45190e035a'
    completion = json.loads((prov / 'base213_COMPLETION.json').read_text())
    assert completion['status'] == 'COMPLETE_EXACT_ACCEPTANCE_PLUS_OFFICIAL_FRAME_COMPATIBILITY'
    assert completion['same_objects_and_evidence_unchanged'] is True
    records = {r['module']: r for r in plan['accepted']}
    selected = {}

    def visit(module):
        if module in selected:
            return
        record = records[module]
        for dep in record['imports']:
            if dep.startswith('P196.'):
                visit(dep)
        selected[module] = record

    for root in ['P196.N76LiteralBridge.PeriodicAdapter', 'P196.N152CarrySeparation.ShortRenewalGate']:
        visit(root)
    assert len(selected) == 74
    pairs = []
    archive_inputs = []
    for module, record in selected.items():
        source = DONOR / 'lean' / record['source_relative']
        obj = DONOR / 'lean' / record['object_relative']
        assert not source.is_symlink() and not obj.is_symlink()
        assert sha(source) == record['source_sha256'] == accepted['modules'][module]['source_sha256']
        assert sha(obj) == record['object_sha256'] == accepted['modules'][module]['object_sha256']
        source_text = source.read_text()
        clean = helper.strip(source_text)
        assert not list(helper.banned_matches(clean)), module
        assert not list(helper.meta_matches(clean)), module
        assert helper.imports(source_text) == record['imports'], module
        out = dict(record)
        out.pop('object_status', None)
        out['source_bytes'] = source.stat().st_size
        out['object_bytes'] = obj.stat().st_size
        out['bundle_source'] = 'dependencies/' + record['source_relative']
        out['bundle_object'] = 'dependencies/' + record['object_relative']
        out['reuse_status'] = 'HASH_IDENTICAL_TO_ORIGINAL_ACCEPTED_213_PAIR'
        out['original_acceptance_record'] = accepted['modules'][module]
        pairs.append(out)
        archive_inputs += [(out['bundle_source'], source), (out['bundle_object'], obj)]

    provenance_sources = {
        'donor_plan.json': DONOR / 'plan.json',
        'donor_intake.json': DONOR / 'intake.json',
        'donor_recovery_receipt.json': Path('/workspace/scratch/ffba608bf883/cloud_checkpoint235/recovery_receipt.json'),
        'official_runtime_archive_manifest.json': OFFICIAL_RUNTIME,
        'prior_checker_export_manifest.json': CHECKER_EXPORT,
        'refresh_canonical_gate.json': Path('/workspace/scratch/d64b00a14a2d/closure_audit/remote_prefix818_validated/canonical_gate.json'),
        'refresh_source_bound_receipt.json': Path('/workspace/scratch/d64b00a14a2d/closure_audit/remote_prefix818_validated/source_bound_receipt.json'),
        'refresh_original_build.json': Path('/workspace/scratch/d64b00a14a2d/closure_audit/root_prefix1817/Refresh.attempt01.build.json'),
        'refresh_original_replay.json': Path('/workspace/scratch/d64b00a14a2d/closure_audit/root_prefix1817/Refresh.attempt01.replay.json'),
        'source_checkpoint_MANIFEST.json': RESEARCH / 'checkpoint/MANIFEST.json',
        'source_checkpoint_source_manifest.json': RESEARCH / 'checkpoint/source_manifest.json',
        'source_checkpoint_independent_precompile_review.json': RESEARCH / 'checkpoint/reviews/independent_precompile_review.json',
    }
    for name, origin in provenance_sources.items():
        shutil.copyfile(origin, prov / name)
    provenance = {}
    for path in sorted(prov.iterdir()):
        if path.is_file():
            provenance[path.name] = pin(path)
            archive_inputs.append(('provenance/' + path.name, path))

    checkpoint_manifest = json.loads((RESEARCH / 'checkpoint/MANIFEST.json').read_text())
    ordered = ['P196.N228RootPrefix1817.Refresh', 'P196.N228Head1816.Data', 'P196.N228Head1816.Transfer']
    ordered += [f'P196.N228Head1816.Certificate{i}' for i in range(6)]
    ordered += ['P196.N228Head1816.Opening']
    targets = []
    available = set(selected)
    for module in ordered:
        rel = 'sources/' + module.replace('.', '/') + '.lean.txt'
        src = RESEARCH / 'checkpoint' / rel
        assert pin(src) == checkpoint_manifest['files'][rel]
        text = src.read_text()
        clean = helper.strip(text)
        assert not list(helper.banned_matches(clean)), module
        assert not list(helper.meta_matches(clean)), module
        imports = helper.imports(text)
        assert all(not dep.startswith('P196.') or dep in available for dep in imports), module
        namespaces = re.findall(r'^\s*namespace\s+(\w+)\s*$', clean, re.M)
        assert len(namespaces) == 1, (module, namespaces)
        theorem_names = re.findall(r'^theorem\s+([\w\x27]+)\b', clean, re.M)
        assert len(theorem_names) == len(re.findall(r'\btheorem\b', clean)), module
        endpoints = [namespaces[0] + '.' + name for name in theorem_names]
        requested = re.findall(r'^#print\s+axioms\s+([\w\x27.]+)\s*$', clean, re.M)
        requested = [name if '.' in name else namespaces[0] + '.' + name for name in requested]
        assert set(endpoints) == set(requested), (module, endpoints, requested)
        record = {'module': module, 'checkpoint_source': rel, 'repository_source': PREFIX + '/' + rel,
                  'materialized_source': module.replace('.', '/') + '.lean',
                  'materialized_object': module.replace('.', '/') + '.olean',
                  'source': pin(src), 'imports': imports, 'endpoints': endpoints,
                  'role': 'existing_dependency_reconstruction' if module.endswith('.Refresh') else 'new_research',
                  'status': 'NOT_EXECUTED'}
        if module.endswith('.Refresh'):
            record['historical_object_reference'] = {
                'sha256': '2b2d4450213375ce6dbba2d042457decdd7d4dcb2b8b08b8493d1044535507b9',
                'bytes': 89480,
                'canonical_commit': '3d371518700d57d38bb72b85242fc3a4f616e8e9',
                'github_run_id': 51590289618, 'github_job_id': 159453677257,
                'artifact_id': 17768949998, 'new_mathematical_credit': False}
        targets.append(record)
        available.add(module)
    assert sum(len(r['endpoints']) for r in targets if r['role'] == 'new_research') == 82

    archive = HERE / 'accepted_dependencies.tar.gz'
    members = {}
    with archive.open('wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0, compresslevel=6) as gz:
            with tarfile.open(fileobj=gz, mode='w|', format=tarfile.USTAR_FORMAT) as tar:
                for name, source in sorted(archive_inputs):
                    p = pin(source)
                    info = tarfile.TarInfo(name)
                    info.size = p['bytes']
                    info.mode = 0o444
                    info.mtime = 0
                    info.uid = info.gid = 0
                    with source.open('rb') as f:
                        tar.addfile(info, f)
                    assert pin(source) == p, source
                    members[name] = p
    runtime = json.loads(OFFICIAL_RUNTIME.read_text())
    checker = json.loads(CHECKER_EXPORT.read_text())
    checker_sources = {}
    for r in checker['files']:
        rel = r['path'].removeprefix('runtime/checker/')
        if r['type'] == 'file' and r['path'].startswith('runtime/checker/') and not rel.startswith('.lake/'):
            checker_sources[rel] = {'sha256': r['sha256'], 'bytes': r['bytes']}
    manifest = {
        'schema': 'p196-serotine61-isolated-hosted-gate/v1',
        'status': 'PREPARED_ONLY_NO_LEAN_EXECUTION', 'repository': 'taco-jpg/p196-algorithm',
        'scope': 'Nine forward N228Head1816 modules plus exact Refresh dependency reconstruction. Not a canonical repository gate.',
        'p196_decided': False, 'source_checkpoint_commit': COMMIT, 'source_checkpoint_prefix': PREFIX,
        'source_checkpoint_manifest': pin(RESEARCH / 'checkpoint/MANIFEST.json'),
        'accepted_dependency_count': 74, 'new_module_count': 9,
        'new_theorem_endpoint_count': 82, 'reconstructed_dependency_count': 1,
        'dependency_compilations_requested': 0, 'dependency_replays_requested': 0,
        'accepted_dependency_materialization': 'Hardlink exact accepted pairs into the same real P196 import root as new targets; preserve the original dependency archive.',
        'dependency_roots': ['P196.N76LiteralBridge.PeriodicAdapter', 'P196.N152CarrySeparation.ShortRenewalGate'],
        'accepted_dependencies': pairs, 'ordered_targets': targets,
        'bundle': {'path': archive.name, **pin(archive), 'members': members},
        'official_runtime': {key: runtime[key] for key in ['release', 'official_asset_id', 'official_url', 'archive', 'version', 'pinned_executables']},
        'official_checker': {
            'repository_url': 'https://github.com/leanprover/lean4checker.git',
            'commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
            'toolchain': 'leanprover/lean4:v4.19.0', 'build_target': 'lean4checker',
            'source_files_from_prior_pinned_export': checker_sources,
            'prior_binary_sha256_for_provenance_only': checker['checker_sha256'],
            'new_binary_policy': 'Build the official pinned target; record the actual resulting executable hash. Do not assert equality with a differently linked prior binary.'},
        'limits': {'cpu_affinity_count': 1, 'cgroup_cpu_quota_us': 100000, 'cgroup_cpu_period_us': 100000,
                   'cgroup_memory_max_bytes': 8 * 1024**3, 'cgroup_swap_max_bytes': 0,
                   'address_space_max_bytes': 8 * 1024**3, 'cpu_seconds_per_process': 1200,
                   'wall_seconds_per_stage': 1200, 'overall_soft_seconds': 19800,
                   'stage_parallelism': 1},
        'axiom_allowlist': ['propext', 'Classical.choice', 'Quot.sound'],
        'provenance': provenance,
        'provenance_origins': {name: str(path) for name, path in provenance_sources.items()},
        'base213_remote_origin': {
            'ref': 'a67a0241560337ff996f8c635a67f29e85d7275f',
            'prefix': 'research/checkpoints/ffba-left-tail-verified52/continuation-root8-canonical-compatibility-20261224',
            'manifest_git_blob': '60791a0448bac0eaec272b589e2b53e069a83dc4',
            'completion_git_blob': '8655bc2ac6348e2a92135b9e1280033986763864'},
        'controls': {name: pin(HERE / name) for name in ['run_gate.py', 'setup_cgroup.py', 'lean_source.py', 'prepare_package.py']},
        'publication': {'branch': 'research/serotine61-head1816-hosted',
                        'workflow_destination': '.github/workflows/serotine61-head1816-hosted.yml',
                        'package_destination': PREFIX + '/hosted'},
    }
    write_json(HERE / 'manifest.json', manifest)
    print(json.dumps({'status': manifest['status'], 'bundle': pin(archive), 'dependencies': len(pairs),
                      'new_modules': 9, 'new_theorem_endpoints': 82, 'native_executions': 0}, indent=2))


if __name__ == '__main__':
    main()
