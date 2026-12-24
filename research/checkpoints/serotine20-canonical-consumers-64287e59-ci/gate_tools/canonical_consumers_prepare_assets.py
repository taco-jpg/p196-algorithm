#!/usr/bin/env python3
"""Freeze only existing accepted import identities; never launch proof tools."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
import zipfile

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/755d05633518')
OUT = ROOT / 'evidence/canonical-consumers'
CORE = Path('/tmp/p196-r20-complete-core-010-run02')
CORE_MODULE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CompleteCore'
TOOLCHAIN = 'leanprover/lean4:v4.19.0'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path, expected=None):
    path = Path(path)
    assert not any(p.is_symlink() for p in [path, *path.parents]), str(path)
    raw = path.read_bytes()
    if expected is not None:
        assert digest(raw) == expected, str(path)
    return raw


def pin(path, expected=None):
    raw = read(path, expected)
    return {'storage': 'file', 'path': str(path), 'sha256': digest(raw), 'bytes': len(raw)}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    actual_path = ROOT / 'evidence/actual_dependency_reuse/manifest.json'
    actual_pin = pin(actual_path, '253d3d3a560a8f1a5cd830e07960153e7e27eb9857ecd08a153ee4883f521060')
    actual = json.loads(read(actual_path))
    bridge_path = ROOT / 'evidence/canonical_padding/existing_bridge_dependencies.json'
    bridge_pin = pin(bridge_path, '6181e6ca88d69a594bb1d8a85cd0ad20ce2b427f2efc80121b5bd4d6c64146d1')
    bridge = json.loads(read(bridge_path))
    original_pin = pin(Path(bridge['original_acceptance']['path']), bridge['original_acceptance']['sha256'])
    original = json.loads(read(original_pin['path']))
    report_path = ROOT / 'evidence/actual_dependency_reuse/serotine8-original-verification.json'
    report_pin = pin(report_path, '1cd8440a725bfe3b8dee39fb2a1213c8b7e493fd660a64d8657da90b0674fcaf')
    report = json.loads(read(report_path))
    archive_pin = pin(Path(bridge['archive_path']), bridge['archive_sha256'])
    grouping_path = OUT / 'grouping-map.json'
    grouping_pin = pin(grouping_path, '39a2a8e574e6b6afaa04659fb445b45bc096f6c4aff3500cc33fad1ad3bd1561')
    grouping = json.loads(read(grouping_path))
    scanner = ROOT / 'evidence/gate_tools/lean_source.py'
    read(scanner, '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
    spec = importlib.util.spec_from_file_location('consumer_intake_source', scanner)
    policy = importlib.util.module_from_spec(spec); spec.loader.exec_module(policy)
    modules = {}
    for name in actual['available_accepted_modules']:
        row = actual['modules'][name]
        files = {kind: pin(Path(value['path']), value['sha256']) for kind, value in row['overlay_files'].items()}
        source = read(files['source']['path']); obj = read(files['object']['path'])
        assert policy.imports(source.decode()) == row['imports']
        acceptance = dict(row['acceptance'])
        if 'trace' in files:
            key = digest(TOOLCHAIN.encode() + obj + read(files['trace']['path']))
            if name in original['source_modules_sha256'] and original['source_modules_sha256'][name] == digest(source):
                assert key == original['phases']['kernel_replay']['accepted_module_keys'][name]
                acceptance.update(kind='original_full_92af', original_accepted_kernel_key=key)
            else:
                assert report['source_modules_sha256'][name] == digest(source)
                assert key == report['phases']['kernel_replay']['accepted_module_keys'][name]
                acceptance.update(kind='serotine8_gate3', accepted_kernel_key=key)
        elif name == 'P196.Direct196History010.Canonical':
            acceptance['kind'] = 'researcher26_isolated_canonical'
        else:
            assert name in {'P196.Actual196NongrowthAdjacency.Basic', 'P196.Actual196NongrowthAdjacency.Profiles'}
            acceptance['kind'] = 'peer_profiles_legacy_receipt'
        modules[name] = {'module': name, 'files': files, 'imports': row['imports'], 'acceptance': acceptance}
    with zipfile.ZipFile(archive_pin['path']) as archive:
        for name, row in bridge['modules'].items():
            payload = {}; files = {}
            for kind in ['source', 'object', 'trace']:
                member = row['archive_' + kind + '_member']; raw = archive.read(member)
                assert digest(raw) == row[kind + '_sha256']
                payload[kind] = raw
                files[kind] = {'storage': 'zip_member', 'archive': archive_pin['path'],
                               'archive_sha256': archive_pin['sha256'], 'member': member,
                               'sha256': digest(raw), 'bytes': len(raw)}
            key = digest(TOOLCHAIN.encode() + payload['object'] + payload['trace'])
            assert digest(payload['source']) == original['source_modules_sha256'][name]
            assert key == row['original_accepted_key'] == original['phases']['kernel_replay']['accepted_module_keys'][name]
            imports = policy.imports(payload['source'].decode()); assert imports == row['imports']
            if name in modules:
                for kind in files:
                    assert modules[name]['files'][kind]['sha256'] == files[kind]['sha256']
                continue
            modules[name] = {'module': name, 'files': files, 'imports': imports,
                'acceptance': {'kind': 'original_full_92af', 'original_accepted_kernel_key': key,
                               'original_source_commit': original['source_commit'],
                               'receipt_publication_commit': '06cb407aabc0d84d11b574b14bdc66c34f7188d5'}}
    core_receipt = pin(CORE/'evidence/ACCEPTED.json', '9fde18b98dc5ec12904abdafa31281cbb1da00caff4d51f7b57845024bff8ef7')
    core = json.loads(read(core_receipt['path']))
    assert core['status'] == 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_21_IMPORTED_AUDITS_PASS'
    prefix = CORE/'work'/CORE_MODULE.replace('.', '/')
    core_files = {'source': pin(prefix.with_suffix('.lean'), core['source_sha256']),
                  'object': pin(prefix.with_suffix('.olean'), core['object_sha256'])}
    modules[CORE_MODULE] = {'module': CORE_MODULE, 'files': core_files,
        'imports': policy.imports(read(core_files['source']['path']).decode()),
        'acceptance': {'kind': 'complete_core_isolated', 'receipt': core_receipt,
            'publication_commit': 'f0604f86364ce2ddff4eb70cbeeea0c20c508dc2',
            'trace': None, 'trace_reason': 'Direct compiler object has standalone exact acceptance; no Lake trace exists.'}}
    closure = set(); todo = list(grouping['external_imports'])
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        assert name in modules, name
        closure.add(name)
        todo.extend(n for n in modules[name]['imports'] if n.startswith('P196.'))
    assert closure == set(modules) and len(closure) == 67
    core_evidence = {}
    for name in ['ACCEPTED.json','control.json','grouping-map.json','dependency-reuse.json','tools.json',
                 'compile.json','compile.log','replay.json','replay.log','audit.json','audit.log']:
        core_evidence[name] = pin(CORE/'evidence'/name)
    core_evidence['ImportedAudit.lean'] = pin(CORE/'ImportedAudit.lean', core['audit_sha256'])
    canonical_path = ROOT/'evidence/actual_dependency_reuse/canonical-original-receipt.json'
    canonical = json.loads(read(canonical_path))
    canonical_evidence = {'receipt.json': pin(canonical_path, '7fda0994c070a873a2d4876a3ce6c1caad5bc31fa358f1867531bd3003aa8499'),
        'compile.json': pin(ROOT/'evidence/actual_dependency_reuse/canonical-original-compile.json',
                            canonical['existing_compile_receipt']['sha256'])}
    for stage, record in canonical['stages'].items():
        canonical_evidence[stage+'.log'] = pin(Path(record['log']), record['log_sha256'])
    canonical_evidence['Audit.lean'] = pin(Path(canonical['stages']['imported_axiom_audit']['command'][-1]))
    result = {'schema': 'p196-canonical-consumers-accepted-dependencies-v1',
        'status': 'EXACT_ACCEPTED_67_MODULE_IMPORT_CLOSURE_IDENTIFIED_NO_NEW_PROOF',
        'toolchain': TOOLCHAIN, 'target': grouping['module'], 'roots': grouping['external_imports'],
        'module_count': len(modules), 'modules': {n: modules[n] for n in sorted(modules)},
        'original_full_receipt': original_pin, 'serotine8_gate3_receipt': report_pin,
        'core_evidence': core_evidence, 'canonical26_evidence': canonical_evidence,
        'peer_dependency_root': str(ROOT/'profile_dependencies'),
        'peer_dependency_evidence': str(ROOT/'evidence/profile_dependency_reuse'),
        'provenance_inputs': {'actual_gate6_manifest': actual_pin, 'bridge_inventory': bridge_pin,
                              'bridge_archive': archive_pin, 'grouping': grouping_pin},
        'acceptance_kind_counts': {kind: sum(row['acceptance']['kind'] == kind for row in modules.values())
            for kind in sorted({r['acceptance']['kind'] for r in modules.values()})},
        'compiler_invocations': 0, 'proof_replays': 0, 'remote_actions': 0,
        'new_proof_credit': 0, 'old_rebuilds_required': False,
        'scope': 'Exact historical acceptance reuse, including accepted Core without a fabricated trace.'}
    prior_path = OUT/'dependencies-before-ordinary-file-relocation.json'
    prior_sha = 'c4dcfb25428a43eeae69bd8573673e4ec3eca7a6bd26a5bb2b61cab09b7ba89c'
    if not prior_path.exists():
        prior_path.write_bytes(read(OUT/'dependencies.json', prior_sha))
    else:
        read(prior_path, prior_sha)
    prepared = Path('/tmp/p196-r20-canonical-consumers-prepare-02')
    prepared_record = json.loads(read(prepared/'gate-result.json'))
    assert prepared_record['status'] == 'PREPARED_ONLY_NO_PROOF_EXECUTION'
    assert prepared_record['native_processes_launched'] == 0
    assert prepared_record['dependency_reuse']['manifest_sha256'] == prior_sha
    for name, row in result['modules'].items():
        previous = row['files']
        row['original_file_locations'] = previous
        row['files'] = {kind: pin(prepared/'work'/(name.replace('.','/')+extension), previous[kind]['sha256'])
                        for kind, extension in [('source','.lean'),('object','.olean'),('trace','.trace')]
                        if kind in previous}
    result['ordinary_file_relocation'] = {
        'prior_dependency_manifest': pin(prior_path, prior_sha),
        'preparation_receipt': pin(prepared/'gate-result.json'),
        'accepted_bytes_unchanged': True,
        'broad_dependency_archive_not_required_for_gate': True,
        'scope': 'Only file locators changed after exact preparation; original proof acceptance keys unchanged.'}
    save(OUT/'dependencies.json', result)
    print(json.dumps({'status': result['status'], 'module_count': len(modules),
                      'manifest_sha256': digest(read(OUT/'dependencies.json')),
                      'acceptance_kind_counts': result['acceptance_kind_counts']}))


if __name__ == '__main__':
    main()
