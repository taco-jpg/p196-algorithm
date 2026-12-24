#!/usr/bin/env python3
"""Prepare exact original-binding sources and held dependency routes, without native work."""
from pathlib import Path
import json
import tarfile
import zipfile
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, STRICT_FLAGS, audit_text,
    digest, imports, pin, require, save_json, source_endpoints, verify)

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
STEMS = ['SavedInitialBindings19912_19975', 'SavedGlobalBindings19912_19975',
         'SavedCoreConsequences19912_19975']
SOURCE_PINS = ['79fcc34299502b8e5b796727cccc5cb828215656df8f5194a42dbb90a0c727a2',
               '8e6aab3bceae4ac13142f58c57bdb3fe4e610b52857ea3d168b7412a5e9feae9',
               'd16e86e83e3d7374fe3737f1d01a3ea79fc9a168d24c4fd337e3e24e91cf5ad0']

def copy_file(source, relative, expected=None):
    source = Path(source)
    actual = verify(source, expected) if expected else pin(source)
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == source.read_bytes(), 'preserve existing prepared bytes: ' + relative)
    else:
        path.write_bytes(source.read_bytes())
    return {'file': relative, **actual}

def main():
    require(not (OUT / 'pins.json').exists(), 'do not overwrite prepared profile')
    restoration_path = ROOT / 'global_dependency_restore/restoration_manifest.json'
    verify(restoration_path, {'sha256': '99b8eff1fbb4f2ac27c35056c191f51853de243ff680fe745ce4503662e1e215'})
    restoration = json.loads(restoration_path.read_text())
    first10 = json.loads((ROOT / 'hosted_retry1/pins.json').read_text())
    recovery = json.loads((ROOT / 'recovery_analysis/actual_audit_recovery.json').read_text())
    require(recovery['validated_module_count'] == 3 and recovery['validated_endpoint_count'] == 28,
            'existing actual three-module acceptance')
    evidence = []
    for name in ['restoration_manifest.json', 'restoration_review.json', 'packaging_receipt.json']:
        evidence.append(copy_file(ROOT / 'global_dependency_restore' / name, 'evidence/' + name))
    for name in ['pending_corehints22_reuse_source_review.json', 'core_consequences_source_review.json',
                 'global_bindings_source_manifest.json']:
        evidence.append(copy_file(ROOT / 'reviews' / name, 'evidence/' + name))
    targets = []
    for stem, source_sha in zip(STEMS, SOURCE_PINS):
        module = PREFIX + stem
        source = copy_file(ROOT / 'lean' / Path(module.replace('.', '/')).with_suffix('.lean'),
                           'sources/' + stem + '.lean', {'sha256': source_sha})
        text = (OUT / source['file']).read_text()
        endpoints = source_endpoints(text)
        audit_path = OUT / 'audits' / (stem + '.lean')
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        audit_path.write_text(audit_text(module, endpoints))
        targets.append({'module': module, 'source_file': source['file'],
            'source': {k: source[k] for k in ['bytes', 'sha256']},
            'audit_file': str(audit_path.relative_to(OUT)), 'audit': pin(audit_path),
            'imports': imports(text), 'endpoints': endpoints})
    require([len(row['endpoints']) for row in targets] == [605, 513, 2], 'exact1120 endpoint scope')
    prerequisites = []
    recovered = {row['module']: row for row in recovery['modules']}
    for row in first10['targets']:
        old = recovered.get(row['module'])
        prerequisites.append({key: row[key] for key in ['module', 'source', 'audit', 'imports', 'endpoints']} |
            {'artifact': 'first3' if old else 'remaining7',
             'status': 'ACCEPTED_ACTUAL_RECOVERY' if old else 'PENDING_ACTUAL_ACCEPTANCE',
             'source_member': old['source_member'] if old else None,
             'object': {k: old['object'][k] for k in ['bytes', 'sha256']} if old else None,
             'object_member': old['object']['member'] if old else None})
    shared_path = Path('/workspace/scratch/4afafa01ec65/rup19592_19719/core_binding/lean') / \
                  Path((PREFIX + 'SavedRup19592_19719CoreHints').replace('.', '/')).with_suffix('.lean')
    shared_pin = verify(shared_path, {'sha256': 'f901cc656c44fe138a30f208de6fd6567b4677b68a758ae812de612b300f7542'})
    shared_text = shared_path.read_text()
    shared_module = PREFIX + 'SavedRup19592_19719CoreHints'
    shared_endpoints = source_endpoints(shared_text)
    shared_audit = audit_text(shared_module, shared_endpoints).encode()
    prerequisites.append({'module': shared_module, 'source': shared_pin,
        'audit': {'bytes': len(shared_audit), 'sha256': digest(shared_audit)},
        'imports': imports(shared_text), 'endpoints': shared_endpoints,
        'artifact': 'shared360', 'status': 'PENDING_ACTUAL_ACCEPTANCE',
        'source_member': None, 'object': None, 'object_member': None})
    for row in prerequisites:
        path = OUT / 'prerequisite_audits' / (row['module'].rsplit('.', 1)[1] + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(audit_text(row['module'], row['endpoints']))
        require(pin(path) == row['audit'], 'exact original prerequisite audit text')
        row['audit_file'] = str(path.relative_to(OUT))
    graph = {row['module']: list(dict.fromkeys(['Init'] + row['imports']))
             for row in restoration['modules']}
    graph.update({row['module']: row['imports'] for row in targets + prerequisites})
    def custom_closure(module):
        seen = set()
        def visit(name):
            if not name.startswith('P196.') or name in seen:
                return
            require(name in graph, 'unresolved custom source import: ' + name)
            seen.add(name)
            for child in graph[name]: visit(child)
        for child in graph[module]: visit(child)
        return sorted(seen)
    required = set()
    for row in targets:
        row['custom_import_closure'] = custom_closure(row['module'])
        required.update(row['custom_import_closure'])
    accepted = [row for row in restoration['modules'] if row['module'] in required]
    require(len(accepted) == 35, 'exact35 required existing custom modules')
    require({row['module'] for row in restoration['modules']} - {row['module'] for row in accepted} ==
            {PREFIX + 'SavedRupDirect19864'}, 'only unused donor19864 excluded')
    packages = {}
    for key, source, relative, member in [
        ('first10', ROOT / 'hosted_candidate/first10-accepted-dependencies.tar.gz',
         'dependencies/first10-accepted-dependencies.tar.gz', 'MANIFEST.json'),
        ('complement', ROOT / 'global_dependency_restore/small-complement.tar.gz',
         'dependencies/small-complement.tar.gz', 'RESTORATION_MANIFEST.json')]:
        record = copy_file(source, relative)
        with tarfile.open(source, 'r:gz') as bundle:
            raw = bundle.extractfile(member).read()
        packages[key] = {**record, 'manifest_member': member, 'manifest_sha256': digest(raw)}
    original_artifacts = {}
    peer_evidence = Path('/workspace/scratch/4afafa01ec65/rup19592_19719/isolated_ci/evidence')
    for artifact in restoration['original_artifacts']:
        key = artifact['key']
        origin = peer_evidence / ('coredata_artifact_api.json' if key == 'core' else 'part000_artifact_api.json')
        metadata = json.loads(origin.read_text())['retrieved_data']['artifacts'][0]
        require(metadata['id'] == artifact['artifact_id'] and metadata['digest'] ==
                'sha256:' + artifact['original_archive']['sha256'], 'retained original artifact API identity')
        evidence.append(copy_file(origin, 'evidence/' + key + '_original_artifact_api.json'))
        original_artifacts[key] = {
            'artifact_id': artifact['artifact_id'], 'artifact_name': metadata['name'],
            'run_id': artifact['run_id'], 'run_attempt': 1,
            'source_commit': metadata['workflow_run']['head_sha'],
            'accepted_source_commit': artifact['source_commit'], 'expected_conclusion': 'failure',
            'zip_sha256': artifact['original_archive']['sha256'], 'bytes': artifact['original_archive']['bytes'],
            'index': artifact['metadata'], 'report': artifact['report'],
            'individual_report_status': 'passed',
            'workflow_conclusion_basis': 'Parent observed original whole-run failure; hosted execution will bind those facts again.'}
    first3_archive = copy_file(ROOT / 'actual_first10_51656787785/artifact.zip', 'prerequisites/first3/artifact.zip')
    first3_receipt = copy_file(ROOT / 'recovery_analysis/actual_audit_recovery.json', 'prerequisites/first3/actual_audit_recovery.json')
    first3_review = copy_file(ROOT / 'recovery_analysis/actual_audit_recovery_independent_review.json',
                             'prerequisites/first3/independent_review.json')
    artifact_metadata = json.loads((ROOT / 'actual_first10_51656787785/artifact-metadata.json').read_text())
    result_artifacts = {'first3': {**first3_archive, 'kind': 'reviewed_recovery',
        'artifact_id': 17797008510, 'artifact_name': artifact_metadata['name'],
        'run_id': 51656787785, 'run_attempt': 1,
        'source_commit': '16d7872e5461ef00363086f5400b3e5aeba31be7',
        'zip_sha256': first3_archive['sha256'], 'expected_conclusion': 'failure',
        'pins_sha256': recovery['executed_profile']['sha256'],
        'recovery_receipt': first3_receipt, 'recovery_review': first3_review},
        'remaining7': None, 'shared360': None}
    with zipfile.ZipFile(ROOT / 'actual_first10_51656787785/artifact.zip') as archive:
        runtime_raw = archive.read('runtime_provenance/runtime-files.json')
        require(digest(runtime_raw) == first10['runtime']['runtime_files_sha256'], 'retained exact standard inventory')
        runtime_files = json.loads(runtime_raw)['files']
        context = json.loads(archive.read('stages/SavedRupDirect19963/compile/attempt_0001/receipt.json'))['input_pins']
    standards = []
    runtime_source_root = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean')
    for module, identity in sorted(context['imports'].items()):
        if module.startswith('P196.'):
            continue
        path = runtime_source_root / Path(module.replace('.', '/')).with_suffix('.lean')
        verify(path, identity['source'])
        for field, prefix, suffix in [('source', 'src/lean/', '.lean'), ('object', 'lib/lean/', '.olean')]:
            record = runtime_files[prefix + module.replace('.', '/') + suffix]
            require(identity[field] == {k: record[k] for k in ['bytes', 'sha256']}, 'standard inventory correspondence')
        row = {'module': module, **identity, 'imports': imports(path.read_text()),
               'status': 'PINNED_RUNTIME_IMPORT_REUSE_ONLY'}
        standards.append(row)
        graph[module] = row['imports']
    require(len(standards) == 337, 'complete known standard closure')
    def closure(module):
        seen = set()
        def visit(name):
            if name in seen:
                return
            require(name in graph, 'unknown effective import: ' + name)
            seen.add(name)
            for child in graph[name]: visit(child)
        for child in graph[module]: visit(child)
        return sorted(seen)
    for row in targets + prerequisites:
        row['import_closure'] = closure(row['module'])
    catalog = {'schema': 'p196-r60-original-bindings-import-catalog-v1',
        'accepted_custom': accepted, 'standard_runtime': standards,
        'pending_or_recent_prerequisites': prerequisites, 'new_targets': targets,
        'unused_accepted_module': PREFIX + 'SavedRupDirect19864',
        'new_native_processes': 0, 'new_proof_acceptance': False}
    save_json(OUT / 'import_catalog.json', catalog)
    source_inventory = {'schema': 'p196-r60-original-bindings-targets-v1',
        'status': 'EXACT_SOURCE_ONLY_UNCOMPILED', 'targets': targets,
        'target_count': 3, 'endpoint_count': 1120, 'original_action_interval': [19912, 19975],
        'initial_source_supersedes_historical_87b_inventory': True,
        'sources_changed': False, 'native_processes': 0}
    save_json(OUT / 'source_inventory.json', source_inventory)
    files = ['runner.py', 'restore_inputs.py', 'prepare_packet.py', 'stage_engine.py', 'portable_common.py',
             'runtime_reuse.py', 'typed_header_parser.py', 'accepted_export.py', 'import_catalog.json',
             'source_inventory.json', 'README.md', 'research-r60-original-bindings.yml']
    files += [row['file'] for row in evidence]
    files += [row[key] for row in targets for key in ['source_file', 'audit_file']]
    files += [row['audit_file'] for row in prerequisites]
    files += [first3_receipt['file'], first3_review['file']]
    pins = {'schema': 'p196-r60-original-bindings-held-v1', 'repository': 'taco-jpg/p196-algorithm',
        'toolchain': first10['toolchain'], 'workflow_file': 'research-r60-original-bindings.yml',
        'workflow_branch': 'research/serotine60-native22-first10-20261224',
        'publication_prefix': 'research/checkpoints/serotine60-native22-19912-19975/hosted_original_bindings',
        'targets': targets, 'runtime': first10['runtime'], 'resource_limits': LIMITS,
        'strict_flags': STRICT_FLAGS, 'allowed_axioms': sorted(ALLOWED_AXIOMS),
        'accepted_custom_modules': [row['module'] for row in accepted],
        'prerequisites': prerequisites, 'result_artifacts': result_artifacts,
        'original_artifacts': original_artifacts, 'accepted_packages': packages,
        'restoration_manifest': next(row for row in evidence if row['file'].endswith('/restoration_manifest.json')),
        'import_catalog': {'file': 'import_catalog.json', **pin(OUT / 'import_catalog.json')},
        'prepared_files': {name: pin(OUT / name) for name in files},
        'preparation_hold': True, 'coordination_reference': None,
        'independent_review': None, 'held_profile_file': None, 'held_profile_sha256': None,
        'maximum_new_native_processes': 9, 'target_endpoint_count': 1120,
        'native_scope': [row['module'] for row in targets],
        'claims': {'P196_resolved': False, 'full_saved_trace_refutation': False,
                   'new_targets_accepted': False},
        'pending_result_modules': [row['module'] for row in prerequisites if row['object'] is None]}
    save_json(OUT / 'pins.json', pins)
    (OUT / 'pins.json.sha256').write_text(pin(OUT / 'pins.json')['sha256'] + '\n')
    save_json(OUT / 'preparation_receipt.json', {'status': 'HELD_SOURCE_PACKET_PREPARED_NO_NATIVE',
        'pins': pin(OUT / 'pins.json'), 'target_count': 3, 'endpoint_count': 1120,
        'accepted_custom_modules': 35, 'standard_modules': 337,
        'accepted_prerequisite_modules': 3, 'pending_prerequisite_modules': 8,
        'native_processes': 0, 'network_requests': 0, 'reference_mutations': 0})
    print(json.dumps({'pins': pin(OUT / 'pins.json'), 'target_count': 3,
                      'endpoint_count': 1120, 'pending_prerequisites': 8, 'native_processes': 0}, indent=2))

if __name__ == '__main__':
    main()
