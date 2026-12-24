#!/usr/bin/env python3
"""Preserve the seven accepted sources using existing actual Consumer85 records.

Transport and catalog update only: no native proof process, type query, audit,
network access, canonical source move, or registry edit.
"""
from pathlib import Path
import copy
import gzip
import hashlib
import io
import json
import tarfile

OUT = Path(__file__).resolve().parents[1]
BASE = OUT.parent
V1 = BASE / 'integration_handoff'
ACTUAL = BASE / 'accepted_consumer85_recovery'
V1_PIN = '680bbfc82b6e13c627ee17d50907e46626755461fd936b2024cd118d897ab1cc'
RESULT_PIN = 'cc898358c59629b46ed59fe7bbe3db339436386b780433cf77b23b7b7773c115'
REVIEW_PIN = '79138f952a3b918ba45d12246c3027194b200cc0a88b7a66e836b2192da2c37f'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path, pin=None):
    raw = path.read_bytes()
    if pin is not None:
        assert sha(raw) == pin, 'Preserved input differs: ' + str(path)
    return raw


def preserve(relative, raw):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Existing v2 output differs: ' + str(path)
    else:
        path.write_bytes(raw)
    return {'path': relative, 'bytes': len(raw), 'sha256': sha(raw)}


def json_bytes(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def main():
    read(V1 / 'seven_module_handoff.tar.gz', V1_PIN)
    original = json.loads(read(V1 / 'MODULES.json', 'fef8a986b4d32a22901c2e4ca9e08d53881ae91f201b8131b4a76390c51f1e8f'))
    old_manifest = json.loads(read(V1 / 'MANIFEST.json', '1cac9b0c740b1e2a4f827e52b5d70d5492b950956b54ef9dade0cd7e9c7851ed'))
    old_rows = {row['path']: row for row in old_manifest['files']}
    result_raw = read(ACTUAL / 'accepted_consumer85_result.json', RESULT_PIN)
    result = json.loads(result_raw)
    assert result['status'] == 'PASS_ACTUAL_THREE_MODULES_NINE_STAGES_85_IMPORTED_AUDITS'
    assert result['run_id'] == 51669793181 and result['job_id'] == 159719019204
    assert result['artifact_id'] == 17802770699 and result['head_sha'] == '5ca0caf70b2f02638797132e948997f7f1f464c4'
    assert result['new_module_count'] == 3 and result['new_endpoint_count'] == 85
    evidence = {}
    for name, pin in [
        ('accepted_consumer85_result.json', RESULT_PIN),
        ('actual_consumer85_independent_review.json', REVIEW_PIN),
        ('actual_commands.json', '8cb4b9594e1d164ecccf08e5955d55abe220921b0f290e2f513b7720a6e90568'),
        ('verified_statement_types.json', 'edd556ee093c669b29c30c0e6588816aad78822b98785a38a88376e418928806')]:
        evidence[name] = preserve('evidence/Consumer85/' + name, read(ACTUAL / name, pin))
    chain_raw = read(ACTUAL / 'essential/chain/receipt.json', result['chain_receipt_sha256'])
    evidence['chain_receipt.json'] = preserve('evidence/Consumer85/chain_receipt.json', chain_raw)
    types = json.loads(read(ACTUAL / 'verified_statement_types.json'))
    commands = json.loads(read(ACTUAL / 'actual_commands.json'))
    assert types['endpoint_count'] == 85 and types['module_count'] == 3
    actual_modules = {row['module']: row for row in result['modules']}
    catalog = copy.deepcopy(original)
    accepted_names = []
    for module in catalog['modules']:
        source = module['source']
        preserve(source['path'], read(V1 / source['path'], source['sha256']))
        inventory_path = module['endpoint_inventory']['path']
        inventory_raw = read(V1 / inventory_path, module['endpoint_inventory']['sha256'])
        inventory = json.loads(inventory_raw)
        accepted_names.extend(inventory['endpoints'])
        if module['module'] not in actual_modules:
            receipt_path = module['acceptance']['receipt_file']
            preserve(receipt_path, read(V1 / receipt_path, module['acceptance']['receipt_sha256']))
            preserve(inventory_path, inventory_raw)
            continue
        actual = actual_modules[module['module']]
        assert actual['source_sha256'] == source['sha256'] and actual['source_bytes'] == source['bytes']
        assert actual['endpoint_count'] == module['endpoint_count']
        receipt_raw = read(ACTUAL / 'essential' / actual['receipt_member'], actual['receipt_sha256'])
        receipt = json.loads(receipt_raw)
        assert receipt['status'] == 'PASS' and receipt['phase'] == 'complete'
        assert receipt['module'] == module['module'] and receipt['source_sha256'] == source['sha256']
        assert receipt['object_sha256'] == receipt['compiled_object_sha256'] == actual['object_sha256']
        assert receipt['endpoints'] == inventory['endpoints']
        type_rows = [row for row in types['types'] if row['module'] == module['module']]
        assert [row['name'] for row in type_rows] == inventory['endpoints']
        command_rows = [row for row in commands if row['module'] == module['module']]
        assert [row['stage'] for row in command_rows] == ['compile', 'replay', 'audit']
        assert [row['command'] for row in command_rows] == [row['command'] for row in receipt['stages']]
        new_receipt_path = 'evidence/' + module['label'] + '/receipt.json'
        preserve(new_receipt_path, receipt_raw)
        module['verification_status'] = 'ACTUALLY_ACCEPTED_CONSUMER85_GATE'
        module['acceptance'] = {
            'run_id': result['run_id'], 'job_id': result['job_id'], 'artifact_id': result['artifact_id'],
            'source_commit': result['head_sha'], 'source_sha256': actual['source_sha256'],
            'object_sha256': actual['object_sha256'], 'object_bytes': actual['object_bytes'],
            'artifact_sha256': result['raw_archive_sha256'], 'artifact_bytes': result['raw_archive_bytes'],
            'receipt_file': new_receipt_path, 'receipt_sha256': actual['receipt_sha256'],
            'original_receipt_member': actual['receipt_member'],
            'original_source_member': actual['source_member'], 'original_object_member': actual['object_member'],
            'module_identity': module['module'], 'protocol': receipt['schema'],
            'endpoint_count': module['endpoint_count'], 'endpoint_sequence_sha256': module['endpoint_sequence_sha256'],
            'lean_sha256': receipt['tools']['lean_sha256'], 'checker_sha256': receipt['tools']['checker_sha256'],
            'checker_official_commit': receipt['checker_binding']['official_commit'],
            'actual_stage_commands': evidence['actual_commands.json'],
            'verified_statement_types': evidence['verified_statement_types.json'],
            'actual_result': evidence['accepted_consumer85_result.json'],
            'independent_review': evidence['actual_consumer85_independent_review.json'],
            'axiom_union': actual['axiom_union'], 'input_identity_sha256': actual['input_identity_sha256'],
            'run_url': f"https://github.com/taco-jpg/p196-algorithm/actions/runs/{result['run_id']}",
            'new_native_calls_for_handoff': 0}
        module.pop('pending_gate', None)
        inventory['verification_status'] = module['verification_status']
        inventory['actual_acceptance_receipt'] = {'path': new_receipt_path, 'sha256': actual['receipt_sha256']}
        inventory['verified_statement_types'] = evidence['verified_statement_types.json']
        inventory['actual_stage_commands'] = evidence['actual_commands.json']
        new_inventory_raw = json_bytes(inventory)
        module['endpoint_inventory'] = preserve(inventory_path, new_inventory_raw)
    assert len(accepted_names) == len(set(accepted_names)) == 412
    assert sum(module['endpoint_count'] for module in catalog['modules']) == 412
    assert len(actual_modules) == 3
    preserved_generators = []
    for relative, row in old_rows.items():
        if relative.startswith('generators/'):
            target = ('generators/historical/build_pending_handoff_v1.py'
                      if relative == 'generators/build_handoff.py' else relative)
            saved = preserve(target, read(V1 / relative, row['sha256']))
            saved['origin_v1_path'] = relative
            saved['executed_for_v2'] = False
            preserved_generators.append(saved)
        elif relative.startswith('provenance/'):
            preserve(relative, read(V1 / relative, row['sha256']))
    catalog.update({'schema': 'p196-r59-seven-module-integration-handoff-v2',
        'status': 'SEVEN_ACTUALLY_ACCEPTED_MODULES_412_ENDPOINTS',
        'accepted_module_count': 7, 'accepted_public_endpoint_count': 412,
        'pending_module_count': 0, 'pending_public_endpoint_count': 0,
        'all412_accepted': True, 'final85_condition_fulfilled': True,
        'prior_pending_snapshot': {'archive_sha256': V1_PIN, 'archive_bytes': 123354,
            'original_local_archive': str(V1 / 'seven_module_handoff.tar.gz'),
            'module_catalog_sha256': 'fef8a986b4d32a22901c2e4ca9e08d53881ae91f201b8131b4a76390c51f1e8f',
            'preserved_unchanged': True},
        'completed_consumer85_gate': {'status': result['status'], 'run_id': result['run_id'],
            'job_id': result['job_id'], 'artifact_id': result['artifact_id'],
            'source_commit': result['head_sha'], 'artifact_sha256': result['raw_archive_sha256'],
            'artifact_bytes': result['raw_archive_bytes'], 'new_module_count': 3, 'new_endpoint_count': 85,
            'actual_result': evidence['accepted_consumer85_result.json'],
            'independent_review': evidence['actual_consumer85_independent_review.json'],
            'chain_receipt': evidence['chain_receipt.json'],
            'actual_commands': evidence['actual_commands.json'],
            'verified_statement_types': evidence['verified_statement_types.json'],
            'reported_independent_checks': 1708, 'reported_new_axiom_union': ['Quot.sound', 'propext'],
            'permanent_object_package': {'name': 'P196_Serotine59_Consumer85_Accepted_51669793181.tar.gz',
                'bytes': 2249601, 'sha256': '2589bd7e4362cb08a22048bae0cdcf2dd79ff4f35d0174628e9316c101490549',
                'publication_owner': 'root59'}},
        'preserved_generators': preserved_generators,
        'v2_generator': 'generators/accept_handoff_v2.py',
        'canonical_source_moves': 0, 'registry_edits': 0, 'new_native_calls': 0,
        'new_imported_axiom_audits': 0, 'new_type_queries': 0, 'object_files_copied': 0})
    catalog['integration_constraints'] = [
        'Keep exact module identities, full theorem namespaces, source bytes, and ordered endpoint inventories.',
        'The seven acceptance records bind original source/object/import identities; integration changes require their own source identity.',
        'Reuse accepted objects through their original receipts and packages; this handoff creates no replacement verification gate.',
        'OriginalCore64 is accepted v2 source3eb9, preserving its reuse of accepted Core37.',
        'The pending v1 archive680bbfc8 remains unchanged; this v2 records the completed Consumer85 acceptance.']
    catalog.pop('public_endpoint_count_only_if_final85_passes', None)
    catalog.pop('current_pending_gate', None)
    preserve('MODULES.json', json_bytes(catalog))
    lines = ['# Researcher59 accepted seven-module handoff · v2', '',
        '**All seven modules now have actual accepted gates: 412 public endpoint inventories, with zero pending endpoints.**',
        'The final85 acceptance comes from run51669793181 / job159719019204 / artifact17802770699 at commit5ca0caf70b2f02638797132e948997f7f1f464c4.',
        'The frozen actual-result validator passed1708 checks. Its exact result, independent review, chain receipt, individual receipts, statement types, 和 command records are retained here.', '',
        '| Module | Endpoints | Source hash prefix | Object hash prefix | Accepted run |',
        '| --- | ---: | --- | --- | ---: |']
    for module in catalog['modules']:
        accepted = module['acceptance']
        lines.append(f"| {module['label']} | {module['endpoint_count']} | `{module['source']['sha256'][:16]}` | `{accepted['object_sha256'][:16]}` | {accepted['run_id']} |")
    lines += ['', 'MODULES.json contains complete hashes, original module paths, namespace declarations, import dependencies, source/object/run coordinates, 和 exact endpoint inventories.', '',
        '## Accepted Consumer85 objects', '',
        '| Module | Object bytes | Exact object SHA-256 | Receipt SHA-256 |',
        '| --- | ---: | --- | --- |']
    for module in catalog['modules']:
        if module['module'] in actual_modules:
            a = module['acceptance']
            lines.append(f"| {module['label']} | {a['object_bytes']} | `{a['object_sha256']}` | `{a['receipt_sha256']}` |")
    lines += ['', 'The nine actual commands are preserved verbatim in evidence/Consumer85/actual_commands.json. The85 exact source-bound statement types are preserved in evidence/Consumer85/verified_statement_types.json. Those files were copied from the completed acceptance intake; this handoff ran no new type-query process.',
        'All85 newly accepted imported endpoints report only propext 和 Quot.sound. The seven original Lean sources remain byte-identical to the accepted versions.', '',
        '## Import relationships', '', '```mermaid', 'flowchart TD',
        '  L37["Local37"] --> B37["OriginalBindings37"]', '  B37 --> C37["Core37"]',
        '  R27["Remaining27"] --> B27["OriginalBindingsRemaining27"]',
        '  B37 --> B64["OriginalBlock64"]', '  B27 --> B64',
        '  C37 --> C64["OriginalCore64 v2"]', '  B64 --> C64', '```', '',
        '## Preservation 和 integration', '',
        'The pending v1 archive remains unchanged at SHA-256680bbfc82b6e13c627ee17d50907e46626755461fd936b2024cd118d897ab1cc. Its historical four-accepted/three-pending state is superseded by this separate accepted v2 catalog.',
        'The Local37 和 Remaining27 files export multiple SavedStep namespaces. Keep their full endpoint names when reorganizing source paths. OriginalCore64 uses source3eb9 v2, including reuse of accepted Core37.',
        'Canonical placement is outside this handoff. Original source/object/import identities remain bound to their receipts. No canonical source move, registry edit, native proof call, imported audit, or object-copy operation occurred here.', '',
        '## Reproduction', '',
        'generators/accept_handoff_v2.py copies the exact v1 sources 和 existing accepted Consumer85 records. It performs hash-bound transport 和 catalog updates only. Historical generators are retained unchanged without execution.', '']
    preserve('README.md', '\n'.join(lines).encode())
    assert sha(read(V1 / 'seven_module_handoff.tar.gz')) == V1_PIN
    rows = []
    for path in sorted(OUT.rglob('*')):
        if path.is_file() and path.name not in {'MANIFEST.json', 'seven_module_handoff_accepted_v2.tar.gz'}:
            raw = path.read_bytes()
            rows.append({'path': str(path.relative_to(OUT)), 'bytes': len(raw), 'sha256': sha(raw)})
    preserve('MANIFEST.json', json_bytes({'schema': 'p196-r59-seven-source-accepted-v2-manifest',
        'accepted_modules': 7, 'accepted_endpoints': 412, 'pending_modules': 0, 'pending_endpoints': 0,
        'original_v1_archive_sha256': V1_PIN, 'original_v1_unchanged': True,
        'actual_consumer85_result_sha256': RESULT_PIN, 'files': rows}))
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode='wb', mtime=0, filename='') as compressed:
        with tarfile.open(fileobj=compressed, mode='w') as archive:
            for path in sorted(OUT.rglob('*')):
                if path.is_file() and path.name != 'seven_module_handoff_accepted_v2.tar.gz':
                    raw = path.read_bytes()
                    member = tarfile.TarInfo(str(path.relative_to(OUT)))
                    member.size, member.mode, member.mtime = len(raw), 0o444, 0
                    archive.addfile(member, io.BytesIO(raw))
    package = buffer.getvalue()
    preserve('seven_module_handoff_accepted_v2.tar.gz', package)
    assert sha(read(V1 / 'seven_module_handoff.tar.gz')) == V1_PIN
    print(json.dumps({'directory': str(OUT), 'archive_bytes': len(package), 'archive_sha256': sha(package),
        'module_catalog_sha256': sha(read(OUT / 'MODULES.json')),
        'manifest_sha256': sha(read(OUT / 'MANIFEST.json')), 'accepted_endpoints': 412,
        'pending_endpoints': 0, 'new_native_calls': 0, 'original_v1_unchanged': True}, indent=2))


if __name__ == '__main__':
    main()
