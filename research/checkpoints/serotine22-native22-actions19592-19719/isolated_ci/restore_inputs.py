#!/usr/bin/env python3
"""Restore exact existing objects and frozen sources. Proof execution belongs to run_gate.py."""
import argparse
import base64
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path
from common import (CONTROL, atomic_json, checked, copy_exact, direct_imports,
                    extract_tar, module_path, read_json, safe_rel, sha, verify_controls)
from inventory import parse_axiom_inventory


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def request(url, authenticated=True, accept='application/vnd.github+json'):
    assert urllib.parse.urlparse(url).scheme == 'https'
    headers = {'Accept': accept, 'User-Agent': 'p196-r22-pinned-input-restorer',
               'X-GitHub-Api-Version': '2022-11-28'}
    if authenticated:
        assert urllib.parse.urlparse(url).hostname == 'api.github.com'
        headers['Authorization'] = 'Bearer ' + os.environ['GH_TOKEN']
    opener = urllib.request.build_opener(NoRedirect())
    try:
        return opener.open(urllib.request.Request(url, headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        redirect = urllib.parse.urljoin(url, error.headers['Location'])
        assert urllib.parse.urlparse(redirect).scheme == 'https'
        # Artifact storage receives no GitHub authorization header, even on redirect.
        return request(redirect, authenticated=False, accept='application/octet-stream')


def fetch_json(url):
    with request(url) as response:
        return json.load(response)


def download(url, dest, expected, size):
    if dest.exists():
        return checked(dest, expected, size)
    with request(url) as response, dest.open('xb') as output:
        shutil.copyfileobj(response, output, 1024 * 1024)
    return checked(dest, expected, size)


def fetch_inputs(plan, work, results):
    inputs = work / 'inputs'
    inputs.mkdir()
    evidence = results / 'input_evidence'
    evidence.mkdir()
    api = 'https://api.github.com/repos/' + plan['repository']
    for record in plan['artifacts']:
        metadata = fetch_json(api + '/actions/artifacts/' + str(record['id']))
        assert metadata['id'] == record['id'] and not metadata['expired']
        assert metadata['name'] == record['artifact_name']
        assert metadata['size_in_bytes'] == record['bytes']
        assert metadata['digest'] == 'sha256:' + record['sha256']
        assert metadata['workflow_run']['id'] == record['run']
        assert metadata['workflow_run']['head_sha'] == record['head_sha']
        atomic_json(evidence / (record['name'] + '_artifact_metadata.json'), metadata)
        download(api + '/actions/artifacts/' + str(record['id']) + '/zip',
                 inputs / (record['name'] + '.zip'), record['sha256'], record['bytes'])
    for record in plan['checkpoints']:
        url = api + '/contents/' + urllib.parse.quote(record['path'], safe='/') + '?ref=' + record['commit']
        metadata = fetch_json(url)
        assert metadata['type'] == 'file' and metadata['size'] == record['bytes']
        blob_url = api + '/git/blobs/' + metadata['sha']
        blob = fetch_json(blob_url)
        assert blob['encoding'] == 'base64' and blob['size'] == record['bytes']
        raw = base64.b64decode(blob['content'], validate=False)
        target = inputs / (record['name'] + '.tar.gz')
        target.write_bytes(raw)
        checked(target, record['sha256'], record['bytes'])
        atomic_json(evidence / (record['name'] + '_git_identity.json'), {
            **record, 'git_blob': metadata['sha'], 'downloaded_sha256': sha(target)})
    return inputs


def restore_checkpoints(plan, inputs, work, results):
    restored = work / 'checkpoint'
    restored.mkdir()
    for spec in plan['checkpoints']:
        packet = work / ('packet_' + spec['name'])
        extract_tar(checked(inputs / (spec['name'] + '.tar.gz'), spec['sha256'], spec['bytes']),
                    packet, spec['manifest'], spec['manifest_sha256'], spec.get('archive_prefix'))
        if spec['name'] == 'v2':
            mapping = read_json(packet / 'payload_mapping.json')
            for relative, item in mapping['original_files'].items():
                copy_exact(packet / safe_rel(item['stored_path']), restored / safe_rel(relative), item['sha256'])
            for item in mapping['inherited_evidence']:
                copy_exact(packet / safe_rel(item['stored_path']), restored / safe_rel(item['prior_path']), item['sha256'])
            for item in mapping['compressed_objects']:
                compressed = checked(packet / safe_rel(item['stored_path']), item['compressed_sha256'], item['compressed_bytes'])
                target = restored / safe_rel(item['restore_path'])
                target.parent.mkdir(parents=True, exist_ok=True)
                with gzip.open(compressed, 'rb') as src, target.open('xb') as out:
                    shutil.copyfileobj(src, out, 1024 * 1024)
                checked(target, item['object_sha256'], item['object_bytes'])
        else:
            for relative in read_json(packet / spec['manifest']):
                source = packet / safe_rel(relative)
                target = restored / safe_rel(relative)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
    for relative, expected in {
        'verify_batch.py': plan['original_driver_sha256'],
        'reuse_external_dependencies.py': plan['original_helper_sha256'],
        'data/short_bundle_plan.json': plan['original_short_plan_sha256'],
        'reviews/short_bundle_independent_review.json': plan['original_review_sha256'],
        plan['local_resume_contract']['plan_path']: plan['local_resume_contract']['plan_sha256'],
    }.items():
        checked(restored / relative, expected)
    original = read_json(restored / 'data/short_bundle_plan.json')
    assert all(original['frozen_imports'][name] == pin for name, pin in plan['frozen_imports'].items())
    overrides = {item['module']: item for item in plan.get('source_overrides', [])}
    original_modules = {item['module']: item for item in original['modules']}
    for new in plan['modules']:
        old = original_modules[new['module']]
        assert old['module'] == new['module']
        if new['module'] not in overrides:
            assert old == new
        else:
            override = overrides[new['module']]
            assert old['source_sha256'] == override['prior_source_sha256']
            assert new['source_sha256'] == override['source_sha256']
            assert new['source_bytes'] == override['source_bytes']
            assert {k: v for k, v in old.items() if k not in ('source_sha256', 'source_bytes')} == {
                   k: v for k, v in new.items() if k not in ('source_sha256', 'source_bytes')}
            source = checked(CONTROL / safe_rel(override['path']), override['source_sha256'], override['source_bytes'])
            checked(CONTROL / safe_rel(override['review_path']), override['review_sha256'])
            target = restored / 'ci_source_overrides' / module_path(new['module'], '.lean')
            copy_exact(source, target, override['source_sha256'])
    # Preserve exact historical receipts/paths; do not rewrite them as current CI receipts.
    for folder in ('dependency_evidence', 'logs', 'original_trace/evidence', 'reviews'):
        source = restored / folder
        if source.is_dir():
            shutil.copytree(source, results / 'inherited_evidence' / folder, dirs_exist_ok=True)
    return restored


def validate_export_zip(record, archive, expected_pair):
    checked(archive, record['sha256'], record['bytes'])
    with zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        assert len(names) == len(set(names)), 'Duplicate ZIP member'
        for name in names:
            safe_rel(name)
        index_raw, report_raw = bundle.read(record['index']), bundle.read(record['report'])
        assert hashlib.sha256(index_raw).hexdigest() == record['index_sha256']
        assert hashlib.sha256(report_raw).hexdigest() == record['report_sha256']
        index, report = json.loads(index_raw), json.loads(report_raw)
        assert index['source_commit'] == record['source_commit']
        assert index['report_sha256'] == record['report_sha256']
        assert report['status'] == 'passed'
        assert all(report['phases'][phase]['status'] == 'passed'
                   for phase in ('build', 'rules', 'axioms', 'kernel_replay'))
        assert report['phases']['kernel_replay']['accepted_module_keys'][record['module']] == record['accepted_key']
        matches = [item for item in index['modules'] if item['module'] == record['module']]
        assert len(matches) == 1
        entry = matches[0]
        assert entry['accepted_key'] == record['accepted_key']
        assert entry['files']['source.lean']['sha256'] == expected_pair['source_sha256']
        assert entry['files']['module.olean']['sha256'] == expected_pair['object_sha256']
        assert entry['files']['module.trace']['sha256'] == record['trace_sha256']
        return entry, index_raw, report_raw


def restore_export(record, inputs, leanroot, results, expected_pair):
    archive = inputs / (record['name'] + '.zip')
    entry, index_raw, report_raw = validate_export_zip(record, archive, expected_pair)
    evidence = results / 'inherited_evidence' / record['name']
    evidence.mkdir(parents=True)
    (evidence / 'accepted_objects.json').write_bytes(index_raw)
    (evidence / 'original_verification.json').write_bytes(report_raw)
    with zipfile.ZipFile(archive) as bundle:
        for filename, suffix in (('source.lean', '.lean'), ('module.olean', '.olean'), ('module.trace', '.trace')):
            target = leanroot / module_path(record['module'], suffix)
            assert not target.exists()
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.open(record['prefix'] + '/' + filename) as src, target.open('xb') as out:
                shutil.copyfileobj(src, out, 1024 * 1024)
            checked(target, entry['files'][filename]['sha256'], entry['files'][filename]['bytes'])
    atomic_json(evidence / 'relocation.json', {
        'status': 'EXACT_ORIGINAL_ACCEPTED_BYTES_RESTORED', 'module': record['module'],
        'artifact': record, 'accepted_object_entry': entry, 'new_native_calls': 0,
        'current_source': str(leanroot / module_path(record['module'], '.lean')),
        'current_object': str(leanroot / module_path(record['module'], '.olean'))})


def check_retained_acceptance(plan, checkpoint):
    inherited = {}
    for module, pin in plan['frozen_imports'].items():
        if not module.startswith('P196.'):
            continue
        name = module.rsplit('.', 1)[-1]
        receipts = []
        if pin['provenance'] == 'existing_complete_local_acceptance':
            directory = checkpoint / 'logs' / name
            accepted_file = checked(directory / 'ACCEPTED.json', pin['acceptance_receipt_sha256'])
            accepted = read_json(accepted_file)
            assert accepted['status'] == 'COMPILE_REPLAY_AUDIT_PASSED'
            assert accepted['source_sha256'] == pin['source_sha256'] and accepted['object_sha256'] == pin['object_sha256']
            endpoints = accepted['endpoints']
        elif name == 'SavedRup19528_19591CoreHints':
            directory = checkpoint / 'dependency_evidence/researcher21_core_hints'
            audit_receipt = read_json(directory / 'audit.json')
            endpoints = re.findall(r'^#print axioms (\S+)\s*$', (directory / 'Audit.lean.txt').read_text(), re.M)
            assert len(endpoints) == len(set(endpoints)) == len(audit_receipt['axioms'])
            assert set(endpoints) == set(audit_receipt['axioms'])
        elif name == 'RupComposition':
            receipt = checked(checkpoint / 'dependency_evidence/original_replay.json', pin['acceptance_receipt_sha256'])
            record = read_json(receipt)
            assert record['status'] == 'PASSED' and record['returncode'] == 0
            assert record['lean_sha256'] == pin['source_sha256'] and record['olean_sha256'] == pin['object_sha256']
            assert record['checker_sha256'] == plan['runtime']['checker_binary_sha256']
            checked(checkpoint / 'dependency_evidence/original_replay.log', record['log_sha256'])
            inherited[module] = {'source_sha256': pin['source_sha256'], 'object_sha256': pin['object_sha256'],
                                 'original_receipt_sha256': sha(receipt)}
            continue
        else:
            continue  # Exact original artifact reports/indexes validate CoreData and Part000 separately.
        for stage in ('compile', 'replay', 'audit'):
            path = directory / (stage + '.json')
            record = read_json(path)
            assert record['status'] == 'PASSED' and record['returncode'] == 0
            assert record['source_sha256'] == pin['source_sha256'] and record['object_sha256'] == pin['object_sha256']
            checked(directory / (stage + '.log'), record['log_sha256'])
            if 'runtime' in record:
                assert record['runtime'] == plan['runtime']
            else:
                assert record['checker_sha256'] == plan['runtime']['checker_binary_sha256']
                assert record['lean_version'] == plan['runtime']['lean_version']
            receipts.append({'stage': stage, 'receipt_sha256': sha(path), 'log_sha256': record['log_sha256']})
        inventory = parse_axiom_inventory((directory / 'audit.log').read_text())
        assert [name for name, _ in inventory] == endpoints
        assert all(set(axioms) <= set(plan['allowed_axioms']) for _, axioms in inventory)
        inherited[module] = {'source_sha256': pin['source_sha256'], 'object_sha256': pin['object_sha256'],
                             'original_stage_receipts': receipts}
    return inherited


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--results', type=Path, required=True)
    args = parser.parse_args()
    work, results = args.work.resolve(), args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    try:
        plan = verify_controls()
        activation = read_json(CONTROL / 'activation.json')
        assert activation['enabled'] and activation['local_011_reconciled'], 'Root review / local-stage reconciliation is pending'
        assert not work.exists(), 'Use a fresh isolated CI work directory'
        work.mkdir(parents=True)
        shutil.copytree(CONTROL, results / 'controls', ignore=shutil.ignore_patterns('__pycache__'))
        inputs = fetch_inputs(plan, work, results)
        checkpoint = restore_checkpoints(plan, inputs, work, results)
        runtime_spec = next(x for x in plan['artifacts'] if x['name'] == 'runtime')
        with zipfile.ZipFile(inputs / 'runtime.zip') as bundle:
            runtime_receipt = json.loads(bundle.read('export_receipt.json'))
            assert runtime_receipt['bundle_sha256'] == runtime_spec['bundle_sha256']
            assert runtime_receipt['bundle_bytes'] == runtime_spec['bundle_bytes']
            assert runtime_receipt['manifest_sha256'] == runtime_spec['manifest_sha256']
        runtime_destination = work / 'native_runtime'
        # Tool restoration probes are CI-only and are separately recorded, never proof acceptances.
        with (results / 'runtime_restore.log').open('w') as log:
            process = subprocess.run([sys.executable, str(CONTROL / 'restore_runtime_portable.py'),
                '--artifact', str(inputs / 'runtime.zip'), '--artifact-sha256', runtime_spec['sha256'],
                '--destination', str(runtime_destination)], stdout=log, stderr=subprocess.STDOUT, timeout=1200)
        for name in ('NATIVE_RUNTIME_READY.json', 'NATIVE_RUNTIME_FAILED.json'):
            if (runtime_destination / name).exists():
                copy_exact(runtime_destination / name, results / name)
        assert process.returncode == 0, 'Pinned runtime restoration failed; inspect runtime_restore.log'
        runtime_ready = read_json(runtime_destination / 'NATIVE_RUNTIME_READY.json')
        assert runtime_ready['lean_sha256'] == plan['runtime']['lean_binary_sha256']
        assert runtime_ready['checker_sha256'] == plan['runtime']['checker_binary_sha256']
        leanroot = work / 'lean'
        leanroot.mkdir()
        for module, pin in plan['frozen_imports'].items():
            if not module.startswith('P196.'):
                checked(runtime_destination / 'runtime/toolchain/lib/lean' / module_path(module, '.olean'), pin['object_sha256'])
                continue
            if any(spec.get('module') == module for spec in plan['artifacts']):
                continue
            for suffix, key in (('.lean', 'source_sha256'), ('.olean', 'object_sha256')):
                copy_exact(checkpoint / 'lean' / module_path(module, suffix), leanroot / module_path(module, suffix), pin[key])
        for spec in plan['artifacts']:
            if 'module' in spec:
                restore_export(spec, inputs, leanroot, results, plan['frozen_imports'][spec['module']])
        for item in plan['modules']:
            candidates = [p for p in checkpoint.rglob(item['module'].rsplit('.', 1)[-1] + '.lean')
                          if sha(p) == item['source_sha256']]
            assert candidates, 'Frozen source missing: ' + item['module']
            target = copy_exact(candidates[0], leanroot / module_path(item['module'], '.lean'), item['source_sha256'])
            assert direct_imports(target) == item['imports']
            copy_exact(target, results / 'sources' / module_path(item['module'], '.lean.txt'))
        inherited = check_retained_acceptance(plan, checkpoint)
        atomic_json(results / 'inherited_relocation_bindings.json', inherited)
        ready = {'schema': 'p196-r22-isolated-transport-inputs-v1', 'status': 'RESTORED_EXACT_INPUTS',
                 'work': str(work), 'lean_root': str(leanroot), 'runtime_ready': runtime_ready,
                 'plan_sha256': sha(CONTROL / 'plan.json'), 'checkpoints': plan['checkpoints'],
                 'artifacts': plan['artifacts'], 'new_p196_native_calls': 0,
                 'inherited_relocation_bindings_sha256': sha(results / 'inherited_relocation_bindings.json')}
        atomic_json(results / 'INPUTS_READY.json', ready)
        print(json.dumps({'status': ready['status'], 'project_objects_reused': 3, 'targets': 1, 'endpoints': 276}), flush=True)
    except BaseException as error:
        atomic_json(results / 'RESTORE_FAILED.json', {'status': 'FAILED', 'type': type(error).__name__,
                    'error': str(error), 'new_p196_native_calls': 0})
        raise


if __name__ == '__main__':
    main()
