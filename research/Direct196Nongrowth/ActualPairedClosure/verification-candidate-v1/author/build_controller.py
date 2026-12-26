#!/usr/bin/env python3
"""Reproduce the exact actual20 controller from Root's frozen text bundle.

Old binary/trace bodies are never fetched or synthesized. Their existing Git
leaves become explicit immutable references in the strict payload. The local
payload-data directory is therefore intentionally incomplete for native use.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import frozen_input_binding as binding


def tree(files):
    root = {}
    for name, value in files.items():
        node = root
        parts = binding.relative(name).parts
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        if parts[-1] in node:
            raise ValueError('Duplicate Git path')
        node[parts[-1]] = value['git_blob']
    records = []
    def emit(node, path):
        entries = []
        for name, value in node.items():
            is_tree = isinstance(value, dict)
            digest = emit(value, path + name + '/') if is_tree else value
            entries.append((name + ('/' if is_tree else ''), name, digest, is_tree))
        raw = b''.join((('40000' if is_tree else '100644') + ' ' + name).encode() + b'\0' + bytes.fromhex(digest)
                       for _, name, digest, is_tree in sorted(entries))
        digest = hashlib.sha1(b'tree ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        records.append({'path': path[:-1], 'sha': digest, 'entries': len(entries)})
        return digest
    return emit(root, ''), records


def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def build(inputs, output):
    inputs, output = Path(inputs).absolute(), Path(output).absolute()
    output.mkdir(parents=True, exist_ok=True)
    payload = output / 'payload-data'
    if payload.exists():
        shutil.rmtree(payload)
    payload.mkdir()
    origin_raw = (inputs / 'BUNDLE_ORIGIN.json').read_bytes()
    origin = json.loads(origin_raw)
    input_checks = []
    for name, expected in origin['files'].items():
        raw = (inputs / name).read_bytes()
        binding.require(binding.pin(raw) == expected, 'Root frozen input body differs: ' + name)
        input_checks.append({'path': name, 'pin': expected})
    binding.require(len(input_checks) == 128, 'Root bundle count differs')
    plan = json.loads(binding.exact(inputs / 'NEW20_FULL22_PLAN.json', binding.PLAN_PIN))
    old = json.loads(binding.exact(inputs / 'ACCEPTED_OLD57_INPUTS.json', binding.OLD_PIN))
    inline = {}
    def add(name, raw):
        binding.relative(name)
        binding.require(name not in inline, 'Duplicate inline body')
        inline[name] = raw
        write(payload / name, raw)
    for row in plan['modules']:
        prefix = 'targets/' + row['module'].rsplit('.', 1)[1] + '/'
        for name in ['source.lean.txt', 'ImportedAudit.lean.txt', 'ENDPOINTS.json']:
            add(prefix + name, (inputs / prefix / name).read_bytes())
    for name in list(binding.DOCUMENTS) + ['BUNDLE_ORIGIN.json', 'RUNTIME_AUTHORITY.json', 'AUDIT_RENDER_ORDERS.json']:
        add('provenance/' + name, (inputs / name).read_bytes())
    for name in sorted(binding.CODE_FILES):
        source = inputs / 'helpers' / name if name in binding.HELPERS else HERE / 'src' / name
        add(name, source.read_bytes())
    add('history/physical_four_gate.py', (inputs / 'helpers/physical_four_gate.py').read_bytes())
    add('workflow.template.yml', (HERE / 'src/workflow.template.yml').read_bytes())
    references = {}
    for module in old['old_order']:
        record = old['modules'][module]
        for field, suffix in [('source', '.lean'), ('object', '.olean'), ('selected_trace', '.trace')]:
            if record.get(field) is None:
                continue
            name = 'work/' + module.replace('.', '/') + suffix
            expected = binding.core_pin(record[field])
            references[name] = {'pin': expected, 'repository': 'taco-jpg/p196-algorithm',
                                'commit': binding.CANONICAL,
                                'path': binding.CANONICAL_DIRECTORY + '/accepted-work/' + module.replace('.', '/') + suffix,
                                'mode': '100644', 'type': 'blob', 'authority': binding.OLD_PIN,
                                'body_read_by_author': suffix == '.lean'}
            if suffix == '.lean':
                raw = (inputs / ('old-sources/' + module.replace('.', '/') + '.lean.txt')).read_bytes()
                binding.require(binding.pin(raw) == expected, 'Actual selected source cache differs')
                write(payload / name, raw)
    binding.require(len(inline) == 77 and len(references) == 119 and not set(inline) & set(references), 'Payload counts differ')
    files = {name: binding.pin(raw) for name, raw in inline.items()}
    files.update({name: row['pin'] for name, row in references.items()})
    manifest = {'schema': 'p196-actual20-strict-payload-v1', 'canonical_commit': binding.CANONICAL,
                'scope': binding.SCOPE, 'files': binding.ordered_files(files),
                'review_metadata_policy': 'Independent review/publication metadata must remain outside this exact196-file membership',
                'copy_policy': 'Root original57 accepted source/object pairs plus exactly five selected traces; zero old native',
                'original_zip_policy': 'All current original packet/run files preserved; one Root-exclusive later ZIP intake; no console object encoding'}
    manifest_raw = binding.dumps(manifest)
    write(payload / 'payload_manifest.json', manifest_raw)
    context = binding.read_context(payload)
    rows, selected, validation = binding.validate_texts(payload, context)
    control, generated = binding.prepare_model(payload, manifest, manifest_raw, context, rows, selected, validation)
    control_raw = binding.dumps(control)
    expected = output / 'expected'
    expected.mkdir(exist_ok=True)
    write(expected / 'PREPARED_CONTROL.json', control_raw)
    write(expected / 'SOURCE_AND_DESCRIPTOR_VALIDATION.json', binding.dumps(validation))
    write(expected / 'EXPECTED_COPY_RECEIPT.json', generated['evidence/OLD57_COPY_RECEIPT.json'])
    workflow = inline['workflow.template.yml'].decode().replace('__PAYLOAD_MANIFEST_SHA256__', binding.pin(manifest_raw)['sha256']).replace('__PREPARED_CONTROL_SHA256__', binding.pin(control_raw)['sha256'])
    binding.require('__PAYLOAD_' not in workflow and '__PREPARED_' not in workflow, 'Unrendered workflow pin')
    write(output / 'WORKFLOW.yml', workflow.encode())
    payload_files = dict(files)
    payload_files['payload_manifest.json'] = binding.pin(manifest_raw)
    tree_sha, tree_records = tree(payload_files)
    readback = {'schema': 'p196-actual20-local-construction-status-v1',
                'status': 'DATA_ONLY_FROZEN_CONTROLLER_NATIVE_AND_REMOTE_PUBLICATION_PENDING',
                'root_bundle': binding.pin(origin_raw), 'root_input_files_verified': 128,
                'scope': binding.SCOPE, 'inline_files': len(inline), 'immutable_references': len(references),
                'actual_old_source_bodies_used': 57, 'old_object_or_trace_bodies_read': 0,
                'old_object_or_trace_bodies_materialized': 0,
                'payload_files_including_manifest': len(payload_files), 'payload_tree': tree_sha,
                'payload_trees_including_root': len(tree_records),
                'manifest': binding.pin(manifest_raw), 'expected_control': binding.pin(control_raw),
                'expected_packet_files_excluding_control': len(control['files']),
                'workflow': binding.pin(workflow.encode()),
                'native_processes': 0, 'provider_original_acquisitions': 0,
                'candidate_or_ref_actions': 0,
                'descriptor_model_qualification': 'The expected control/copy receipt are future hosted expectations. No local positive actual-copy receipt is claimed because62 selected binary/trace bodies are intentionally absent.',
                'local_payload_qualification': 'payload-data is incomplete for production until Root installs all119 exact immutable Git reference leaves. It contains57 real source cache bodies; the62 object/trace bodies have not been fetched or fabricated.'}
    proposal = {'schema': 'p196-actual20-controller-proposal-v1',
                'status': 'FROZEN_INACTIVE_DATA_ONLY_PROPOSAL', 'repository': 'taco-jpg/p196-algorithm',
                'required_primary_parent': binding.CANONICAL,
                'branch': binding.BRANCH,
                'directory': 'research/checkpoints/serotine91-actual-paired-ancestry-verification-20261224',
                'workflow_path': '.github/workflows/serotine91-actual-paired-ancestry.yml',
                'scope': binding.SCOPE,
                'files': {name: {'content': raw.decode(), **binding.pin(raw)} for name, raw in sorted(inline.items())},
                'immutable_references': references,
                'manifest': {'content': manifest_raw.decode(), **binding.pin(manifest_raw)},
                'expected_prepared_control': {'content': control_raw.decode(), **binding.pin(control_raw)},
                'workflow': {'content': workflow, **binding.pin(workflow.encode())},
                'payload_tree': tree_sha, 'payload_trees': tree_records,
                'local_construction': readback,
                'required_independent_review': True,
                'activation_owner': 'Root only',
                'review_and_publication_metadata_outside_strict_payload': True,
                'original_intake': {'preferred': 'ONE_ZIP', 'log_downloads_now': 0, 'artifact_downloads_now': 0,
                                    'future_owner': 'Root only', 'artifact_name': 'serotine91-actual-paired-ancestry-${run_id}-${attempt}'}}
    raw = binding.dumps(proposal)
    write(output / 'CONTROLLER_PROPOSAL.json', raw)
    write(output / 'CONSTRUCTION_STATUS.json', binding.dumps(readback))
    write(output / 'IMMUTABLE_REFERENCE_MAP.json', binding.dumps(references))
    write(output / 'ROOT_BUNDLE_CHECKS.json', binding.dumps({'status': 'PASS', 'files': input_checks,
                                                          'origin': binding.pin(origin_raw), 'native_processes': 0}))
    return {**readback, 'proposal': binding.pin(raw)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, default=Path('/workspace/scratch/ab208c869d0b/root_actual20_frozen_inputs'))
    parser.add_argument('--output', type=Path, default=HERE / 'frozen')
    args = parser.parse_args()
    print(json.dumps(build(args.inputs, args.output), indent=2))
