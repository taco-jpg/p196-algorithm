#!/usr/bin/env python3
"""Prepare assembly metadata from retained source and accepted artifact receipts."""
import ast
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/scratch/41adaf5a294f')
PACKAGE = Path(__file__).resolve().parent
PREP = ROOT / 'post_v13_environment_delta/pattern24507_instances'
READBACK = PREP / 'hosted_continuation/accepted_readback'
BOOT = ROOT / 'post_v13_defect_delta/pattern24507_hosted_bootstrap'
REPO_PREFIX = 'reproduction/actual196_pattern24507_assembly_41ada'
MODULE_PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
INTERVALS = [(22, 22)] + [(23 + 16*i, min(38 + 16*i, 225)) for i in range(13)]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned(path, expected):
    raw = path.read_bytes()
    need(digest(raw) == expected, 'Immutable input differs: ' + str(path))
    return json.loads(raw)


def preserve(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        need(path.read_bytes() == raw, 'Frozen packet bytes differ: ' + str(path))
    else:
        path.write_bytes(raw)


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--freeze', action='store_true')
    args = parser.parse_args()
    source = pinned(PREP / 'manifest.json',
                    'd49ec5afe011180495f34fb0c98995cacb00772cfda3cfee23b58b2517dc99b8')
    assembly = pinned(PREP / 'assembly_manifest.json',
                      'c4cedc368e39515b43ce7ef6605be98d1f7aa46b5a237d7123671a6f9d1353d4')
    bootstrap = pinned(BOOT / 'plan.json',
                       '9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4')
    history = pinned(BOOT / 'completed_increments.json',
                     '5f6530be25c642490c1b3330b9f87ffb0b4d1b657e8082da09b289adc1cc8578')
    bootstrap_manifest = pinned(BOOT / 'package_manifest.json',
                                'bee9c44557f71653098a5a20b6563d2cd9bfa70c41586c0f78a02c943d0bb059')
    preserve(PACKAGE / 'source_manifest.original.json.snapshot', (PREP / 'manifest.json').read_bytes())
    preserve(PACKAGE / 'assembly_manifest.original.json.snapshot', (PREP / 'assembly_manifest.json').read_bytes())
    base = dict(bootstrap['exact_closure'])
    del base[bootstrap['target']]
    accepted = dict(base)
    for archive in history['archives']:
        for row in archive['modules']:
            pins = {'source': row['source_sha256'], 'object': row['object_sha256']}
            need(row['module'] not in accepted or accepted[row['module']] == pins, 'Historical import differs')
            accepted[row['module']] = pins
    inputs, pending = [], []
    for first, last in INTERVALS:
        directory = READBACK / f'parts{first:03d}_{last:03d}'
        if first == 22:
            readback_path = READBACK / 'part022_readback.json'
            manifest_path = READBACK / 'accepted_increment_022_022.json'
        else:
            readback_path = directory / 'readback.json'
            manifest_path = directory / 'increment_manifest.json'
        if not readback_path.exists() or not manifest_path.exists():
            pending.append([first, last])
            continue
        readback_raw, manifest_raw = readback_path.read_bytes(), manifest_path.read_bytes()
        readback, manifest = json.loads(readback_raw), json.loads(manifest_raw)
        need(manifest['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
             (manifest['first_part'], manifest['last_part']) == (first, last), 'Accepted interval differs')
        if first == 22:
            # The first recovered same-object increment has its own complete intake schema.
            need(readback['status'] == 'PASS_EXACT_SAME_OBJECT_HOSTED_REPLAY_AND_AUDIT' and
                 readback['source_recompile'] is False and
                 readback['extra_proof_executions_during_readback'] == 0,
                 'Part022 intake is incomplete')
            artifact_id = 17798133166
            artifact_bytes = 123295
            artifact_sha = '76939fe4da00e6ab3a6e8895e421f23acba4e6099d5e6645144c6bc8ad527801'
            inner_bytes = 128080
            inner_sha = '8f565d838942b571471101a169653eff44454b63111eaa5e2dca3b1ee0955e62'
            need(readback['artifact_id'] == artifact_id and readback['artifact_bytes'] == artifact_bytes and
                 readback['artifact_sha256'] == artifact_sha and readback['inner_archive_bytes'] == inner_bytes and
                 readback['inner_archive_sha256'] == inner_sha, 'Part022 artifact readback differs')
            need(digest(manifest_raw) == '3e69780d80854717b3bddd442241898ba5a9d3cd0485ea8f7e7e3c32e531410d',
                 'Part022 original accepted manifest differs')
        else:
            need(readback['status'] == 'PASS_ALL_SOURCE_OBJECT_LOG_RECEIPT_AND_CLOSURE_PINS' and
                 readback['first'] == first and readback['last'] == last and
                 readback['increment_manifest_sha256'] == digest(manifest_raw) and
                 readback['proof_executions'] == 0, 'Completed artifact readback differs')
            artifact_id, artifact_bytes, artifact_sha = (readback['artifact_id'], readback['artifact_bytes'],
                                                        readback['artifact_sha256'])
            inner_bytes, inner_sha = readback['inner_archive_bytes'], readback['inner_archive_sha256']
        for row in manifest['modules']:
            original = source['modules'][row['index'] + 1]
            need(row['module'] == original['module'] and row['source_sha256'] == original['sha256'] and
                 row['saved_ids'] == original['saved_ids'] and row['endpoints'] == original['endpoints'],
                 'Saved accepted source identity differs')
            pins = {'source': row['source_sha256'], 'object': row['object_sha256']}
            need(row['module'] not in accepted or accepted[row['module']] == pins, 'Accepted object differs')
            accepted[row['module']] = pins
        relative = f'owner_readbacks/parts{first:03d}_{last:03d}.json'
        preserve(PACKAGE / relative, readback_raw)
        inputs.append({'first': first, 'last': last, 'artifact_id': artifact_id,
                       'artifact_bytes': artifact_bytes, 'artifact_sha256': artifact_sha,
                       'run_id': 51660545051,
                       'inner_name': f'P196_Pattern24507_Accepted_Parts{first:03d}_{last:03d}.zip',
                       'inner_bytes': inner_bytes, 'inner_sha256': inner_sha,
                       'increment_manifest_sha256': digest(manifest_raw),
                       'owner_readback_path': relative, 'owner_readback_sha256': digest(readback_raw)})
    modules = []
    for i, row in enumerate(assembly['modules']):
        relative = 'sources/' + row['module'].replace('.', '/') + '.lean.txt'
        raw = (ROOT / row['path']).read_bytes()
        need(digest(raw) == row['sha256'] and len(raw) == row['bytes'], 'Frozen assembly source differs')
        preserve(PACKAGE / relative, raw)
        if i:
            modules.append({'module': row['module'], 'source': {'path': relative, 'sha256': row['sha256'],
                                                               'bytes': row['bytes']},
                            'endpoints': row['endpoints'],
                            'compile_group': 'pattern24507_assembly_' + row['module'].rsplit('.', 1)[1].lower() + '_verification'})
    all_sources = {name: pins['source'] for name, pins in base.items()}
    for row in source['modules'] + assembly['modules']:
        need(row['module'] not in all_sources or all_sources[row['module']] == row['sha256'],
             'Frozen source union differs')
        all_sources[row['module']] = row['sha256']
    need(len(modules) == 16 and sum(len(r['endpoints']) for r in modules) == 68 and
         len(all_sources) == 282 and len(base) == 39, 'Assembly source scope differs')
    files = []
    for path in sorted(PACKAGE.rglob('*')):
        if not path.is_file() or '__pycache__' in path.parts or path.name in {'assembly_plan.draft.json', 'assembly_plan.json',
                                               'workflow_draft.yml', 'preparation_controls.json'}:
            continue
        need(not path.is_symlink(), 'Prepared source symlink')
        if path.suffix == '.py':
            ast.parse(path.read_bytes())
        raw = path.read_bytes()
        files.append({'path': str(path.relative_to(PACKAGE)), 'bytes': len(raw), 'sha256': digest(raw)})
    bootstrap_files = [{k: r[k] for k in ['path', 'bytes', 'sha256']} for r in bootstrap_manifest['files']]
    if 'package_manifest.json' not in {r['path'] for r in bootstrap_files}:
        raw = (BOOT / 'package_manifest.json').read_bytes()
        bootstrap_files.append({'path': 'package_manifest.json', 'bytes': len(raw), 'sha256': digest(raw)})
    plan = {'schema': 'p196-pattern24507-hosted-assembly-plan-v1',
            'status': 'PENDING_ACCEPTED_INCREMENT_INPUTS' if pending else 'FROZEN_READY_ALL226_ACCEPTED',
            'parent_commit': '1371d59290ecf758579af3989ceab01e09a0665b',
            'branch': 'research/41ada-pattern24507-assembly',
            'workflow_path': '.github/workflows/research-41ada-pattern24507-assembly.yml',
            'bootstrap_commit': 'bd813a009ba48b43310a428e26507a07291ec9c7',
            'bootstrap_package': 'reproduction/actual196_pattern24507_bootstrap_41ada',
            'bootstrap_files': bootstrap_files, 'bootstrap_plan_sha256': digest((BOOT / 'plan.json').read_bytes()),
            'original_source_manifest_sha256': digest((PREP / 'manifest.json').read_bytes()),
            'assembly_manifest_sha256': digest((PREP / 'assembly_manifest.json').read_bytes()),
            'modules': modules, 'endpoints': 68, 'base_imports': base, 'accepted_imports': accepted,
            'all_source_pins': all_sources, 'increment_inputs': inputs, 'pending_intervals': pending,
            'compiler_sha256': bootstrap['compiler_sha256'], 'checker_sha256': bootstrap['checker_sha256'],
            'compile_helper_sha256': '6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d',
            'replay_helper_sha256': '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359',
            'phases': [[0, 0], [1, 7], [8, 14], [15, 15]], 'files': files,
            'old_import_builds': 0, 'old_proof_replays': 0, 'new_formula_checks': 0,
            'saved_instances_assembled': 1808, 'full_saved_refutation': 'UNPROVED'}
    raw = (json.dumps(plan, indent=2) + '\n').encode()
    target = PACKAGE / ('assembly_plan.json' if args.freeze else 'assembly_plan.draft.json')
    if not args.freeze:
        target.write_bytes(raw)
    else:
        need(not pending and len(accepted) == 266 and len(inputs) == 14,
             'Complete accepted input closure is required before freezing')
        preserve(target, raw)
    print(json.dumps({'path': str(target), 'sha256': digest(raw), 'status': plan['status'],
                      'accepted_import_count': len(accepted), 'pending_intervals': pending,
                      'source_files': len(files), 'proof_executions': 0}))


if __name__ == '__main__':
    main()
