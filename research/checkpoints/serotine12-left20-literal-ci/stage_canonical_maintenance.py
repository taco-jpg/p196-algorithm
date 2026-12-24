"""Stage exact pending R12 source bytes in a separate canonical maintenance tree.

This performs source binding only. It invokes no Lean, checker or proof verifier.
The workflow must still run every unchanged canonical maintenance command.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import zipfile

CANONICAL_COMMIT = '2d1a3fbb725fe120271bc3e321fc3b875ae0f421'
SOURCE_COMMIT = '9eec97deffa0cb79966b6a4ec3fa9405e989cb5f'
SOURCE_TREE = '172cf394260ca7412dd16424cfd625bb72e4a457'
ARCHIVE_TREE = 'd2af4d1ae8810fe475f6a244413866df2d28b077'
INPUT_BLOB = '210350239a4b99662277d6d58059a11db85546ef'
PREFIX = Path('research/checkpoints/serotine12-eighteen-charged/source-only')
PACKET = Path('research/checkpoints/serotine12-left20-literal-ci')
HELPER = str(PACKET / 'stage_canonical_maintenance.py')
WORKFLOW = '.github/workflows/serotine12-left20-literal-ci.yml'

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def git(root, *arguments):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
    return subprocess.check_output(['git', '-C', str(root), *arguments], env=env)

def text_git(root, *arguments):
    return git(root, *arguments).decode().strip()

def stage(proof, canonical, evidence):
    proof, canonical = proof.resolve(), canonical.resolve()
    require(proof != canonical, 'A separate maintenance checkout is required')
    require(text_git(canonical, 'rev-parse', 'HEAD') == CANONICAL_COMMIT,
            'Unexpected canonical maintenance commit')
    require(text_git(proof, 'rev-parse', SOURCE_COMMIT + '^{tree}') == SOURCE_TREE,
            'Historical source commit/tree mismatch')
    require(text_git(proof, 'rev-parse', SOURCE_COMMIT + ':' + str(PREFIX)) == ARCHIVE_TREE,
            'Historical archive tree mismatch')
    git(canonical, 'diff', '--exit-code', 'HEAD', '--', 'tools', 'docs/audit', 'lean')
    original_input = git(proof, 'show', SOURCE_COMMIT + ':' + str(PACKET / 'inputs.json'))
    require(blob(original_input) == INPUT_BLOB, 'Historical proof input identity mismatch')
    original = json.loads(original_input)
    current = json.loads((proof / PACKET / 'inputs.json').read_text())
    require(set(current) == set(original), 'Unexpected proof input fields')
    for key in original:
        if key != 'file_sha256':
            require(current[key] == original[key], 'Proof contract changed: ' + key)
    require(set(current['file_sha256']) - set(original['file_sha256']) <= {HELPER},
            'Unexpected additional proof input pins')
    for name in set(current['file_sha256']) - set(original['file_sha256']):
        require(sha((proof / name).read_bytes()) == current['file_sha256'][name],
                'Additional input pin differs from its actual bytes: ' + name)
    for name, expected in original['file_sha256'].items():
        if name == WORKFLOW:
            expected = current['file_sha256'][name]
        else:
            require(current['file_sha256'].get(name) == expected, 'Original input pin changed: ' + name)
        require(sha((proof / name).read_bytes()) == expected, 'Actual input changed: ' + name)
    for name, expected in original['unchanged_policy_sha256'].items():
        require(sha((proof / name).read_bytes()) == expected, 'Proof policy changed: ' + name)
    for module, entry in original['source_closure'].items():
        require(sha((proof / entry['path']).read_bytes()) == entry['sha256'],
                'Actual source closure changed: ' + module)
    source = proof / PREFIX
    pinned_files = {}
    for item in git(proof, 'ls-tree', '-rz', SOURCE_COMMIT + ':' + str(PREFIX)).split(b'\0'):
        if not item:
            continue
        header, name = item.decode().split('\t')
        mode, kind, identity = header.split()
        require(kind == 'blob' and mode in ('100644', '100755'), 'Unexpected archived entry: ' + name)
        raw = (source / name).read_bytes()
        require(blob(raw) == identity, 'Archived source differs from immutable commit: ' + name)
        pinned_files[name] = {'mode': mode, 'bytes': len(raw), 'git_blob': identity, 'sha256': sha(raw)}
    raw_manifest = (source / 'manifest.json').read_bytes()
    manifest = json.loads(raw_manifest)
    bindings = manifest['all_source_bindings']
    require(len(bindings) == manifest['new_module_count'] == 41, 'Expected exactly 41 modules')
    require(manifest['new_endpoint_count'] == current['registered_endpoint_count'] == 42,
            'Expected exactly 42 endpoints')
    require([row['module'] for row in bindings] == current['target_modules'], 'Module sequence changed')
    require(manifest['registered_endpoints'] == current['registered_endpoints'], 'Endpoint sequence changed')
    bound = []
    for row in bindings:
        active = Path(row['path'])
        relative = active.relative_to('lean/P196/NeutralNineBoundaryClock/EighteenCharged')
        retained = relative.as_posix() + '.txt'
        raw = (proof / active).read_bytes()
        require(raw == (source / retained).read_bytes() and len(raw) == row['bytes']
                and sha(raw) == row['sha256'], 'Active proof source differs from archive: ' + str(active))
        bound.append({'module': row['module'], 'proof_source': str(active),
                      'retained_source': str(PREFIX / retained), 'sha256': row['sha256']})
    destination = canonical / PREFIX
    require(not destination.exists(), 'Refuse to overwrite an existing canonical archive')
    destination.mkdir(parents=True)
    files = {}
    for name, pin in sorted(pinned_files.items()):
        retained = 'manifest.original.json.txt' if name == 'manifest.json' else name
        target = destination / retained
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, target)
        target.chmod(0o755 if pin['mode'] == '100755' else 0o644)
        require(blob(target.read_bytes()) == pin['git_blob'], 'Copied archive identity changed: ' + name)
        files[retained] = {'sha256': pin['sha256'], 'bytes': pin['bytes']}
    # Preserve original repository-relative paths as real archive members.
    # The unchanged reference gate resolves those paths through its canonical
    # archive catalog; no active Lean file or reference exception is introduced.
    archive_name = 'historical-proof-sources.zip'
    archive_path = destination / archive_name
    members = {row['path']: (proof / row['path']).read_bytes() for row in bindings}
    members[str(PREFIX / 'manifest.json')] = raw_manifest
    with zipfile.ZipFile(archive_path, 'w', compression=zipfile.ZIP_STORED) as archive:
        for name, raw in sorted(members.items()):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, raw)
    with zipfile.ZipFile(archive_path) as archive:
        require(set(archive.namelist()) == set(members), 'Historical source archive member set changed')
        for name, raw in members.items():
            require(archive.read(name) == raw, 'Historical source archive bytes changed: ' + name)
    archive_raw = archive_path.read_bytes()
    files[archive_name] = {'sha256': sha(archive_raw), 'bytes': len(archive_raw)}
    require('files' not in manifest and 'canonical_preservation' not in manifest,
            'Original manifest already contains migration fields')
    preserved = dict(manifest)
    preserved['canonical_preservation'] = {
        'original_commit': SOURCE_COMMIT, 'original_subtree': ARCHIVE_TREE,
        'original_manifest_path': str(PREFIX / 'manifest.json'),
        'original_manifest_sha256': sha(raw_manifest),
        'retained_original_manifest': 'manifest.original.json.txt',
        'original_path_archive': archive_name,
        'original_path_archive_sha256': sha(archive_raw),
        'original_path_archive_members': len(members),
        'scope': 'Exact pending source preservation; no compilation or active-module registration',
        'mathematical_fields_unchanged': True,
    }
    preserved['files'] = files
    (destination / 'manifest.json').write_text(json.dumps(preserved, indent=2) + '\n')
    require({key: preserved[key] for key in manifest} == manifest, 'Original mathematical fields changed')
    git(canonical, 'diff', '--exit-code', 'HEAD', '--', 'tools', 'docs/audit', 'lean')
    record = {
        'status': 'SOURCE_BINDING_PASS_MAINTENANCE_GATES_PENDING',
        'canonical_commit': CANONICAL_COMMIT, 'original_source_commit': SOURCE_COMMIT,
        'proof_checkout_head': text_git(proof, 'rev-parse', 'HEAD'),
        'archive_subtree': ARCHIVE_TREE, 'original_manifest_sha256': sha(raw_manifest),
        'compatibility_manifest_sha256': sha((destination / 'manifest.json').read_bytes()),
        'retained_original_files': len(pinned_files), 'compatibility_hash_records': len(files),
        'original_path_archive_sha256': sha(archive_raw),
        'original_path_archive_members': len(members),
        'active_historical_sources_bound': len(bound),
        'registered_endpoint_count': 42, 'actual_source_closure_bound': len(current['source_closure']),
        'source_bindings': bound, 'canonical_tools_and_preservation_data_unchanged': True,
        'active_canonical_lean_tree_unchanged': True, 'native_invocations': 0,
        'proof_acceptance_claimed': False,
    }
    evidence.mkdir(parents=True, exist_ok=True)
    (evidence / 'maintenance_source_binding.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({key: record[key] for key in ('status', 'canonical_commit',
          'active_historical_sources_bound', 'registered_endpoint_count', 'actual_source_closure_bound')}))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=Path.cwd())
    parser.add_argument('--canonical-root', type=Path, required=True)
    parser.add_argument('--evidence-root', type=Path, required=True)
    args = parser.parse_args()
    stage(args.proof_root, args.canonical_root, args.evidence_root)

if __name__ == '__main__':
    main()
