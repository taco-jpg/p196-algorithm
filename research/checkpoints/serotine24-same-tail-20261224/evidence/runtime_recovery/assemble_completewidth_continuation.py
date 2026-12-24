#!/usr/bin/env python3
"""Mechanical import-union assembly only; no proof/body edits or native jobs."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ee28969dc423')
SOURCES = ROOT / 'completewidth/P196/NeutralNineCap'
EVIDENCE = ROOT / 'evidence/runtime_recovery'
FROZEN = [
    ('EightBulkCompleteWidthWalk', '1919b0dfe68d55452f5c159d470a77c5ed2314caf558d650c7cfe5b417870919'),
    ('EightBulkCompleteWidthSuffixConsumer', '4970a5c837c9478faaabfe45f86cc7fea8b35207b5aaa3e051282e767d3cbb74'),
    ('EightBulkCompleteWidthLapSuffixConsumer', 'b79623201ec7b6c31f0ef2a91143653d521c2603c8344d887a0c58e0b9468fc4'),
    ('EightBulkCompleteWidthMassDefect', '5cc3e6b7a35838c9aed1ea689b1ca9a182c655e8815839c2379568f418de2e91')]
MODULE = 'P196.NeutralNineCap.EightBulkCompleteWidthContinuation'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put_exact(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, ('existing destination differs', str(path))
    else:
        path.write_bytes(data)
    assert path.read_bytes() == data

def frozen4_state():
    original = json.loads((EVIDENCE / 'original_prepared.json').read_text())
    result = {}
    for short, target in original['targets'].items():
        source_hash = sha(Path(target['source']).read_bytes())
        object_hash = sha(Path(target['object']).read_bytes())
        assert source_hash == target['source_sha256']
        assert object_hash == target['object_sha256']
        result[short] = {'source': target['source'], 'object': target['object'],
                         'source_sha256': source_hash, 'object_sha256': object_hash}
    return result

def main():
    before4 = frozen4_state()
    internal = {'P196.NeutralNineCap.' + name for name, _ in FROZEN}
    external_imports = []
    fragments = []
    for name, expected in FROZEN:
        source = SOURCES / (name + '.lean')
        data = source.read_bytes()
        assert sha(data) == expected, name
        lines = data.splitlines(keepends=True)
        imports, body_lines, removed = [], [], []
        offset = 0
        for index, line in enumerate(lines):
            found = re.fullmatch(rb'import ([A-Za-z0-9_.]+)\r?\n?', line)
            if found:
                module = found.group(1).decode()
                imports.append(module)
                removed.append({'line_number': index+1, 'start_byte': offset,
                                'end_byte_exclusive': offset+len(line),
                                'line_sha256': sha(line), 'module': module,
                                'kind': 'internal_draft_import' if module in internal else 'moved_to_import_union'})
                if module not in internal and module not in external_imports:
                    external_imports.append(module)
            else:
                body_lines.append(line)
            offset += len(line)
        body = b''.join(body_lines)
        assert not re.search(rb'^\s*import\s+', body, re.M), name
        assert not any(('`'+module).encode() in body for module in internal), 'private module-name dependency'
        namespace = re.findall(r'^namespace (\S+)', body.decode(), re.M)
        assert len(namespace) == 1
        endpoints = [namespace[0]+'.'+s for s in re.findall(r'^#print axioms (\S+)', body.decode(), re.M)]
        snapshot = EVIDENCE / 'continuation_sources' / (name+'.lean')
        put_exact(snapshot, data)
        fragments.append({'source': str(source), 'snapshot': str(snapshot),
                          'source_sha256': expected, 'source_bytes': len(data),
                          'imports': imports, 'removed_import_lines': removed,
                          'namespace': namespace[0], 'endpoints': endpoints,
                          'body_sha256': sha(body), 'body_bytes': len(body), '_body': body})

    dependencies = json.loads((EVIDENCE / 'suffix_dependencies.json').read_text())
    accepted = {e['module']: e for e in dependencies['accepted_imports']}
    inherited_bridge = 'P196.NeutralNineCap.EightBulkCompleteWidthBridge'
    assert all(n in accepted or n == inherited_bridge for n in external_imports)
    chunks = [('import '+name+'\n').encode() for name in external_imports]
    chunks.append(b'\n/-! SOURCE ONLY: mechanically assembled frozen drafts 5--8.\n'
                  b'Original namespaces and all non-import bytes are preserved.\n'
                  b'Compilation, official same-object replay, and imported axiom audits remain pending.\n-/\n')
    output = b''.join(chunks)
    for fragment in fragments:
        output += ('\n/-! Frozen body: '+fragment['namespace']+' -/\n').encode()
        fragment['aggregate_start_byte'] = len(output)
        output += fragment['_body']
        fragment['aggregate_end_byte_exclusive'] = len(output)
        assert output[fragment['aggregate_start_byte']:fragment['aggregate_end_byte_exclusive']] == fragment['_body']
    destination = SOURCES / 'EightBulkCompleteWidthContinuation.lean'
    put_exact(destination, output)
    for fragment in fragments:
        assert sha(Path(fragment['source']).read_bytes()) == fragment['source_sha256']
        del fragment['_body']
    after4 = frozen4_state()
    assert before4 == after4
    manifest = {
        'schema': 'p196-mechanical-completewidth-continuation-v1',
        'status': 'SOURCE_ONLY_NOT_COMPILED', 'module': MODULE,
        'source': str(destination), 'source_sha256': sha(output), 'source_bytes': len(output),
        'external_import_union': external_imports,
        'original_draft_count': len(fragments),
        'original_fragments': fragments,
        'endpoints': [s for f in fragments for s in f['endpoints']],
        'body_identity_check': 'Every aggregate fragment equals the exact original bytes after removing import lines only.',
        'original_hypotheses_edited': False, 'original_proof_bodies_edited': False,
        'original_namespaces_changed': False, 'original_draft_snapshots_unchanged': True,
        'frozen4_before': before4, 'frozen4_after': after4,
        'accepted_dependency_manifest': str(EVIDENCE / 'suffix_dependencies.json'),
        'accepted_dependency_manifest_sha256': sha((EVIDENCE / 'suffix_dependencies.json').read_bytes()),
        'existing_new_bridge': {'module': inherited_bridge,
                                'status': 'Exact previously strict-compiled object; its independent final gate must finish before continuation acceptance.'},
        'native_processes_launched': 0,
        'compiler_or_checker_run': False}
    path = EVIDENCE / 'completewidth_continuation_assembly.json'
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': manifest['status'], 'source': str(destination),
                      'source_sha256': sha(output), 'source_bytes': len(output),
                      'drafts': len(fragments), 'endpoints': len(manifest['endpoints']),
                      'external_imports': len(external_imports), 'body_edits': 0,
                      'manifest': str(path), 'manifest_sha256': sha(path.read_bytes()),
                      'frozen4_unchanged': True, 'native_processes': 0}))

if __name__ == '__main__':
    main()
