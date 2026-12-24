"""Validate accepted Nat12 in its original context; never execute proof tools.

The original three-dependency and recursive window-prefix validators remain
unchanged. This adapter adds the completed final twelve-endpoint audit before
exporting the three already accepted source/object pairs to a new consumer.
"""
from pathlib import Path, PurePosixPath
import json
import re
import stat
import tempfile
import zipfile

from window_dependencies import inspect_dependencies
from window_reuse import ALLOWED, FLAGS, TARGETS, axioms, digest_bytes, digest_file, inspect_window_prior


def inspect_nat12(path, expected, current):
    path = Path(path)
    if (path.stat().st_size != expected['artifact_bytes']
            or digest_file(path) != expected['artifact_sha256']):
        raise RuntimeError('Nat12 original artifact size or hash differs')
    if expected['modules'] != TARGETS or set(expected['object_hashes']) != set(TARGETS):
        raise RuntimeError('Nat12 reuse must include all three completed modules')

    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        names = [info.filename for info in infos]
        if len(names) != len(set(names)):
            raise RuntimeError('Duplicate Nat12 archive member')
        for info in infos:
            rel = PurePosixPath(info.filename)
            if (rel.is_absolute() or '..' in rel.parts or '\\' in info.filename
                    or stat.S_ISLNK(info.external_attr >> 16)):
                raise RuntimeError('Unsafe Nat12 archive member')

        def read(name, sha=None):
            info = archive.getinfo(name)
            if info.is_dir() or info.file_size > 64 * 1024**2:
                raise RuntimeError('Invalid selected Nat12 archive member')
            data = archive.read(name)
            if sha is not None and digest_bytes(data) != sha:
                raise RuntimeError('Nat12 member hash differs: ' + name)
            return data

        def obj(name):
            return json.loads(read(name))

        old = json.loads(read('manifest.json', expected['manifest_sha256']))
        if old['schema'] != 'p196-r75-window-retention-gate-v1':
            raise RuntimeError('Nat12 artifact is not the original window gate')
        if (old['runtime'] != current['runtime']
                or old['archives']['runtime'] != current['archives']['runtime']):
            raise RuntimeError('Nat12 and consumer runtime identities differ')
        pinned = {item['module']: item for item in current['expected_dependency_bindings']}
        if len(pinned) != len(current['expected_dependency_bindings']):
            raise RuntimeError('Duplicate consumer dependency binding')
        if [item['module'] for item in old['targets']] != TARGETS:
            raise RuntimeError('Nat12 target order differs')
        for target in old['targets']:
            module = target['module']
            want = pinned[module]
            if (target['sha256'] != want['source_sha256']
                    or target['bytes'] != want['source_bytes']
                    or target['imports'] != want['imports']
                    or expected['object_hashes'][module] != want['object_sha256']):
                raise RuntimeError('Nat12 source/object contract differs: ' + module)

        # Restore only the two byte-pinned historical carriers. Their unchanged
        # validators reproduce the original dependency report in its own scope.
        with tempfile.TemporaryDirectory(prefix='p196-r75-nat12-original-') as scratch:
            root = Path(scratch)
            root7 = root / 'root7.tar.gz'
            own = root / 'own.zip'
            root7.write_bytes(read('dependencies/root7.tar.gz'))
            own.write_bytes(read('dependencies/own.zip'))
            dependencies = inspect_dependencies(root7, own, old)
        prefix = inspect_window_prior(path, expected, old, dependencies)
        if [item['module'] for item in prefix['modules']] != TARGETS:
            raise RuntimeError('Nat12 original acceptance is incomplete')

        result = obj('result.json')
        if (result['status'] != 'PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS'
                or result['failure'] is not None
                or result['dependency_compilations'] != 0
                or result['dependency_replays'] != 0
                or result['target_objects'] != expected['object_hashes']):
            raise RuntimeError('Nat12 final result is not completely accepted')
        fresh = set(result['accepted_targets'])
        reused = set(result['reused_targets'])
        if fresh & reused or fresh | reused != set(TARGETS):
            raise RuntimeError('Nat12 accepted/reused target partition differs')
        count = 3 * len(fresh) + 1
        if result['native_processes_started'] != count or result['stages'] != count:
            raise RuntimeError('Nat12 final native stage inventory differs')

        sources = {item['module']: item['source_sha256'] for item in prefix['modules']}
        objects = {item['module']: item['object_sha256'] for item in prefix['modules']}
        all_sources = {**dependencies['sources'], **sources}
        all_objects = {**dependencies['objects'], **objects}
        endpoints = [name for target in old['targets'] for name in target['endpoints']]
        if endpoints != old['endpoints'] or len(endpoints) != 12 or len(set(endpoints)) != 12:
            raise RuntimeError('Nat12 final endpoint inventory differs')

        audit_source = ''.join('import ' + module + '\n' for module in TARGETS)
        audit_source += '\nset_option autoImplicit false\nset_option Elab.async false\n'
        audit_source += ''.join('#check @' + name + '\n#print axioms ' + name + '\n'
                                for name in endpoints)
        if read('ImportedAudit.lean.txt') != audit_source.encode():
            raise RuntimeError('Nat12 original final type/axiom audit source differs')
        receipt = obj('imported-audit.json')
        if (receipt['stage'] != 'imported-audit' or receipt['kind'] != 'audit'
                or receipt['module'] is not None or receipt['status'] != 'PASSED'
                or type(receipt['exit_code']) is not int or receipt['exit_code'] != 0
                or receipt['timed_out'] is not False or receipt['error_class'] is not None
                or 'integrity_error' in receipt or receipt['policy'] != old['policy']
                or len(receipt['cpu_affinity']) != 1
                or receipt['source_hashes'] != all_sources
                or receipt['prior_objects'] != all_objects):
            raise RuntimeError('Nat12 final imported audit receipt did not pass exactly')
        cwd = PurePosixPath(receipt['cwd'])
        if cwd.name != 'work' or cwd.parent.name != 'p196-r75-window-' + str(expected['run_id']):
            raise RuntimeError('Nat12 final audit allocation directory differs')
        lean = str(cwd.parent / 'tools' / old['runtime']['lean_path'])
        if receipt['command'] != [lean, *FLAGS, 'ImportedAudit.lean']:
            raise RuntimeError('Nat12 final strict audit command differs')
        raw = read('logs/imported-audit.log', receipt['log_sha256']).decode(errors='strict')
        if re.search(r'\bwarning:|\berror:', raw):
            raise RuntimeError('Nat12 successful imported audit contains a diagnostic')
        observed = axioms(raw)
        if (set(observed) != set(endpoints)
                or any(not set(values) <= ALLOWED for values in observed.values())
                or result['imported_axioms'] != observed):
            raise RuntimeError('Nat12 original final axiom map differs')
        for name in endpoints:
            if not re.search(r'(?m)^@?' + re.escape(name) + r'\s*:', raw):
                raise RuntimeError('Nat12 final imported type is absent: ' + name)
        audit = obj('axiom-audit.json')
        if (audit['status'] != 'PASSED' or audit['expected'] != endpoints
                or audit['observed'] != observed or set(audit['allowed']) != ALLOWED
                or audit['objects'] != all_objects):
            raise RuntimeError('Nat12 final axiom acceptance record differs')

        for item in prefix['modules']:
            module = item['module']
            want = pinned[module]
            if len(read(item['object_member'], item['object_sha256'])) != want['object_bytes']:
                raise RuntimeError('Nat12 accepted object size differs: ' + module)

        return {
            'status': 'THREE_ORIGINAL_ACCEPTED_NAT12_DEPENDENCIES_VALIDATED_NO_NATIVE',
            'prior': expected,
            'modules': prefix['modules'],
            'sources': sources,
            'objects': objects,
            'original_dependencies': dependencies,
            'original_window_prefix': prefix,
            'original_result_sha256': digest_bytes(read('result.json')),
            'original_runtime_bindings_sha256': digest_bytes(read('runtime-bindings.json')),
            'final_audit': {
                'endpoints': endpoints,
                'source_sha256': digest_bytes(read('ImportedAudit.lean.txt')),
                'receipt_sha256': digest_bytes(read('imported-audit.json')),
                'log_sha256': receipt['log_sha256'],
                'acceptance_sha256': digest_bytes(read('axiom-audit.json')),
                'observed_axioms': observed,
                'original_command': receipt['command'],
                'exit_code': receipt['exit_code'],
                'source_hashes': all_sources,
                'object_hashes': all_objects,
            },
            'dependency_compilations': 0,
            'dependency_replays': 0,
        }
