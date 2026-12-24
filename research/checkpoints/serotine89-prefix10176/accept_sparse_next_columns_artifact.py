#!/usr/bin/env python3
"""Bind the actual completed run without re-executing any Lean proof."""
from pathlib import Path, PurePosixPath
import copy, hashlib, json, re, zipfile

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
ARCHIVE = Path('/tmp/r89-next-success-original.zip')
DEST = ROOT / 'accepted-51686278682'
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(('blob ' + str(len(b)) + '\0').encode() + b).hexdigest()
def write(name, value):
    p = DEST / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(value, indent=2) + '\n')

def main():
    data = ARCHIVE.read_bytes()
    assert len(data) == 15301512
    assert sha(data) == '942a42c528aac1c882a7e8c5627b074dbc3f37ba613f4a8a5fe5fc9e7434291d'
    DEST.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(ARCHIVE) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) == 127 and z.testzip() is None
        assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
        raw = {n: z.read(n) for n in names}
        result = json.loads(raw['result.json'])
        bindings = json.loads(raw['artifact-bindings.json'])
        assert bindings['status'] == result['status'] == 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'
        assert all(n in raw and sha(raw[n]) == h for n, h in bindings['files'].items())
        assert result['source_commit'] == '61e7489ed5d10d4bfb479b03c1d9285ccfcab756'
        assert result['accepted_import_count'] == 6 and result['new_endpoint_count'] == 1
        assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
        assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
        assert json.loads(raw['preflight.json'])['status'] == 'READY'
        runtime = json.loads(raw['runtime.json'])
        assert runtime == result['runtime']
        assert runtime['checker_source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
        assert runtime['checker_binary_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
        assert runtime['lean_binary_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
        assert not runtime['local_runtime_identity_substituted'] and runtime['cache_builds'] == 0
        plan = json.loads(raw['packet/plan.json'])
        assert raw['packet/plan.json'] == (ROOT / 'sparse-seventeen-next-columns-gate/plan.json').read_bytes()
        assert len(result['targets']) == len(plan['modules']) == 1
        modules = []
        for index, (target, expected) in enumerate(zip(result['targets'], plan['modules']), 1):
            module = target['module']
            assert module == expected['module']
            assert target['endpoints'] == expected['endpoints']
            assert target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
            mp = module.replace('.', '/')
            source = raw['work/sources/' + mp + '.lean']
            obj = raw['work/module-objects/' + mp + '.olean']
            audit = raw['work/audits/' + module.rsplit('.', 1)[1] + 'Audit.lean']
            assert source == (REPO / expected['source']['path']).read_bytes()
            assert audit == (REPO / expected['audit']['path']).read_bytes()
            assert sha(source) == expected['source']['sha256'] == target['source_sha256']
            assert sha(audit) == expected['audit']['sha256']
            assert sha(obj) == target['object_sha256']
            stages = target['stages']
            assert [s['stage'] for s in stages] == ['compile', 'replay', 'audit']
            prefix = '%02d-%s/' % (index, module.rsplit('.', 1)[1])
            for rec in stages:
                stage = rec['stage']
                assert json.loads(raw[prefix + stage + '.json']) == rec
                assert rec['status'] == 'PASSED' and rec['returncode'] == 0
                assert rec['object_sha256'] == sha(obj) and rec['object_bytes'] == len(obj)
                assert rec['limits']['threads'] == 1 and len(rec['limits']['cpu_affinity']) == 1
                assert rec['limits']['address_space_bytes'] == 8 * 1024**3
                assert rec['limits']['wall_seconds'] == rec['limits']['cpu_seconds'] == 1200
                for stream in ['stdout', 'stderr']:
                    b = raw[prefix + stage + '.' + stream + '.log']
                    assert sha(b) == rec[stream]['sha256'] and len(b) == rec[stream]['bytes']
                text = (raw[prefix + stage + '.stdout.log'] + raw[prefix + stage + '.stderr.log']).decode()
                if stage == 'replay':
                    assert 'replaying ' + module in text
                else:
                    assert all(flag in rec['command'] for flag in ['-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'])
                    found = {m.group(1): [a.strip() for a in m.group(2).split(',') if a.strip()] for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
                    assert found == rec['endpoint_axioms'] and set(found) == set(target['endpoints'])
                    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in found.values())
                if stage != 'compile':
                    assert rec['input_object_sha256'] == sha(obj)
            modules.append({'module': module, 'endpoints': target['endpoints'], 'source_bytes': len(source), 'source_sha256': sha(source), 'audit_bytes': len(audit), 'audit_sha256': sha(audit), 'object_bytes': len(obj), 'object_sha256': sha(obj), 'stages': stages, 'acceptance_kind': 'original_target_only_receipts', 'accepted_key': None, 'trace': None})
        target_objects = {'work/module-objects/' + m['module'].replace('.', '/') + '.olean' for m in modules}
        selected = [n for n in names if not n.startswith('packet/') and (not n.startswith('work/module-objects/') or n in target_objects)]
        assert len(selected) == 23
        for n in selected:
            p = DEST / n
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(raw[n])
        portable = DEST / 'proof-evidence.zip'
        with zipfile.ZipFile(portable, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
            for n in selected:
                out.writestr(copy.copy(z.getinfo(n)), raw[n])
        pd = portable.read_bytes()
        manifest = {'original_artifact_bytes': len(data), 'original_artifact_sha256': sha(data), 'original_members': len(names), 'portable_members': len(selected), 'members': [{'path': n, 'bytes': len(raw[n]), 'sha256': sha(raw[n]), 'portable': n in selected, 'omission_basis': None if n in selected else 'Unchanged producing packet or previously accepted dependency; original descriptor and immutable producing candidate preserve exact bytes.'} for n in names]}
        write('original-artifact-manifest.json', manifest)
        acceptance = {'status': 'ACCEPTED_ONE_MODULE_ONE_ENDPOINT', 'source_commit': result['source_commit'], 'run_id': 51686278682, 'job_id': 159773533048, 'artifact_id': 17808877368, 'modules': modules, 'result_sha256': sha(raw['result.json']), 'original_artifact_bytes': len(data), 'original_artifact_sha256': sha(data), 'original_members': len(names), 'portable_members': len(selected), 'portable_bytes': len(pd), 'portable_sha256': sha(pd), 'portable_git_blob': blob(pd), 'accepted_import_count': 6, 'old_dependency_compiles': 0, 'old_dependency_replays': 0, 'standard_axioms_only': True, 'p196_status': 'UNRESOLVED'}
        write('ACCEPTANCE.json', acceptance)
        print(json.dumps(acceptance))

if __name__ == '__main__':
    main()
