#!/usr/bin/env python3
"""Prepare deterministic cache-only recovery inputs. No compiler or remote use."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import re
import shutil
import tarfile

ROOT = Path(__file__).resolve().parent
ORIGINAL = Path('/workspace/scratch/e2a3b61ec171/p196-followup')
REPORT = ROOT.parent / 'ci/intake/provenance/active_full_92af_verification.json'
TARGETS = ['P196.PaperSpatialWeightsMod198.Verified', 'P196.PaperSpatialWeightsMod198.Linear']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    destination = ROOT / 'intake'
    destination.mkdir(exist_ok=False)
    def put(relative, data):
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    report = json.loads(REPORT.read_bytes())
    assert report['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1'
    assert sha(REPORT.read_bytes()) == '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
    seen, rows = set(), []
    def visit(module):
        if module == 'Std' or module in seen:
            return
        seen.add(module)
        raw = (ORIGINAL / 'lean' / (module.replace('.', '/') + '.lean')).read_bytes()
        assert sha(raw) == report['source_modules_sha256'][module], module
        imports = re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$', raw.decode(), re.M)
        for imported in imports:
            visit(imported)
        relative = 'sources/' + module.replace('.', '/') + '.lean'
        put(relative, raw)
        rows.append({'module': module, 'source_path': relative, 'source_bytes': len(raw),
                     'source_sha256': sha(raw), 'imports': imports,
                     'original_replay_key': report['phases']['kernel_replay']['accepted_module_keys'][module]})
    for target in TARGETS:
        visit(target)
    assert len(rows) == 22
    manifest = {'schema': 'p196-r72-original-saved104-cache-recovery-v1',
                'source_commit': report['source_commit'], 'original_run': 51571338698,
                'original_attempt': 1, 'targets': TARGETS,
                'original_report_sha256': sha(REPORT.read_bytes()), 'modules': rows,
                'status': 'PREPARED_NOT_EXECUTED', 'native_invocations': 0, 'new_theorem_credit': 0}
    put('manifest.json', (json.dumps(manifest, indent=2) + '\n').encode())
    put('extract_cache.py', (ROOT / 'extract_cache.py').read_bytes())
    put('original/active_full_92af_verification.json', REPORT.read_bytes())
    put('original/lean-toolchain', (ORIGINAL / 'lean/lean-toolchain').read_bytes())
    verify = (ORIGINAL / 'tools/verify.py').read_bytes()
    assert sha(verify) == report['verification_script_sha256']
    put('original/verify.py', verify)
    put('original/verify.yml', (ORIGINAL / '.github/workflows/verify.yml').read_bytes())
    files = [{'path': p.relative_to(destination).as_posix(), 'bytes': p.stat().st_size,
              'sha256': sha(p.read_bytes())} for p in sorted(destination.rglob('*')) if p.is_file()]
    contents = (json.dumps({'schema': 'p196-cache-recovery-content-inventory-v1', 'files': files}, indent=2) + '\n').encode()
    put('CONTENTS.json', contents)
    buffer = io.BytesIO()
    with gzip.GzipFile(filename='', fileobj=buffer, mode='wb', mtime=0) as gzip_file:
        with tarfile.open(fileobj=gzip_file, mode='w') as archive:
            for path in sorted(destination.rglob('*')):
                if not path.is_file():
                    continue
                data = path.read_bytes()
                member = tarfile.TarInfo(path.relative_to(destination).as_posix())
                member.size, member.mode, member.mtime = len(data), 0o444, 0
                archive.addfile(member, io.BytesIO(data))
    packet = buffer.getvalue()
    (ROOT / 'cache_recovery.tar.gz').write_bytes(packet)
    substitutions = {'@ARCHIVE_SHA256@': sha(packet), '@ARCHIVE_BYTES@': str(len(packet)),
                     '@CONTENTS_SHA256@': sha(contents), '@MEMBER_COUNT@': str(len(files) + 1)}
    workflow = (ROOT / 'workflow.template.yml').read_text()
    for before, after in substitutions.items():
        assert before in workflow
        workflow = workflow.replace(before, after)
    (ROOT / 'research-serotine72-saved104-cache-recovery.yml').write_text(workflow)
    preparation = {'status': 'PREPARED_NOT_EXECUTED', 'modules': len(rows),
                   'packet': {'bytes': len(packet), 'sha256': sha(packet)},
                   'workflow_sha256': sha(workflow.encode()),
                   'extractor_sha256': sha((ROOT / 'extract_cache.py').read_bytes()),
                   'manifest_sha256': sha((destination / 'manifest.json').read_bytes()),
                   'contents_sha256': sha(contents), 'member_count': len(files) + 1,
                   'native_invocations': 0, 'remote_mutations': 0, 'new_theorem_credit': 0}
    (ROOT / 'PREPARATION.json').write_text(json.dumps(preparation, indent=2) + '\n')
    print(json.dumps(preparation, indent=2))


if __name__ == '__main__':
    main()
