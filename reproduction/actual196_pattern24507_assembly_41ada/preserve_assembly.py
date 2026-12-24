#!/usr/bin/env python3
"""Retain completed and interrupted assembly evidence without executing proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
DELTA = ROOT / 'post_v13_defect_delta'
BASE = DELTA / 'local_lean'
OUT = ROOT / 'post_v13_environment_delta/pattern24507_instances/hosted_assembly_result'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--label', choices=['group000', 'groups001_007', 'groups008_014', 'family', 'final_evidence'], required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    raw = (package / 'assembly_plan.json').read_bytes()
    need(sha(raw) == args.plan_sha256, 'Frozen assembly plan differs')
    plan = json.loads(raw)
    payload = {'packet/assembly_plan.json': raw}
    for relative in ['dispatch.json', 'independent_review.json', 'preflight_receipt.json']:
        path = package / relative
        if path.exists():
            payload['packet/' + relative] = path.read_bytes()
    for row in plan['modules']:
        module, short = row['module'], row['module'].removeprefix(PREFIX)
        stem = BASE.joinpath(*module.split('.'))
        for suffix in ['.lean', '.olean']:
            path = stem.with_suffix(suffix)
            if path.exists():
                need(path.is_file() and not path.is_symlink(), 'Unexpected target file')
                payload[str(path.relative_to(ROOT))] = path.read_bytes()
        for directory in [DELTA / row['compile_group'], DELTA / 'transport_kernel_verification' / short]:
            if directory.exists():
                for path in sorted(directory.rglob('*')):
                    if path.is_file():
                        need(not path.is_symlink(), 'Unexpected evidence symlink')
                        payload[str(path.relative_to(ROOT))] = path.read_bytes()
    if OUT.exists():
        for path in sorted(OUT.rglob('*')):
            if path.is_file() and path.name != 'assembly.lock':
                need(not path.is_symlink(), 'Unexpected result symlink')
                payload[str(path.relative_to(ROOT))] = path.read_bytes()
    source_receipt = OUT / 'receipt.json'
    record = json.loads(source_receipt.read_text()) if source_receipt.exists() else None
    if record:
        for row in record['completed_modules']:
            source = BASE.joinpath(*row['module'].split('.')).with_suffix('.lean')
            obj = source.with_suffix('.olean')
            need(sha(source.read_bytes()) == row['source_sha256'] and
                 sha(obj.read_bytes()) == row['object_sha256'] and
                 sha(Path(row['compile_receipt']).read_bytes()) == row['compile_receipt_sha256'] and
                 sha(Path(row['official_receipt']).read_bytes()) == row['official_receipt_sha256'],
                 'A completed assembly output or primary receipt differs')
    manifest = {'schema': 'p196-pattern24507-assembly-evidence-v1', 'label': args.label,
                'plan_sha256': args.plan_sha256, 'status': record['status'] if record else 'PREFLIGHT_OR_RESTORATION_INCOMPLETE',
                'completed_modules': record['completed_modules'] if record else [],
                'proof_executions_by_exporter': 0,
                'files': {name: {'bytes': len(data), 'sha256': sha(data)} for name, data in sorted(payload.items())}}
    payload['assembly_evidence_manifest.json'] = (json.dumps(manifest, indent=2) + '\n').encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(args.output, 'x', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        for name, data in sorted(payload.items()):
            z.writestr(name, data)
    with zipfile.ZipFile(args.output) as z:
        need(z.testzip() is None and set(z.namelist()) == set(payload), 'Evidence ZIP readback differs')
        for name, data in payload.items():
            need(z.read(name) == data, 'Evidence bytes differ after packing')
    print(json.dumps({'path': str(args.output), 'bytes': args.output.stat().st_size,
                      'sha256': sha(args.output.read_bytes()), 'status': manifest['status'],
                      'completed_modules': len(manifest['completed_modules'])}))


if __name__ == '__main__':
    main()
