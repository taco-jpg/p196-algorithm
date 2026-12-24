#!/usr/bin/env python3
"""Export actual three-stage local19963 acceptance without native execution."""
import argparse
import gzip
import io
import json
from pathlib import Path
import tarfile
from portable_common import PRIOR_MODULE, digest, pin, require, save_json, stage_evidence, verify

def export(stage_root, destination):
    stage_root, destination = Path(stage_root), Path(destination)
    require(not destination.exists(), 'never overwrite an accepted export')
    stages = {}
    for stage in ['compile', 'replay', 'audit']:
        passed = [(p, json.loads(p.read_text())) for p in sorted((stage_root / stage).glob('attempt_*/receipt.json'))
                  if json.loads(p.read_text()).get('status') == 'PASSED']
        require(len(passed) == 1, 'one actual accepted ' + stage + ' receipt required')
        stages[stage] = passed[0]
    first = stages['compile'][1]
    require(first['module'] == PRIOR_MODULE, 'only19963 local gate')
    plan_path = Path(first['plan']['path']); verify(plan_path, first['plan'])
    plan = json.loads(plan_path.read_text()); source = Path(plan['source']['path'])
    verify(source, plan['source']); endpoints = plan['endpoints']
    obj = first['retained_owned_object']; verify(obj['path'], obj)
    files = {'source.lean': source, 'module.olean': Path(obj['path']), 'plan.json': plan_path,
             'original_controller.py': Path(plan['controller']['path']),
             'import_inventory.json': Path(plan['import_inventory']['path']),
             'audit.lean': Path(plan['audit_source']['path'])}
    for field, member in [('controller','original_controller.py'), ('import_inventory','import_inventory.json'),
                          ('audit_source','audit.lean')]: verify(files[member], plan[field])
    for stage, (receipt_path, receipt) in stages.items():
        require(receipt['module'] == PRIOR_MODULE and receipt['stage'] == stage and receipt['returncode'] == 0,
                'actual successful local stage')
        require(receipt['plan']['sha256'] == first['plan']['sha256'] and receipt['source_and_imports_unchanged'],
                'same plan/imports')
        require(receipt['after']['source']['sha256'] == plan['source']['sha256'] and
                receipt['after']['object']['sha256'] == obj['sha256'], 'same source/object')
        if stage != 'compile': require(receipt['before'] == receipt['after'], 'same-object replay/audit')
        verify(receipt['log']['path'], receipt['log'])
        stage_evidence(stage, Path(receipt['log']['path']).read_text(), PRIOR_MODULE, endpoints)
        files['receipts/' + stage + '.json'] = receipt_path
        files['logs/' + stage + '.log'] = Path(receipt['log']['path'])
    manifest = {'schema': 'p196-r60-accepted-local19963-export-v1', 'status': 'THREE_ACTUAL_ACCEPTED_STAGES',
                'module': PRIOR_MODULE, 'source': pin(source), 'object': pin(obj['path']),
                'endpoints': endpoints, 'original_stage_root': str(stage_root),
                'files': [{'member': member, **pin(path)} for member, path in files.items()],
                'new_native_processes': 0}
    raw = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open('xb') as outer, gzip.GzipFile(fileobj=outer, mode='wb', filename='', mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w|') as tar:
            info = tarfile.TarInfo('MANIFEST.json'); info.size = len(raw); info.mode = 0o644
            tar.addfile(info, io.BytesIO(raw))
            for member, path in files.items():
                info = tarfile.TarInfo(member); info.size = path.stat().st_size; info.mode = 0o644
                with path.open('rb') as stream: tar.addfile(info, stream)
    receipt = {'archive': {**pin(destination), 'path': str(destination)},
               'manifest_sha256': digest(raw), 'source': manifest['source'], 'object': manifest['object'],
               'new_native_processes': 0, 'status': manifest['status']}
    save_json(destination.with_suffix(destination.suffix + '.json'), receipt)
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-root', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    export(args.stage_root, args.output)
