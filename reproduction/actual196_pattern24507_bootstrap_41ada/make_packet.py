#!/usr/bin/env python3
"""Freeze the exact failed-stage import closure; execute no Lean or proof checker."""
from pathlib import Path
import gzip, hashlib, io, json, tarfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'post_v13_defect_delta'
OUT = D / 'pattern24507_hosted_bootstrap'
TARGET = 'P196.FoldedDFAMonitor.Native22Refutation.Pattern24507Instances.Part022'
FAILED = D / 'transport_kernel_verification/Pattern24507Instances.Part022/attempt_0001/receipt.json'
COMPILED = D / 'pattern24507_instances_part022_verification/attempt_0001/receipt.json'

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(p):
    with p.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()

def main():
    require(digest(FAILED) == '4dc69166698c196a5f1072f6bf0754775328aad8b1493b4ac774c9235c241fc3', 'failed receipt')
    require(digest(COMPILED) == 'db2dcb68f29bd337d77a2451c5e3d70226798a139e62960d3c4556a3b5d3e464', 'compile receipt')
    failed = json.loads(FAILED.read_text())
    compiled = json.loads(COMPILED.read_text())
    require(failed['status'] == 'INCOMPLETE_OR_FAILED' and failed['steps'][0]['returncode'] == -9, 'failed-stage scope')
    require(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0, 'existing object required')
    closure = failed['before']
    require(len(closure) == 40, 'closure size')
    old = json.loads((D / 'current_checked_packet/reports/research/Actual196Native22Refutation/source_manifest.json').read_text())
    legacy = {k: old[k] for k in ('accepted_dependency_receipts', 'accepted_dependency_exports')}
    legacy_modules = {row['module'] for group in legacy['accepted_dependency_receipts'] for row in group['required_modules']}
    require(len(legacy_modules) == 24 and legacy_modules <= set(closure), 'legacy source set')
    payload = {}
    modules = []
    def add(name, p):
        require(name not in payload, 'duplicate member')
        payload[name] = p
        return {'path': name, 'bytes': p.stat().st_size, 'sha256': digest(p)}
    for module, pins in closure.items():
        if module in legacy_modules:
            continue
        short = module.split('.Native22Refutation.', 1)[1]
        stem = module.replace('.', '/')
        source = D / 'local_lean' / (stem + '.lean')
        obj = source.with_suffix('.olean')
        require(digest(source) == pins['source'] and digest(obj) == pins['object'], 'small source/object drift: ' + module)
        row = {'module': module, 'source': add('imports/' + stem + '.lean', source),
               'object': add('imports/' + stem + '.olean', obj)}
        if module == TARGET:
            row['status'] = 'COMPILED_OFFICIAL_REPLAY_PENDING'
            row['compile_receipt'] = add('evidence/target/compile.json', COMPILED)
            require(digest(COMPILED.parent / 'compiler.log') == compiled['compiler_log_sha256'], 'compile log')
            row['compile_log'] = add('evidence/target/compiler.log', COMPILED.parent / 'compiler.log')
            row['failed_receipt'] = add('evidence/target/failed_replay.json', FAILED)
            row['failed_log'] = add('evidence/target/failed_replay.log', FAILED.parent / 'official_kernel_replay.log')
            require(row['failed_log']['sha256'] == failed['steps'][0]['log_sha256'], 'failed log')
        elif short == 'RupComposition':
            receipt = OUT / 'baseline_RupComposition_replay.json'
            log = OUT / 'baseline_RupComposition_replay.log'
            evidence = json.loads(receipt.read_text())
            require(evidence['status'] == 'PASSED' and evidence['returncode'] == 0, 'baseline replay')
            require(evidence['command'][-1] == module and evidence['lean_sha256'] == pins['source'] and evidence['olean_sha256'] == pins['object'], 'baseline identities')
            require(evidence['checker_sha256'] == failed['checker_sha256'] and digest(log) == evidence['log_sha256'], 'baseline checker/log')
            row.update(status='REUSED_ACCEPTED_EXTERNAL_BASELINE', receipt=add('evidence/' + stem + '/receipt.json', receipt),
                       logs=[add('evidence/' + stem + '/official_kernel_replay.log', log)],
                       prior_checkpoint='3e3757be5e37c68f3c5969d482793356edcdb380', prior_receipt_git_blob='0615f7128800bf312c04828e001590bb9c58c9f5')
        else:
            receipts = []
            for p in sorted((D / 'transport_kernel_verification' / short).glob('attempt_*/receipt.json')):
                value = json.loads(p.read_text())
                if value.get('status') == 'PASS' and value.get('before', {}).get(module) == pins and value.get('after') == value.get('before'):
                    receipts.append((p, value))
            require(len(receipts) == 1, 'unique accepted receipt: ' + module)
            receipt, value = receipts[0]
            require(value['checker_sha256'] == failed['checker_sha256'] and value['compiler_sha256'] == failed['compiler_sha256'], 'runtime receipt')
            require(all(closure.get(m) == pin for m, pin in value['before'].items()), 'accepted closure differs')
            logs = []
            for step in value['steps']:
                log = receipt.parent / (step['stage'] + '.log')
                require(step['returncode'] == 0 and digest(log) == step['log_sha256'], 'accepted stage log')
                logs.append(add('evidence/' + stem + '/' + log.name, log))
            require([x['stage'] for x in value['steps']] == ['official_kernel_replay', 'imported_axiom_audit'], 'accepted stages')
            row.update(status='REUSED_ACCEPTED_SAME_OBJECT', receipt=add('evidence/' + stem + '/receipt.json', receipt), logs=logs)
        modules.append(row)
    require(len(modules) == 16, 'small payload size')
    helper = D / 'run_first_transport_replay.py'
    require(digest(helper) == '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359', 'official helper drift')
    add('helpers/run_first_transport_replay.py', helper)
    bundle_manifest = {'schema': 'p196-pattern24507-frozen-small-imports-v1', 'target': TARGET,
        'closure': closure, 'modules': modules, 'files': [{'path': name, 'bytes': p.stat().st_size, 'sha256': digest(p)} for name, p in sorted(payload.items())],
        'proof_execution': False, 'new_acceptance': False}
    (OUT / 'small_imports_manifest.json').write_bytes(encoded(bundle_manifest))
    bundle = Path('/tmp/p196_41ada_pattern24507_bootstrap_imports.tar.gz')
    require(not bundle.exists(), 'fresh bundle path required')
    with bundle.open('xb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as gz, tarfile.open(fileobj=gz, mode='w|') as tar:
        for name, p in sorted(payload.items()):
            info = tarfile.TarInfo(name); info.size = p.stat().st_size; info.mode = 0o644; info.mtime = 0
            with p.open('rb') as src: tar.addfile(info, src)
        data = encoded(bundle_manifest); info = tarfile.TarInfo('bundle_manifest.json'); info.size = len(data); info.mode = 0o644; info.mtime = 0; tar.addfile(info, io.BytesIO(data))
    with tarfile.open(bundle, 'r:gz') as tar:
        wanted = {x['path']: x for x in bundle_manifest['files']}
        seen = set()
        for member in tar:
            require(member.isfile() and member.name not in seen, 'bundle entry'); seen.add(member.name)
            with tar.extractfile(member) as src: data = src.read()
            if member.name == 'bundle_manifest.json': require(data == encoded(bundle_manifest), 'bundle manifest')
            else: require(member.name in wanted and len(data) == wanted[member.name]['bytes'] and hashlib.sha256(data).hexdigest() == wanted[member.name]['sha256'], 'bundle content')
        require(seen == set(wanted) | {'bundle_manifest.json'}, 'bundle completeness')
    (OUT / 'legacy_exports.json').write_bytes(encoded(legacy))
    plan = {'schema': 'p196-pattern24507-hosted-runtime-import-bootstrap-v1', 'status': 'PREPARED_NO_EXECUTION',
        'workspace_root': str(ROOT), 'runtime_root': '/workspace/scratch/ffba608bf883/native_runtime',
        'target': TARGET, 'failed_receipt_sha256': digest(FAILED), 'compiled_receipt_sha256': digest(COMPILED),
        'exact_closure': closure, 'closure_modules': 40, 'accepted_legacy_modules': 24, 'accepted_small_modules': 15, 'compiled_pending_targets': 1,
        'runtime_artifact': {'id': 17786433755, 'run_id': 51633588102, 'bytes': 563141676, 'sha256': '5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8'},
        'runtime_bundle_sha256': '0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80',
        'runtime_manifest_sha256': '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9',
        'checker_source_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f', 'checker_sha256': failed['checker_sha256'], 'compiler_sha256': failed['compiler_sha256'],
        'small_import_bundle': {'local_path': str(bundle), 'bytes': bundle.stat().st_size, 'sha256': digest(bundle), 'manifest_sha256': digest(OUT / 'small_imports_manifest.json')},
        'legacy_exports_sha256': digest(OUT / 'legacy_exports.json'),
        'helpers': {name: digest(OUT / name) for name in ['restore_runtime_portable.py', 'restore_accepted_dependencies.py']},
        'proof_execution': False, 'runtime_build': False, 'old_official_replays': 0, 'target_acceptance': 'PENDING', 'ref_or_workflow_created': False}
    (OUT / 'plan.json').write_bytes(encoded(plan))
    print(json.dumps({'status': plan['status'], 'small_bundle': plan['small_import_bundle'], 'plan_sha256': digest(OUT / 'plan.json')}))

if __name__ == '__main__': main()
