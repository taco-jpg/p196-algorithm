#!/usr/bin/env python3
"""Freeze two existing unaccepted sources and one already accepted import."""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path('/workspace/scratch/41adaf5a294f')
DELTA = ROOT / 'post_v13_defect_delta'
BASE = DELTA / 'local_lean'
OUT = Path(__file__).resolve().parent
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def pin(path, relative):
    return {'path': relative, 'bytes': path.stat().st_size, 'sha256': sha(path)}


def copy(source, relative):
    target = OUT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    need(not target.exists(), 'Fresh pilot payload required: ' + relative)
    shutil.copyfile(source, target)
    need(sha(source) == sha(target), 'Copy differs')
    return pin(target, relative)


def main():
    source_manifest = DELTA / 'first_pattern19463_instances/manifest.json'
    need(sha(source_manifest) == '35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808',
         'Original family source manifest differs')
    source = json.loads(source_manifest.read_text())
    selected = source['modules'][:2]
    expected = [PREFIX + 'FirstPattern19463Instances.Core', PREFIX + 'FirstPattern19463Instances.Part000']
    need([row['module'] for row in selected] == expected, 'Only original first two modules')
    new_modules = []
    for row in selected:
        path = Path(row['path'])
        need(sha(path) == row['sha256'] and not path.with_suffix('.olean').exists(),
             'Target source changed or object already exists')
        short = row['module'].removeprefix(PREFIX)
        need(not list((DELTA / 'transport_kernel_verification' / short).glob('attempt_*/receipt.json')),
             'Target already has official proof history')
        identity = copy(path, 'sources/' + row['module'].replace('.', '/') + '.lean')
        new_modules.append({'module': row['module'], 'source': identity,
                            'endpoints': row['endpoints'], 'saved_ids': row['saved_ids'],
                            'compile_group': 'first19463_hosted_' + short.rsplit('.', 1)[1].lower() + '_pilot'})
    module = PREFIX + 'FirstPatternReuse'
    stem = module.replace('.', '/')
    receipt_path = DELTA / 'transport_kernel_verification/FirstPatternReuse/attempt_0001/receipt.json'
    need(sha(receipt_path) == 'cbbccf40b9822c4bb43d6663e41fb59b56c3f9222b0b7cd4dfdaea9e48926da9',
         'Accepted first-pattern receipt differs')
    receipt = json.loads(receipt_path.read_text())
    need(receipt['status'] == 'PASS' and receipt['before'] == receipt['after'], 'Accepted import scope')
    pins = receipt['before'][module]
    need(sha(BASE / (stem + '.lean')) == pins['source'] and
         sha(BASE / (stem + '.olean')) == pins['object'], 'Accepted first-pattern source/object differs')
    accepted = {'module': module, 'source': copy(BASE / (stem + '.lean'), 'accepted/FirstPatternReuse.lean'),
                'object': copy(BASE / (stem + '.olean'), 'accepted/FirstPatternReuse.olean'),
                'receipt': copy(receipt_path, 'accepted/receipt.json'), 'logs': []}
    for step in receipt['steps']:
        log = receipt_path.parent / (step['stage'] + '.log')
        need(step['returncode'] == 0 and sha(log) == step['log_sha256'], 'Accepted stage log differs')
        accepted['logs'].append(copy(log, 'accepted/' + log.name))
    bootstrap = json.loads((DELTA / 'pattern24507_hosted_bootstrap/plan.json').read_text())
    allowed = dict(bootstrap['exact_closure'])
    allowed.update(receipt['before'])
    closure_sources, pending = {}, list(expected)
    while pending:
        current = pending.pop()
        if current in closure_sources:
            continue
        path = BASE / (current.replace('.', '/') + '.lean')
        closure_sources[current] = sha(path)
        for line in path.read_text().splitlines():
            if line.startswith('import '):
                pending.extend(x for x in line[7:].split() if x.startswith('P196.'))
    imports = {m: allowed[m] for m in closure_sources if m not in expected}
    need(all(closure_sources[m] == pins['source'] for m, pins in imports.items()),
         'Existing accepted dependency sources differ')
    need(len(imports) == 40 and len(closure_sources) == 42, 'Unexpected pilot import closure')
    files = [row['source'] for row in new_modules] + [accepted[x] for x in ['source', 'object', 'receipt']] + accepted['logs']
    value = {'schema': 'p196-first19463-two-module-hosted-pilot-v1',
             'status': 'SOURCE_PREPARATION_ONLY_NO_NATIVE_EXECUTION',
             'prior_source_commit': '70453a5158b5676980d67afd4c0bb6e6989ad39d',
             'bootstrap_commit': 'bd813a009ba48b43310a428e26507a07291ec9c7',
             'bootstrap_plan_sha256': '9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4',
             'modules': new_modules, 'endpoints': 5, 'accepted_supplement': accepted,
             'accepted_imports': imports, 'all_source_pins': closure_sources, 'files': files,
             'compile_helper_sha256': '6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d',
             'replay_helper_sha256': '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359',
             'compiler_sha256': bootstrap['compiler_sha256'], 'checker_sha256': bootstrap['checker_sha256'],
             'limits': {'address_space_bytes': 8 * 1024**3, 'per_native_step_seconds': 1200,
                        'compile_stack_kib': 262144, 'audit_stack_kib': 65536},
             'new_shape_census': False, 'new_solver_query': False, 'new_RUP_check': False,
             'old_proof_replays': 0, 'native_calls': 0,
             'environment_Part022_executed': False, 'full_saved_refutation': 'UNPROVED'}
    (OUT / 'pilot_plan.json').write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': value['status'], 'modules': len(new_modules), 'accepted_imports': len(imports),
                      'sha256': sha(OUT / 'pilot_plan.json')}))


if __name__ == '__main__':
    main()
