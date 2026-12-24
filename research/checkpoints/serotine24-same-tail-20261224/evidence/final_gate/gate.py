#!/usr/bin/env python3
"""Serialize only missing exact-object replay/audit stages for Serotine24.

Without --run this prepares evidence only and starts no native process.
After the shared host slot is assigned, --run records its receipt and runs
at most one child process at a time. Existing exact successes are reused.
"""
import argparse
import hashlib
import json
import os
import re
import resource
import subprocess
import time
from pathlib import Path

ROOT = Path('/workspace/scratch/ee28969dc423')
INPUT = Path('/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control')
OUT = ROOT / 'evidence/final_gate'
OVERLAY = ROOT / 'object_overlay'
LEAN = Path('/tmp/lean419-r11/bin/lean')
CHECKER = Path('/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PREFIX = 'P196.NeutralNineCap.'
FROZEN = {
    'EightBulkSuffixProjectionAmbiguity': ('proof',
        'daa878afdca9e43a4d7fe49d18103ddce3062d745733cdc346d2e3a07c300d2b',
        '76d5bdbb0253270fe80aacbbf8f6814391c54c8736716ae194c34b9b2e9c1090'),
    'EightBulkSuffixStateAmbiguity': ('proof',
        '90431616b2c7dd77af393a62c4965c62b38029f61b75b84a08a1cf5d9efaeb54',
        'b98ecbac33e1d10dae2f404cede282bc0d7e611f711245defa6cbd29e539d95e'),
    'EightBulkFullWidthBorderCounterexample': ('fullwidth',
        '16768df2828345de638f9a353f2a5ee9a4cd00e292a95e0f304873e84f05244b',
        '7f6a0b8775c05785f57e6bbcab70fc2883f3515856e6a91ac270a1be87c128e1'),
    'EightBulkCompleteWidthBridge': ('completewidth',
        '2aacc33c4b58b73e09e89ae6a2ecbdce8c8550dcf192ccb18df210e3c6e59223',
        'f523aa7ad9f381808520762f3986bde9cf8f92954837f2307139474269fec227')
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read_json(path):
    return json.loads(Path(path).read_text())

def save_json(path, data):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    os.replace(temporary, path)

def exact_link(source, target, expected):
    assert sha(source) == expected, str(source)
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert sha(target) == expected, str(target)
    else:
        os.link(source, target)

def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'sources').mkdir(exist_ok=True)
    (OUT / 'audits').mkdir(exist_ok=True)
    registry = read_json(INPUT / 'modules.json')
    intake = read_json(INPUT / 'intake_receipt.json')
    assert sha(INPUT / 'modules.json') == intake['modules_sha256']
    todo = ['P196.NeutralNineCap.EightBulkFiniteCertificate',
            'P196.NeutralNineCap.EightBulkWidth']
    seen, external, dependencies = set(), set(), []
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        if name not in registry:
            external.add(name)
            continue
        seen.add(name)
        entry = registry[name]
        src, obj = INPUT / 'payload' / entry['source'], INPUT / 'payload' / entry['object']
        imports = re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)', src.read_text(), re.M)
        assert imports == entry['imports'], name
        todo.extend(imports)
        for extension, source, expected in [('.lean', src, entry['source_sha256']),
                                             ('.olean', obj, entry['object_sha256'])]:
            exact_link(source, OVERLAY / Path(*name.split('.')).with_suffix(extension), expected)
        dependencies.append({'module': name, 'source': str(src), 'object': str(obj),
                             'source_sha256': entry['source_sha256'],
                             'object_sha256': entry['object_sha256'], 'imports': imports,
                             'acceptance': entry['provenance']})
    targets = {}
    for short, (directory, source_hash, object_hash) in FROZEN.items():
        module = PREFIX + short
        relative = Path(*module.split('.'))
        source = ROOT / directory / relative.with_suffix('.lean')
        obj = (OVERLAY if short == 'EightBulkSuffixStateAmbiguity' else ROOT / directory) / relative.with_suffix('.olean')
        assert sha(source) == source_hash and sha(obj) == object_hash, short
        exact_link(source, OVERLAY / relative.with_suffix('.lean'), source_hash)
        exact_link(obj, OVERLAY / relative.with_suffix('.olean'), object_hash)
        snapshot = OUT / 'sources' / (short + '.lean')
        if snapshot.exists():
            assert sha(snapshot) == source_hash
        else:
            snapshot.write_bytes(source.read_bytes())
        endpoints = ['NeutralNineCap.' + short + '.' + symbol
                     for symbol in re.findall(r'^#print axioms (\S+)', source.read_text(), re.M)]
        targets[short] = {'module': module, 'source': str(source),
                          'object': str(OVERLAY / relative.with_suffix('.olean')),
                          'source_sha256': source_hash, 'object_sha256': object_hash,
                          'endpoints': endpoints}
    prior = ROOT / 'evidence/new_gate/replay-EightBulkSuffixProjectionAmbiguity-002.json'
    old = read_json(prior)
    first = targets['EightBulkSuffixProjectionAmbiguity']
    assert old['returncode'] == 0
    assert old['source_sha256'] == first['source_sha256']
    assert old['object_before_sha256'] == old['object_after_sha256'] == first['object_sha256']
    assert sha(old['log']) == old['log_sha256']
    plan = {'status': 'PREPARED_NO_NATIVE_PROCESS', 'targets': targets,
            'accepted_import_count': len(dependencies),
            'accepted_imports': sorted(dependencies, key=lambda x: x['module']),
            'external_modules': sorted(external),
            'accepted_registry_sha256': sha(INPUT / 'modules.json'),
            'toolchain': {'lean': str(LEAN), 'lean_sha256': sha(LEAN),
                          'checker': str(CHECKER), 'checker_sha256': sha(CHECKER)},
            'reused_base_replay': {'receipt': str(prior), 'sha256': sha(prior)},
            'unresolved_prior_audits': ['audit001: signal -9, empty log',
                                       'audit002: signal -9, empty log',
                                       'single-symbol session69844: UNKNOWN, no completed receipt recovered'],
            'native_processes_in_preparation': 0}
    save_json(OUT / 'prepared.json', plan)
    return plan

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    if hasattr(os, 'sched_setaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

def axioms_from_log(text):
    result = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        result[name] = [v.strip() for v in values.split(',') if v.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        result[name] = []
    return result

def stage(plan, target, kind, symbols, group, slot):
    short = target['module'].split('.')[-1]
    prefix = kind + '-' + short + (f'-group{group:02}' if kind == 'audit' else '')
    for path in sorted(OUT.glob(prefix + '-attempt*.json')):
        if path.name.endswith('.started.json'):
            continue
        old = read_json(path)
        if (old.get('status') == 'PASS' and old.get('source_before_sha256') == target['source_sha256']
                and old.get('object_after_sha256') == target['object_sha256']
                and old.get('symbols') == symbols and sha(old['log']) == old['log_sha256']):
            print(json.dumps({'stage': kind, 'module': target['module'], 'status': 'REUSED_EXACT_SUCCESS', 'receipt': str(path)}), flush=True)
            return str(path)
    attempt = 1
    while list(OUT.glob(prefix + f'-attempt{attempt:03}.*')):
        attempt += 1
    stem = prefix + f'-attempt{attempt:03}'
    audit_source = None
    if kind == 'replay':
        command = [str(CHECKER), target['module']]
    else:
        audit_source = OUT / 'audits' / (stem + '.lean')
        audit_source.write_text('import ' + target['module'] + '\nset_option Elab.async false\n'
                                + ''.join('#print axioms ' + s + '\n' for s in symbols))
        command = [str(LEAN), '-j1', '-DwarningAsError=true', str(audit_source)]
    source_before, object_before = sha(target['source']), sha(target['object'])
    assert source_before == target['source_sha256'] and object_before == target['object_sha256']
    environment = os.environ.copy()
    environment.update(LEAN_PATH=str(OVERLAY), LEAN_NUM_THREADS='1', PATH=str(LEAN.parent)+':'+environment['PATH'])
    log = OUT / (stem + '.log')
    record = {'stage': kind, 'module': target['module'], 'symbols': symbols,
              'command': command, 'cwd': str(ROOT / 'proof'), 'slot_receipt': slot,
              'source': target['source'], 'object': target['object'],
              'source_before_sha256': source_before, 'object_before_sha256': object_before,
              'environment': {'LEAN_PATH': str(OVERLAY), 'LEAN_NUM_THREADS': '1', 'PATH': environment['PATH']},
              'limits': {'address_space_bytes': 8 * 1024**3, 'cpu_seconds': 1200, 'wall_seconds': 1260},
              'toolchain': plan['toolchain'], 'audit_source': str(audit_source) if audit_source else None,
              'audit_source_sha256': sha(audit_source) if audit_source else None,
              'started_unix': time.time(), 'status': 'STARTED_NOT_ACCEPTED'}
    save_json(OUT / (stem + '.started.json'), record)
    started = time.monotonic()
    with log.open('wb') as output:
        try:
            result = subprocess.run(command, cwd=ROOT/'proof', env=environment, preexec_fn=limits,
                                    stdout=output, stderr=subprocess.STDOUT, timeout=1260)
            returncode, timed_out = result.returncode, False
        except subprocess.TimeoutExpired:
            returncode, timed_out = None, True
    record.update(elapsed_seconds=time.monotonic()-started, returncode=returncode, timed_out=timed_out,
                  source_after_sha256=sha(target['source']), object_after_sha256=sha(target['object']),
                  log=str(log), log_sha256=sha(log))
    passed = (returncode == 0 and not timed_out and record['source_after_sha256'] == source_before
              and record['object_after_sha256'] == object_before)
    if kind == 'audit' and passed:
        inventories = axioms_from_log(log.read_text())
        passed = set(inventories) == set(symbols) and all(set(v) <= ALLOWED for v in inventories.values())
        record['axioms'] = inventories
    record['status'] = 'PASS' if passed else 'FAILED_OR_INCOMPLETE'
    receipt = OUT / (stem + '.json')
    save_json(receipt, record)
    print(json.dumps({'stage': kind, 'module': target['module'], 'status': record['status'],
                      'returncode': returncode, 'seconds': record['elapsed_seconds'], 'receipt': str(receipt)}), flush=True)
    if not passed:
        raise RuntimeError(str(receipt))
    return str(receipt)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--slot-receipt')
    parser.add_argument('--module', choices=list(FROZEN))
    parser.add_argument('--stage', choices=['all', 'replay', 'audit'], default='all')
    args = parser.parse_args()
    plan = prepare()
    print(json.dumps({'status': 'PREPARED', 'accepted_imports': plan['accepted_import_count'],
                      'targets': len(plan['targets']), 'native_processes': 0}), flush=True)
    if not args.run:
        return
    if not args.slot_receipt:
        raise SystemExit('A shared-host slot receipt must be recorded before native execution.')
    receipts = []
    for short, target in plan['targets'].items():
        if args.module and short != args.module:
            continue
        if args.stage in ('all', 'replay'):
            if short == 'EightBulkSuffixProjectionAmbiguity':
                receipts.append(plan['reused_base_replay']['receipt'])
                print(json.dumps({'stage': 'replay', 'module': target['module'], 'status': 'REUSED_EXACT_SUCCESS'}), flush=True)
            else:
                receipts.append(stage(plan, target, 'replay', [], 0, args.slot_receipt))
        if args.stage in ('all', 'audit'):
            endpoints = target['endpoints']
            for i in range(0, len(endpoints), 3):
                receipts.append(stage(plan, target, 'audit', endpoints[i:i+3], i//3, args.slot_receipt))
    save_json(OUT / 'last_completed_invocation.json', {'status': 'REQUESTED_STAGES_PASSED',
        'slot_receipt': args.slot_receipt, 'module': args.module, 'stage': args.stage,
        'receipts': receipts, 'sources_recompiled': 0})

if __name__ == '__main__':
    main()
