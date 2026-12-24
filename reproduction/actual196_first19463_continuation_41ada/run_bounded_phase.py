#!/usr/bin/env python3
"""Schedule one fresh interval through the unchanged, already reviewed serial runner."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/41adaf5a294f')
DATA = ROOT / 'post_v13_defect_delta'
OUT = ROOT / 'post_v13_defect_delta/first_pattern19463_instances'
PHASES = [(i, min(i + 15, 210)) for i in range(1, 211, 16)]
PINS = {
    OUT / 'manifest.json': '35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808',
    OUT / 'run_queue.py': '875a134f11e476b2a6a53289a46e476e22d6fea2f65eb688d2c562c5c0ff5e4f',
    OUT / 'save_increment.py': '26decc34d9e6bc014a92da3e1c96ba5421db42f93243cc3dc383f4db797bb9bd',
    DATA / 'run_local_new_module.py': '6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d',
    DATA / 'run_first_transport_replay.py': '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359',
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def check_pins():
    for path, pin in PINS.items():
        need(sha(path) == pin, 'Frozen helper changed: ' + str(path))


def history(index):
    return DATA / 'transport_kernel_verification' / ('FirstPattern19463Instances.Part' + str(index).zfill(3))


def compile_history(index):
    return DATA / ('first19463_hosted_part000_pilot' if index == 0 else 'first_pattern19463_part' + str(index).zfill(3) + '_verification')


def record(path, value):
    temporary = path.with_suffix('.json.next')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def main():
    need(__debug__, 'Python optimization is forbidden')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'Only the first hosted attempt is authorized')
    parser = argparse.ArgumentParser()
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    args = parser.parse_args()
    need((args.first, args.last) in PHASES, 'Only a fixed bounded fresh interval is authorized')
    check_pins()
    lock = (OUT / 'hosted_phase.lock').open('a')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    manifest = json.loads((OUT / 'manifest.json').read_text())
    rows = manifest['modules'][1:]
    need(len(rows) == 211, 'Exact part count required')
    before = {}
    for i, row in enumerate(rows):
        source = ROOT / row['path']
        need(sha(source) == row['sha256'], 'Frozen source changed')
        attempts = sorted(history(i).glob('attempt_*/receipt.json'))
        compiled = sorted(compile_history(i).glob('attempt_*/receipt.json'))
        if i < args.first:
            passed = [p for p in attempts if json.loads(p.read_text()).get('status') == 'PASS']
            need(passed and compiled, 'Every earlier part must already have its completed receipts')
            for p in [passed[-1], compiled[-1], source, source.with_suffix('.olean')]:
                before[str(p)] = sha(p)
        else:
            need(not attempts and not compiled and not source.with_suffix('.olean').exists(),
                 'Fresh interval boundary encountered prior work; stop without repeating it')
    phase = OUT / 'hosted_phases' / ('parts_' + str(args.first).zfill(3) + '_' + str(args.last).zfill(3))
    need(not phase.exists(), 'Preserve the original phase attempt')
    phase.mkdir(parents=True)
    receipt = phase / 'receipt.json'
    state = {'schema': 'p196-first19463-hosted-bounded-phase-v1', 'status': 'RUNNING',
             'first': args.first, 'last': args.last, 'before_accepted_bytes': before,
             'started_unix': time.time(), 'old_dependency_compiles_or_replays': 0,
             'runner_sha256': PINS[OUT / 'run_queue.py']}
    record(receipt, state)
    try:
        env = os.environ.copy()
        env['LEAN_SYSROOT'] = str(ROOT / 'toolchains/lean-4.19.0-linux')
        with (phase / 'queue_driver.log').open('w') as log:
            rc = subprocess.run([sys.executable, '-E', str(OUT / 'run_queue.py'), '--max-new',
                                 str(args.last - args.first + 1)], env=env,
                                stdout=log, stderr=subprocess.STDOUT).returncode
        need(rc == 0, 'Original queue stopped; retain its actual diagnostic')
        queue = json.loads((OUT / 'queue.json').read_text())
        need(queue['status'] == ('PASS' if args.last == 210 else 'PARTIAL_BUDGET') and
             queue['completed'] == args.last + 1 and
             queue['new_parts'] == args.last - args.first + 1, 'Unexpected exact queue boundary')
        for i in range(args.first, args.last + 1):
            need(queue['rows'][i]['status'] == 'PASS', 'Every new part must pass all original gates')
        check_pins()
        for p, pin in before.items():
            need(sha(Path(p)) == pin, 'Earlier accepted evidence changed')
        with (phase / 'archive_driver.log').open('w') as log:
            rc = subprocess.run([sys.executable, '-E', str(OUT / 'save_increment.py'),
                                 str(args.first), str(args.last)], stdout=log,
                                stderr=subprocess.STDOUT).returncode
        need(rc == 0, 'Completed proof increment preservation failed')
        archive_info = OUT / ('accepted_increment_' + str(args.first).zfill(3) + '_' +
                              str(args.last).zfill(3) + '_archive.json')
        state.update(status='PASS_EXACT_NEW_INTERVAL', completed=queue['completed'],
                     new_parts=queue['new_parts'], queue_sha256=sha(OUT / 'queue.json'),
                     increment=json.loads(archive_info.read_text()),
                     ended_unix=time.time())
        record(receipt, state)
        print(json.dumps({'status': state['status'], 'first': args.first, 'last': args.last,
                          'completed': state['completed']}))
    except BaseException as error:
        state.update(status='INCOMPLETE_STOP_WITHOUT_RETRY', error=repr(error),
                     ended_unix=time.time())
        record(receipt, state)
        raise


if __name__ == '__main__':
    main()
