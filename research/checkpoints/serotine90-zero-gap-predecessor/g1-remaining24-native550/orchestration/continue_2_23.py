#!/usr/bin/env python3
"""Enter each remaining original plan once; stop at the first measured failure."""
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path('/workspace/shared/p196-root838-recovery549')
PREP = ROOT / 'remaining24-550'
DRIVER = ROOT / 'three_gate_original.py'
COMMIT = '0c4224a21c0cf51b9c0624aa9b3578f31fa81777'
OUT = PREP / 'ORCHESTRATION-002-023.json'
if OUT.exists():
    raise SystemExit('Existing orchestration; inspect original receipts before any continuation')
state = {'schema': 'p196.original-driver-sequential-entry.v1', 'source_commit': COMMIT,
         'range': [2, 23], 'original_driver': 'fc6315a812dd8905164073197ae289cf51a753ba',
         'accepted_provider_rebuilds': 0, 'accepted_provider_replays': 0,
         'status': 'RUNNING', 'entries': []}
def save():
    OUT.write_text(json.dumps(state, indent=2) + '\n')
save()
for i in range(2, 24):
    prep = ['python3', str(PREP / 'prepare_local_remaining24.py'), 'next', '--index', str(i), '--commit', COMMIT]
    entry = {'index': i, 'prepare_command': prep, 'entered_unix': time.time()}
    state['entries'].append(entry)
    save()
    q = subprocess.run(prep, text=True, capture_output=True)
    entry['prepare_returncode'] = q.returncode
    entry['prepare_stdout'] = q.stdout
    entry['prepare_stderr'] = q.stderr
    save()
    if q.returncode:
        state['status'] = 'PREPARATION_FAILED'
        save()
        print(json.dumps({'index': i, 'status': state['status'], 'stderr': q.stderr}), flush=True)
        sys.exit(q.returncode)
    native = ['python3', str(DRIVER), '--plan', str(PREP / 'plans' / ('PLAN-' + str(i).zfill(3) + '.json')),
              '--out', str(ROOT / 'native-remaining24-550' / str(i))]
    entry['native_command'] = native
    save()
    q = subprocess.run(native, text=True, capture_output=True)
    entry['native_returncode'] = q.returncode
    entry['native_stdout'] = q.stdout
    entry['native_stderr'] = q.stderr
    entry['finished_unix'] = time.time()
    save()
    print(json.dumps({'index': i, 'returncode': q.returncode, 'stdout': q.stdout, 'stderr': q.stderr}), flush=True)
    if q.returncode:
        state['status'] = 'NATIVE_FAILED'
        save()
        sys.exit(q.returncode)
state['status'] = 'ALL_ENTERED_TARGETS_PASSED'
save()
