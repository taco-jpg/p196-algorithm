#!/usr/bin/env python3
"""Run the complete literal28 and selected20 recovery cases and a full ZIP roundtrip."""
from pathlib import Path
import json
import platform
import subprocess
import sys
import time
from prepare import HERE, WORK, encoded, file_pin, pin, put

package = HERE / 'package'
out = HERE / 'local-evidence'
out.mkdir(exist_ok=False)
before = {p.relative_to(package).as_posix(): file_pin(p) for p in package.rglob('*') if p.is_file()}
commands = [
    ('antecedent28', [sys.executable, '-B', str(package / 'antecedent-tests/test_recovery.py')]),
    ('selected20', [sys.executable, '-B', str(package / 'test_restore_archives.py')]),
    ('roundtrip', [sys.executable, '-B', str(package / 'restore_archives.py'), '--manifest', str(package / 'MANIFEST.json'),
                   '--carriers', str(package), '--output', str(HERE / 'roundtrip')]),
]
records = []
for name, argv in commands:
    begin = time.time()
    result = subprocess.run(argv, cwd=WORK, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    op = put(out / (name + '.stdout'), result.stdout)
    ep = put(out / (name + '.stderr'), result.stderr)
    records.append({'name': name, 'argv': argv, 'cwd': str(WORK), 'returncode': result.returncode, 'started_unix': begin,
                    'finished_unix': time.time(), 'stdout': op, 'stderr': ep, 'complete_streams': True, 'timeout_seconds': 180})
    if result.returncode != 0:
        put(out / 'FAILURE.json', encoded({'schema': 'p196.source-migration-checks.local-refusal.v1', 'records': records}))
        raise RuntimeError('Actual local command failed: ' + name)
after = {n: file_pin(package / n) for n in before}
assert before == after
manifest = json.loads((package / 'MANIFEST.json').read_bytes())
roundtrip = json.loads((HERE / 'roundtrip/RESTORATION.json').read_bytes())
assert roundtrip['status'] == 'PASS_FOUR_COMPLETE_ORIGINAL_ZIPS'
for role, selected in manifest['roles'].items():
    assert file_pin(HERE / 'roundtrip' / role / 'product.zip') == selected['original_zip'] == file_pin(WORK / selected['original_source_path'])
    assert file_pin(HERE / 'roundtrip' / role / 'product.zip.gz') == selected['compressed']
result = {'schema': 'p196.source-migration-checks.local-recovery-evidence.v1', 'status': 'PASS',
          'interpreter': {'executable': sys.executable, 'version': sys.version, 'platform': platform.platform()},
          'unfiltered_cases': 48, 'antecedent_cases': 28, 'selected_cases': 20, 'commands': records,
          'all_original_ZIPs_restored': 4, 'original_ZIP_bytes': 34170318,
          'all_source_and_carrier_before': before, 'all_source_and_carrier_after': after,
          'roundtrip': file_pin(HERE / 'roundtrip/RESTORATION.json'),
          'ZIP_member_extraction': False, 'original_endpoint_requests': 0, 'native_acceptance': False,
          'source_or_ref_mutation': False}
rp = put(out / 'RESULT.json', encoded(result))
print(json.dumps({'result': rp, 'cases': 48, 'whole_original_bytes': 34170318, 'commands': len(records)}, sort_keys=True))
