from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint298'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [
 ('phase56_six_complete_actual_first', 'semantic_pending/phase56_six_complete/source', 'Terminal56SixCompleteActual', 'c9139e8f83b31a3fd8cf4ce4a041dcc275effcbc', 4),
 ('phase17_sixteen_high_sixth_first', 'frontier_pending/phase17_sixteen_high_sixth/source', 'Terminal17SixteenHighSixth', 'b1fde8436cbb635460307a8d21e97f05825e713d', 4),
 ('phase21_eight_fourteen_actual_first', 'frontier_pending/phase21_eight_fourteen/source', 'Terminal21EightFourteenActual', '529de66d367676668dcf3928589220a4636d7c52', 3),
 ('phase21_eight_fourteen_sixth_first', 'frontier_pending/phase21_eight_fourteen_sixth/source', 'Terminal21EightFourteenSixth', 'e905368fe11e8fb0aa66aec9045bd1c2bebb49a3', 3),
 ('low13_seven_eleven_return_connection_recovery', 'frontier_pending/phase13_seven_eleven_return/source', 'Terminal13SevenElevenReturn', '025247795a3aba749fdc2e44cd0a1eff7ac83975', 4),
 ('low13_seven_eleven_high_seventh_first', 'frontier_pending/phase13_seven_eleven_high_seventh/source', 'Terminal13SevenElevenHighSeventh', '4090c5b36f81faafc5ae6647a30be211fa9c1ce0', 3),
]
guard = R / 'research/QUEUE_01_ENTERED.json'
assert not guard.exists(), 'Inspect existing outcomes; this queue is never replayed.'
prior = W / 'root_pending/checkpoint297/native/low13_seven_eleven_return_first'
loss = json.loads((prior / 'CONNECTION_INTERRUPTION.json').read_text())
assert loss['status'] == 'ORIGINAL_OUTCOME_UNAVAILABLE_AFTER_HOST_SESSION_LOSS'
assert not (O / 'P196/W20ScalarT240/Terminal13SevenElevenReturn.olean').exists()
for p in (W / 'root_pending/checkpoint297/native').glob('*/RECEIPT.json'):
    r = json.loads(p.read_text())
    assert r['status'] != 'RUNNING' or p.parent == prior
(R / 'research').mkdir(parents=True, exist_ok=True)
recovery = {
 'status': 'DISTINCT_VERIFICATION_RECOVERY_REQUIRED',
 'source_git_blob': '025247795a3aba749fdc2e44cd0a1eff7ac83975',
 'original_receipt': str(prior / 'RECEIPT.json'),
 'original_session': 22064,
 'original_outcome': 'Unavailable after host session loss; no final logs or object survived.',
 'original_evidence': 'Preserved unchanged in checkpoint297.',
 'new_run': 'low13_seven_eleven_return_connection_recovery',
 'scope': 'First surviving verification of the same unaccepted source; no accepted module replay.'
}
(R / 'research/CONNECTION_VERIFICATION_RECOVERY.json').write_text(json.dumps(recovery, indent=2) + '\n')
guard.write_text(json.dumps({'status':'ENTERED','compiler_parallelism':1,'queue':queue}, indent=2) + '\n')
driver = W / 'runtime_pending/phase21_eight_zero_return/native_driver/native_compile_once_j1.py'
for name, source, leaf, blob, expected in queue:
    assert shutil.disk_usage(W).free > 120_000_000
    source_root = W / source
    module = 'P196.W20ScalarT240.' + leaf
    data = (source_root / ('P196/W20ScalarT240/' + leaf + '.lean')).read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == blob
    for line in data.decode().splitlines():
        if line.startswith('import '):
            for imp in line[7:].split():
                assert (O / (imp.replace('.', '/') + '.olean')).exists(), imp
    run = R / 'native' / name
    assert not run.exists(), name
    assert not (O / (module.replace('.', '/') + '.olean')).exists(), module
    print(json.dumps({'starting':name,'source':blob}), flush=True)
    with (R / 'research' / ('driver_' + name + '.txt')).open('x') as output:
        subprocess.run([sys.executable, str(driver), '--source-root', str(source_root),
            '--module', module, '--sha256', hashlib.sha256(data).hexdigest(),
            '--run-root', str(run), '--objects', str(O)], stdout=output,
            stderr=subprocess.STDOUT, check=True)
    receipt = json.loads((run / 'RECEIPT.json').read_text())
    stdout = (run / 'STDOUT.txt').read_text()
    audits = [line for line in stdout.splitlines() if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
    print(json.dumps({'run':name,'status':receipt['status'],
        'elapsed':receipt.get('elapsed_seconds'),'audits':audits,
        'object_sha256':receipt.get('object_sha256'),'object_bytes':receipt.get('object_bytes')}), flush=True)
    if receipt['status'] != 'PASS':
        print(stdout, flush=True)
        sys.exit(1)
    assert len(audits) == expected, (name, len(audits), expected)
    for line in audits:
        if 'depends on axioms:' in line:
            axioms = {x.strip() for x in line.split('[', 1)[1].rsplit(']', 1)[0].split(',') if x.strip()}
            assert axioms <= {'propext','Classical.choice','Quot.sound'}, axioms
print(json.dumps({'status':'ALL_QUEUE_ORIGINALS_COMPLETED','count':len(queue)}), flush=True)
