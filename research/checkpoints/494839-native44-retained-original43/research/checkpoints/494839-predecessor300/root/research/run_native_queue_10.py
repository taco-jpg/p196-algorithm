from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint300'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [('phase13_seven_eleven_incoming_normalization_repair', 'frontier_pending/phase13_seven_eleven_incoming/normalization_repair/source', 'Terminal13SevenElevenIncomingAlgebra', '68b1c568cc5855ceef10627077003d0ea1221ec2', 6), ('phase13_seven_eleven_incoming_actual_first', 'frontier_pending/phase13_seven_eleven_incoming/source', 'Terminal13SevenElevenIncomingActual', '3c5a15e61fc1026455e3e58d00a760c353bf7c2b', 3), ('phase13_seven_eleven_eighth_algebra_first', 'frontier_pending/phase13_seven_eleven_eighth/source', 'Terminal13SevenElevenEighthAlgebra', 'f153d0b09cfaf1a0c06a94b2d5eaff68781fcccb', 3), ('phase13_seven_eleven_eighth_actual_first', 'frontier_pending/phase13_seven_eleven_eighth/source', 'Terminal13SevenElevenEighthActual', 'dddd19ce3a94d3bd72c38950f006dffa01435569', 3), ('phase61_six_four_fourth_algebra_first', 'semantic_pending/phase61_six_four_fourth/source', 'Terminal61SixFourFourthAlgebra', 'f3ad78849b1db0b6106d98c75699278492c13f71', 4), ('phase61_six_four_fourth_actual_first', 'semantic_pending/phase61_six_four_fourth/source', 'Terminal61SixFourFourthActual', 'be6af4c2c7028408c473e8328493cb2776587b01', 4)]
guard = R / 'research/QUEUE_10_ENTERED.json'
assert not guard.exists(), 'Inspect existing outcomes; this queue is never replayed.'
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
    full_audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", stdout, re.S)
    empty_audits = re.findall(r"'([^']+)' does not depend on any axioms", stdout)
    assert len(full_audits) + len(empty_audits) == expected
    for _, names in full_audits:
        axioms = {x.strip() for x in names.split(',') if x.strip()}
        assert axioms <= {'propext','Classical.choice','Quot.sound'}, axioms
print(json.dumps({'status':'ALL_QUEUE_ORIGINALS_COMPLETED','count':len(queue)}), flush=True)
